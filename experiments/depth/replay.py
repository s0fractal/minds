"""How far may one go on before acceptance? PLAN.md says what is counted and what decides.

    python3 experiments/depth/replay.py [STORE[@COMMIT] ...]     (needs warrant-graph; the first store decides)

STORE is a Git checkout; its .warrant/ is read at COMMIT (default HEAD) as Git data."""
import json
import random
import statistics
import subprocess
import sys
import tempfile
from collections import defaultdict

from warrant.repo import Repo

BUCKETS = [(1, 1), (2, 2), (3, 4), (5, 8), (9, 10**9)]
HOUR, DAY, NEVER = 3600, 86400, float("inf")
PENDING = 168 * HOUR                                         # the longest brake: PLAN.md, the amendment


def records(spec):
    path, _, commit = spec.partition("@")
    with tempfile.TemporaryDirectory() as d:
        tar = subprocess.run(["git", "-C", path, "archive", commit or "HEAD", ".warrant"], check=True,
                             capture_output=True).stdout
        subprocess.run(["tar", "x", "-C", d], input=tar, check=True)
        subprocess.run(["git", "init", "-q", d], check=True)
        return Repo(d).report()["_recs"]


def named(actor):
    return not actor.startswith("checker") and not actor.endswith("-checker") and "gate" not in actor


def kind_of(r):
    b = r["body"]
    if r["kind"] != "entity":
        return None
    if b.get("state") == "done" and "statement" in b:
        return "closure"
    return "head" if b.get("state") == "head" and "commit" in b else None


def first(recs, i):
    """The root of a version's lineage: a record's `lineage` names the version before it, not the root."""
    while recs[i]["lineage"] in recs:
        i = recs[i]["lineage"]
    return i


def place_of(recs, i):
    """How many versions stand before `i` in its lineage."""
    n = 0
    while recs[i]["lineage"] in recs:
        i, n = recs[i]["lineage"], n + 1
    return n


def works(recs):
    """{kind: [work]} by time; a work carries its first verdict, its challenge, and what of its author's was pending."""
    root = {i: first(recs, i) for i, r in recs.items() if r["kind"] == "entity"}
    place = {i: place_of(recs, i) for i in root}
    chain = defaultdict(list)
    for i in root:
        chain[root[i]].append((recs[i]["at"], i))
    for c in chain.values():                                 # within one second the version before comes before
        c.sort(key=lambda x: (x[0], place[x[1]], x[1]))
    said = defaultdict(list)                                 # version -> [(at, verdict, id)] by others
    for i, r in recs.items():
        verdict = "challenge" if r["kind"] == "challenge" else \
            "accept" if r["kind"] == "attest" and r["body"].get("verdict") == "accept" else None
        v = r["body"].get("target")
        if verdict and v in root and named(r["actor"]):
            if v == root[v]:                                 # the lineage: its newest version then
                v = [x for at, x in chain[v] if at <= r["at"]][-1:] or [v]
                v = v[0]
            if r["actor"] != recs[v]["actor"]:
                said[v].append((r["at"], verdict, i))
    out = {}
    for kind in ("closure", "head"):
        W = []
        for i in root:
            r = recs[i]
            if kind_of(r) != kind or not named(r["actor"]):
                continue
            s = sorted(said[i])
            fall = next(((at, c) for at, verdict, c in s if verdict == "challenge"), None)
            later = [at for at, x in chain[root[i]] if (at, place[x]) > (r["at"], place[i])]
            W.append({"id": i, "root": root[i], "at": r["at"], "actor": r["actor"], "day": r["at"] // DAY,
                      "wait": (s[0][0] - r["at"]) / HOUR if s else NEVER, "verdict_at": s[0][0] if s else NEVER,
                      "fall": fall, "replaced_at": min(later, default=NEVER)})
        W.sort(key=lambda w: (w["at"], w["id"]))
        last = {}
        for k, w in enumerate(W):
            w["gap"] = (w["at"] - last[w["actor"]]) / HOUR if w["actor"] in last else None
            last[w["actor"]] = w["at"]
            under = [u for u in W[:k] if u["at"] < w["at"] and u["actor"] == w["actor"]
                     and u["root"] != w["root"] and u["verdict_at"] > w["at"] and u["replaced_at"] > w["at"] and w["at"] - u["at"] <= PENDING]
            w["n"] = len(under)
            w["hit"] = any(u["fall"] and u["fall"][0] > w["at"] for u in under)
            w["under"] = under
        for u in W:
            if not u["fall"]:
                continue
            at, c = u["fall"]
            above = [w["root"] for w in W if w["actor"] == u["actor"] and w["root"] != u["root"] and u["at"] < w["at"] < at]
            again, names = set(), set()
            for x in set(above):
                nexts = [recs[y] for t, y in chain[x] if t > at]
                text = [json.dumps(y, ensure_ascii=False) for y in nexts]
                again |= {x} if nexts else set()
                names |= {x} if any(c[:8] in t or u["root"][:8] in t or u["id"][:8] in t for t in text) else set()
            # a work is a version (PLAN.md), so a lineage counts once for each version filed in between (Codex on e99cb2a0)
            u["redone"], u["cited"] = sum(x in again for x in above), sum(x in names for x in above)
            u["redone_lineages"], u["cited_lineages"] = len(again), len(names)
        out[kind] = W
    return out


def mean(xs):
    return sum(xs) / len(xs) if xs else None


def median(xs):
    return statistics.median(xs) if xs else None


def table(W, which="redone"):
    falls = [w for w in W if w["fall"]]
    redone, gap, wait = mean([w[which] for w in falls]), median([w["gap"] for w in W if w["gap"] is not None]), \
        median([w["wait"] for w in W])
    rows = {}
    for lo, hi in BUCKETS:
        b = [w for w in W if lo <= w["n"] <= hi]
        fell = mean([w["hit"] for w in b])
        rows[lo] = {"works": len(b), "fell": fell,
                    "cost": None if None in (fell, redone, gap) else fell * redone * gap}
    return {"works": len(W), "falls": len(falls), "unjudged": sum(w["wait"] == NEVER for w in W), "redone": redone,
            "gap": gap, "wait": wait, "rows": rows}


def bounds(W, which="redone", times=2000):
    """95 % intervals of `wait` and of each bucket's cost, days drawn with replacement."""
    rng, days = random.Random(0), defaultdict(list)
    for w in W:
        days[w["day"]].append(w)
    keys, waits, costs = sorted(days), [], defaultdict(list)
    for _ in range(times):
        t = table([w for d in rng.choices(keys, k=len(keys)) for w in days[d]], which)
        if t["wait"] is not None:
            waits.append(t["wait"])
        for lo, row in t["rows"].items():
            if row["cost"] is not None:
                costs[lo].append(row["cost"])
    ends = lambda xs: [sorted(xs)[int(q * (len(xs) - 1))] for q in (0.025, 0.975)] if xs else None  # noqa: E731
    return ends(waits), {lo: ends(costs[lo]) for lo, _ in BUCKETS}


def advise(W, which="redone"):
    """The rule of PLAN.md on one store's works of one kind."""
    half = len(W) // 2
    fit, test = W[:half], W[half:]
    F, T = table(fit, which), table(test, which)
    wait, cost = bounds(fit, which)
    said, advice, usable, why = {}, 0, True, []
    for lo, _ in BUCKETS:
        c = cost[lo]
        said[lo] = "silent" if F["rows"][lo]["works"] < 20 or not c or not wait else \
            "go on" if c[1] < wait[0] else "wait" if c[0] > wait[1] else "open"
    for lo, _ in BUCKETS:
        if said[lo] != "go on":
            break
        advice = lo
    if min(F["falls"], T["falls"]) < 10:
        usable = False
        why.append("fewer than 10 falls in a half")
    if said[1] == "open":
        usable = False
        why.append("depth 1 is open")
    for lo, _ in BUCKETS:
        c = T["rows"][lo]["cost"]
        if lo <= advice and c is not None and c > T["wait"]:
            usable = False
            why.append("the test half turns depth %d over" % lo)
    p = F["falls"] / half if half else 0
    alone = {}
    for lo, hi in BUCKETS:
        b = [w for w in test if lo <= w["n"] <= hi]
        alone[lo] = {"alone": mean([1 - (1 - p) ** w["n"] for w in b]), "seen": T["rows"][lo]["fell"], "works": len(b)}
    return {"said": said, "advice": advice, "usable": usable, "why": why, "wait95": wait, "cost95": cost, "fit": F,
            "test": T, "independence": alone}


def deep(W):
    """[works filed with three or more pending, those of them under which one fell later]."""
    b = [w["hit"] for w in W if w["n"] >= 3]
    return [len(b), sum(b)]


def main(specs):
    out = {}
    for k, spec in enumerate(specs):
        found = works(records(spec))
        out[spec.rstrip("/").split("/")[-1]] = {
            kind: {**({w: advise(W, w) for w in ("redone", "cited", "redone_lineages", "cited_lineages")} if k == 0 else {"all": table(W)}),
                   "three_or_more": [deep(h) for h in (W[:len(W) // 2], W[len(W) // 2:])],
                   "hours_to_challenge": median([(w["fall"][0] - w["at"]) / HOUR for w in W if w["fall"]])}
            for kind, W in found.items()}
    return out


if __name__ == "__main__":
    print(json.dumps(main(sys.argv[1:] or ["."]), indent=1).replace("Infinity", '"never"'))
