"""Can replay.py see what it counts? Small histories whose answers are known, built as plain records."""
import replay as R

H = R.HOUR


def rec(kind, actor, at, body, lineage=None):
    return {"kind": kind, "actor": actor, "at": int(at * H), "body": body, "lineage": lineage}


def closure(actor, at, lineage, text="x"):
    return rec("entity", actor, at, {"state": "done", "statement": text}, lineage)


def small():
    """a1 (hour 0) falls at 10; a2 (hour 1) stood on it and was redone, citing it; a3 (hour 2) stood on both, untouched;
    a4 (hour 20) is filed when a1 has its verdict; b1 is another author's and rests on nothing."""
    ids = {k: k * 32 for k in ("a1", "a2", "a3", "a4", "b1", "c1", "f2", "e1", "e2")}
    root = lambda k: "0%s" % k[1] * 32  # noqa: E731
    d = {root(k): rec("entity", "a", -1, {"state": "open", "statement": k}) for k in ("a1", "a2", "a3", "a4")}
    d.update({
        ids["a1"]: closure("a", 0, root("a1")), ids["a2"]: closure("a", 1, root("a2")),
        ids["a3"]: closure("a", 2, root("a3")), ids["a4"]: closure("a", 20, root("a4")), ids["b1"]: closure("b", 5, None),
        ids["c1"]: rec("challenge", "c", 10, {"target": ids["a1"]}),
        ids["f2"]: closure("a", 11, ids["a2"], "after " + ids["c1"][:8]),
        ids["e1"]: rec("attest", "a", 0.5, {"target": ids["a1"], "verdict": "accept"}),    # its own author: no verdict
        ids["e2"]: rec("attest", "claims-checker", 0.6, {"target": ids["a1"], "verdict": "accept"})})
    return {w["id"][:2]: w for w in R.works(d)["closure"]}


def history(pairs, share, days):
    """Per day: `pairs` works, each stands on the one before; one in `share` falls and the one above it is redone."""
    d = {}
    for day in range(days):
        for k in range(pairs):
            t, i = day * 24 + k * 0.01, "%032x%032x" % (day + 1, k + 1)
            d[i] = closure("a", t, None)
            fallen = (day * pairs + k) % share == 0
            d["c" * 8 + i[8:]] = rec("challenge", "c", t + 9, {"target": i}) if fallen else \
                rec("attest", "c", t + 9, {"target": i, "verdict": "accept"})
            if k and (day * pairs + k - 1) % share == 0:
                d["f" * 8 + i[8:]] = closure("a", t + 12, i)
                d["e" * 8 + i[8:]] = rec("attest", "c", t + 21, {"target": "f" * 8 + i[8:], "verdict": "accept"})
    return R.works(d)["closure"]


def main():
    w = small()
    bad = []

    def case(name, ok):
        print(name, "ok" if ok else "FAIL")
        if not ok:
            bad.append(name)
    case("DEPTH", (w["a1"]["n"], w["a2"]["n"], w["a3"]["n"], w["b1"]["n"]) == (0, 1, 2, 0))
    case("VERDICT-FREES", [u["id"][:2] for u in w["a4"]["under"]] == ["a3", "f2"])
    d = {"1" * 64: closure("a", 0, None), "2" * 64: closure("a", 167, None), "3" * 64: closure("a", 169, None)}
    case("PENDING-ENDS", [x["n"] for x in R.works(d)["closure"]] == [0, 1, 1])
    case("HIT", w["a2"]["hit"] and w["a3"]["hit"] and not w["a4"]["hit"])
    case("REDONE", (w["a1"]["redone"], w["a1"]["cited"]) == (1, 1))
    d = {"1" * 64: closure("a", 0, None), "2" * 64: closure("a", 1, "1" * 64), "3" * 64: closure("a", 2, "2" * 64),
         "4" * 64: closure("a", 3, None)}
    case("ONE-LINEAGE-ONE-WORK", [x["n"] for x in R.works(d)["closure"]] == [0, 0, 0, 1])
    d = {"1" * 64: closure("a", 0, None), "2" * 64: closure("a", 1, None), "3" * 64: closure("a", 2, "2" * 64),
         "c" * 64: rec("challenge", "c", 5, {"target": "1" * 64}), "4" * 64: closure("a", 6, "3" * 64, "cc" * 4)}
    u = R.works(d)["closure"][0]
    case("REDONE-COUNTS-VERSIONS", (u["redone"], u["cited"], u["redone_lineages"], u["cited_lineages"]) == (2, 2, 1, 1))
    # one second, and the version before has the greater id: it does not replace the one that follows it
    for a, b in (("1", "2"), ("2", "1")):
        d = {a * 64: closure("a", 1, None), b * 64: closure("a", 1, a * 64), "3" * 64: closure("a", 2, None)}
        got = {x["id"][0]: x for x in R.works(d)["closure"]}
        case("SAME-SECOND-VERSIONS-" + a + b, [u["id"][0] for u in got["3"]["under"]] == [b] and got[b]["replaced_at"] == R.NEVER)
    d = {"1" * 64: closure("a", 1, None), "2" * 64: closure("a", 1, None), "3" * 64: closure("a", 2, None)}
    case("SAME-SECOND-IS-NOT-EARLIER", [x["n"] for x in R.works(d)["closure"]] == [0, 0, 2])
    case("OWN-WORD-IS-NO-VERDICT", w["a1"]["wait"] == 10)
    calm, bad_days = R.advise(history(4, 7, 80)), R.advise([dict(x, gap=50.0) for x in history(4, 2, 80)])
    case("GO-ON", calm["usable"] and calm["said"][1] == "go on")
    case("WAIT", bad_days["said"][1] == "wait" and bad_days["advice"] == 0)
    case("FEW-FALLS", not R.advise(history(4, 100, 40))["usable"])
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
