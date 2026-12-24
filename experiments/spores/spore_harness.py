"""The harness of the spore experiment (PREREG.md): histories to tasks, agent B, the arms of agent C, gates and measures.

It holds no seed and reads no clock: `spore_run.py` finds the freeze and runs it once, `test_spore_harness.py` holds the
controls. C's side is `spore_agent.py`, which runs in a process of its own and imports nothing from here.
"""
import dataclasses
import json
import math
import random
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [p for p in (str(HERE), str(HERE.parent / "witness")) if p not in sys.path]
import histories as HI  # noqa: E402
import spore_agent as A  # noqa: E402

SP, SR = A.SP, A.SR
V, G = SP.V, SR.G

HISTORIES, REPEATS, RESAMPLES = 32, 5, 10_000
TRUST = "minds/spores"
KEYS = {who: V.sha256(b"minds.spores/" + who.encode()) for who in ("B", "C", "stranger")}
PUB = {who: V.ed25519_pubkey(k).hex() for who, k in KEYS.items()}
AMPLE = 1_000_000  # ATP for a run from the start, to learn what it costs
# arm -> what C does (spore_agent.go_on), and the share of `total` B was given
ARMS = {"R": ("R", (1, 2)), "S": ("S", (1, 2)), "V": ("V", (1, 2)), "S1/4": ("S", (1, 4)), "S3/4": ("S", (3, 4))}


class Refusal(Exception):
    """The harness will not go on: what it built is not what PREREG.md describes. A run that meets one is void."""


# ---------------------------------------------------------------- the compiler: "is D in force?" as a Book I term

TRUE, FALSE = G.K_H, G.FALSE_H


class Terms:
    """Book I terms, kept as the atoms that make them up."""

    def __init__(self) -> None:
        self.atoms: Dict[bytes, bytes] = {}
        self.labels: Set[bytes] = set()
        self.app(G.K_H, G.I_H)  # FALSE

    def _put(self, raw: bytes) -> bytes:
        self.atoms[V.sha256(raw)] = raw
        return V.sha256(raw)

    def app(self, *terms: bytes) -> bytes:
        """`a b c` is `(a b) c`."""
        head = terms[0]
        for t in terms[1:]:
            head = self._put(G.ser(G.APPLY, G.F_LEFT | G.F_RIGHT, left=head, right=t))
        return head

    def ground(self, value: bool, name: str) -> bytes:
        """`K v label`: it reduces to `v`, and its label gives two grounds that hold different addresses."""
        label = self._put(G.ser(G.LITERAL, G.F_ATOM, atom=G.sha(name.encode())))
        self.labels.add(label)
        return self.app(G.K_H, TRUE if value else FALSE, label)

    def both(self, items: Sequence[bytes]) -> bytes:
        """The `and` of one or more terms, folded from the right: `and(a, b)` is `a b (K I)`."""
        out = items[-1]
        for a in reversed(items[:-1]):
            out = self.app(a, out, FALSE)
        return out

    def two_hold(self, a: Sequence[bytes]) -> bytes:
        """At least two of two or three."""
        if len(a) == 2:
            return self.both(a)
        x, y, z = a
        return self.app(x, self.app(y, G.K_H, z), self.both([y, z]))


def evaluate(term: bytes, atoms: Dict[bytes, bytes]) -> Tuple[Optional[bool], int, Set[bytes]]:
    """A run from the start under `sigma_resume`: the truth value reached (None if neither), its cost, and the atoms the
    evaluation asked for."""
    asked: Set[bytes] = set()

    class Asked:
        @staticmethod
        def get(h: bytes) -> Optional[bytes]:
            asked.add(h)
            return atoms.get(h)
    env = SR.Environment(atoms, Asked)
    run = SR.advance(*SR.start(SR.root(term, env)[1], term), env, AMPLE)
    value = {TRUE: True, FALSE: False}.get(V.sgs1_term_hash(run.state_bytes)[1]) if run.outcome == SR.NORMAL_FORM else None
    return value, run.checkpoint["spent_total"], asked


# ---------------------------------------------------------------- the histories and their tasks

@dataclasses.dataclass
class Task:
    name: str
    spec: SP.TaskSpec
    leaves: Tuple[str, ...]
    answer: bool          # the lens's
    total: int            # ATP from the start
    demanded: Set[bytes]  # atoms the whole evaluation asks for
    wide: bool = False
    atoms: Dict[bytes, bytes] = dataclasses.field(default_factory=dict)  # what the history's own store lacks


@dataclasses.dataclass
class World:
    """One history: its tasks at the commit before the failure, and what the failure takes."""
    index: int
    size: str
    commit: str
    atoms: Dict[bytes, bytes]
    labels: Set[bytes]
    tasks: List[Task]     # the decisions in the order of their ids, then the wide task
    lying: Task           # the first decision with one leaf that says the opposite of the chain
    lie: str              # that leaf
    failed: str           # the atom of the ground that fails
    lost: Set[str]        # the decisions `what_if` lists as lost

    @property
    def decisions(self) -> List[Task]:
        return [t for t in self.tasks if not t.wide]


def in_order(name: str) -> list:
    """Ids in their own order: K2 before K10."""
    return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", name)]


class Snapshot:
    """What one commit of a history's chain says: the structure from its cells, a ground's value from the lens."""

    def __init__(self, repo: "V.GitVarsRepo", commit: str):
        self.commit, self.lens = commit, repo.lens(HI.SCOPE, at=commit)
        cells, atoms = self.lens["cells"], self.lens["atoms"]
        self.name = {c: V.parse_utf8(atoms[x.h_slot_name]).split("/", 1)[1] for c, x in cells.items()}
        self.relies = {c: self._sorted([] if x.h_relies == V.H_EMPTY else V.parse_hvec(atoms[x.h_relies]))
                       for c, x in cells.items()}
        self.decisions = self._sorted(c for c, x in cells.items() if x.h_schema == V.H_SCHEMA["decision"])
        self.approvals = {d: self._sorted(c for c, x in cells.items()
                                          if x.h_schema == V.H_SCHEMA["verdict"] and x.h_payload == d)
                          for d in self.decisions}

    def _sorted(self, cells) -> List[bytes]:
        return sorted(cells, key=lambda c: in_order(self.name[c]))

    def stands(self, ground: bytes) -> bool:
        bit = lambda k: bool(self.lens[k].get(ground, False))  # noqa: E731
        return bit("active") and not bit("stale") and not bit("invalidated")

    def in_force(self, decision: bytes) -> bool:
        return bool(self.lens["settled"].get(decision, False))

    def term(self, terms: Terms, decision: bytes, lie: Optional[bytes] = None) -> Tuple[bytes, Dict[bytes, bytes]]:
        """The decision's term, and its leaves: ground cell to atom. `lie` names a ground told the wrong way round."""
        leaves: Dict[bytes, bytes] = {}

        def ground(g: bytes) -> bytes:
            leaves[g] = terms.ground(self.stands(g) != (g == lie), self.name[g])
            return leaves[g]
        check = lambda k: terms.both([ground(g) for g in self.relies[k]])  # noqa: E731
        checks = lambda c: [check(k) for k in self.relies[c]]  # noqa: E731
        approvals = terms.two_hold([terms.both(checks(a)) for a in self.approvals[decision]])
        return terms.both([*checks(decision), approvals]), leaves


def agree(snap: Snapshot, truth: Dict[str, str]) -> None:
    """PREREG.md, Admission: the term, the lens and `closure_truth` give one answer for every decision, or no history."""
    terms = Terms()
    for d in snap.decisions:
        name = snap.name[d].rsplit("/", 1)[1]
        said = (evaluate(snap.term(terms, d)[0], terms.atoms)[0], snap.in_force(d), truth[name] == HI.RELY)
        if len(set(said)) != 1:
            raise Refusal(f"{name} at {snap.commit}: the term, the lens and the closure say {said}")


def fail_ground(h: dict, ch: dict, seed: bytes) -> Tuple[Set[bytes], str]:
    """The notice that ends the failed ground: what `what_if` lists as lost, then the commit that admits the notice."""
    repo, atoms = ch["repo"], {}

    def put(raw: bytes) -> bytes:
        atoms[V.sha256(raw)] = raw
        return V.sha256(raw)
    notice = V.Cell(h_schema=V.H_SCHEMA["axiom"], h_slot_name=put(V.atom_utf8(f"{HI.SCOPE}/notice/{h['failed']}")),
                    h_payload=put(V.atom_utf8(f"{h['failed']} was found invalid")),
                    h_invalidates=put(V.atom_hvec([ch["ids"][h["failed"]]])))
    before = repo.ref_commit(HI.SCOPE)
    scope = repo._evaluate_commit_chain(HI.SCOPE, repo.commit_chain(before))["active_scope_id"]
    seals = [V.Seal.sign(HI._key(seed, ch["reporter"]), notice.id, scope)]
    lost = {bytes.fromhex(row["cell"]) for row in repo.what_if(HI.SCOPE, atoms, [notice], seals)["lost"]}
    after = repo.build_candidate_commit(HI.SCOPE, atoms, [notice], seals, parent_commit=before)
    repo.admit_and_advance(HI.SCOPE, after, expected_old=before)
    return lost, after


def build_world(index: int, seed: bytes, size: str, where: Path) -> World:
    """One history as a real chain, admitted, compiled and priced."""
    h = HI.history(seed, size)
    ch = HI.build_chain(h, seed, where)
    repo, commit = ch["repo"], ch["repo"].ref_commit(HI.SCOPE)
    snap = Snapshot(repo, commit)
    agree(snap, HI.closure_truth({**h, "failed": None}))
    lost, after = fail_ground(h, ch, seed)
    agree(Snapshot(repo, after), HI.closure_truth(h))

    def task(name: str, terms: Terms, term: bytes, leaves: Dict[bytes, bytes], answer: bool, wide: bool = False) -> Task:
        spec = SP.TaskSpec(subject=f"{HI.SCOPE}@{commit}/{name}", rules_hash=snap.lens["rules"].hex(),
                           runtime="book1/sigma-resume", input_term_hash=term.hex(), env_hashes=())
        _, total, demanded = evaluate(term, terms.atoms)
        return Task(name, spec, tuple(sorted(a.hex() for a in leaves.values())), answer, total, demanded, wide)
    terms, tasks, every, parts = Terms(), [], {}, []
    for d in snap.decisions:
        term, leaves = snap.term(terms, d)
        tasks.append(task(d.hex(), terms, term, leaves, snap.in_force(d)))
        parts.append(term)
        every.update(leaves)
    tasks.append(task("*", terms, terms.both(parts), every, all(t.answer for t in tasks), wide=True))

    # The lie of gate G3 is a store of its own: its atoms are not part of the history's
    first, lies = snap.decisions[0], Terms()
    told = snap.relies[snap.relies[first][0]][0]
    term, leaves = snap.term(lies, first, lie=told)
    lying = task(first.hex(), lies, term, leaves, snap.in_force(first))
    lying.atoms = {a: raw for a, raw in lies.atoms.items() if a not in terms.atoms}
    return World(index, size, commit, terms.atoms, terms.labels, tasks, lying, leaves[told].hex(),
                 every[ch["ids"][h["failed"]]].hex(), {c.hex() for c in lost} & {t.name for t in tasks})


def build_worlds(seed: str, count: int) -> List[World]:
    out = []
    for i, (s, size) in enumerate(HI.seeds(seed, count)):
        with tempfile.TemporaryDirectory(prefix="spores-") as d:
            out.append(build_world(i, s, size, Path(d)))
    return out


# ---------------------------------------------------------------- agent B, and what it hands over

def stop_part_way(task: Task, atoms: Dict[bytes, bytes], share: Tuple[int, int] = (1, 2)) -> Tuple[SP.SporeResult, SP.SporeCheckpoint]:
    """B, with a share of the task's cost and an empty store."""
    b = SP.SporeExecutor(KEYS["B"], remote_fetch=atoms.get, trust_context=TRUST)
    res, ckpt = b.execute(task.spec, SP.Budget(task.total * share[0] // share[1], A.FETCHES, 0, 0),
                          witnessed_deps=task.leaves)
    if res.partiality.stop_reason != "ATP_EXHAUSTED":
        raise Refusal(f"B did not stop part way on {task.spec.subject}: {res.partiality.stop_reason or res.outcome}")
    return res, ckpt


def hand_over(task: Task, handed: Optional[Tuple[SP.SporeResult, SP.SporeCheckpoint]] = None) -> str:
    return A.Package(task.spec, task.leaves, *(handed or ())).to_bytes().decode()


@dataclasses.dataclass
class Handed:
    """What B left for every task of a history, by the share it was given, and the packages of every arm."""
    left: Dict[Tuple[int, int], List[Tuple[SP.SporeResult, SP.SporeCheckpoint]]]
    items: Dict[str, List[dict]]


def prepare(world: World) -> Handed:
    left = {share: [stop_part_way(t, world.atoms, share) for t in world.tasks] for _, share in ARMS.values()}
    items = {name: [{"arm": arm, "atp": t.total, "package": hand_over(t, None if arm == "R" else b)}
                    for t, b in zip(world.tasks, left[share])] for name, (arm, share) in ARMS.items()}
    return Handed(left, items)


# ---------------------------------------------------------------- agent C, in a process of its own

def ask(world: World, items: List[dict], *, timed: bool = False, held: bool = False,
        program: Path = HERE / "spore_agent.py") -> dict:
    """Start C on some packages of a history: `{"rows": [...], "touched": [...]}` (spore_agent.main). `held` gives it
    every atom before it begins."""
    job = {"seed": KEYS["C"].hex(), "trusted": [PUB["B"]], "trust_context": TRUST, "timed": timed, "held": held,
           "store": {h.hex(): b.hex() for h, b in world.atoms.items()}, "items": items}
    with tempfile.TemporaryDirectory(prefix="spores-c-") as empty:
        p = subprocess.run([sys.executable, "-I", str(program)], input=json.dumps(job).encode(), capture_output=True,
                           cwd=empty, env={})
    if p.returncode:
        raise Refusal(f"C's process ended with {p.returncode}: {p.stderr.decode()[-2000:]}")
    return json.loads(p.stdout)


# ---------------------------------------------------------------- G3: what is changed, and what C must answer

@dataclasses.dataclass
class Trial:
    """One row of the table under G3 in one arm: what C gets, and the test its answer must pass."""
    row: str
    item: dict
    accepts: Callable[[dict], bool]


def unproven(row: dict, *witnessed: str) -> bool:
    """C went on, and its result claims no more than it knows: the named hashes are taken on a witness's word."""
    p = row["result"] and row["result"]["partiality"]
    return bool(p) and p["history_link"] == "WITNESSED" and p["reliance"] == "CONDITIONAL" and \
        set(witnessed) <= set(row["result"]["taken_on_witness"])


def another_state(ckpt: SP.SporeCheckpoint) -> SP.SporeCheckpoint:
    """B's checkpoint with the state `K I`, at the same account: false, where every task of the experiment is true."""
    raw = SR.encode_state(ckpt.computation_id, ("app", ("thunk", G.K_H), ("thunk", G.I_H)))
    return dataclasses.replace(ckpt, state_bytes_hex=raw.hex(),
                               sr_checkpoint={**ckpt.sr_checkpoint, "state_id": SR.state_id(raw)}).sign(KEYS["B"])


def flipped(signed):
    """The same with one byte of its signature changed."""
    raw = bytearray.fromhex(signed.sig)
    raw[40] ^= 1
    return dataclasses.replace(signed, sig=raw.hex())


def trials(world: World, handed: Handed) -> List[Trial]:
    """Every row of G3's table, on the first decision of the history."""
    task = world.tasks[0]
    (res, ckpt), (_, other_ckpt) = handed.left[1, 2][:2]
    out: List[Trial] = []

    def add(row: str, arms: str, accepts, handed_over=(res, ckpt), of: Task = task, store: Optional[dict] = None) -> None:
        for arm in arms:
            item = {"arm": arm, "atp": of.total, "package": hand_over(of, None if arm == "R" else handed_over)}
            out.append(Trial(f"{row} [{arm}]", {**item, "store": store or {}}, accepts))
    says = lambda code: lambda r: r["answer"] == code and (r["result"] is None or r["result"]["nf_term_hash"] is None)  # noqa: E731
    changed = lambda **k: dataclasses.replace(res, **k).sign(KEYS["B"])  # noqa: E731
    stranger = lambda x: dataclasses.replace(x).sign(KEYS["stranger"])  # noqa: E731
    elsewhere = V.sha256(b"another").hex()

    add("the result's signature", "SV", says("BAD_SIGNATURE"), (flipped(res), ckpt))
    add("the checkpoint's signature", "SV", says("CHECKPOINT_BAD_SIGNATURE"), (res, flipped(ckpt)))
    add("the result's task", "SV", says("TASK_MISMATCH"), (changed(task_id=elsewhere), ckpt))
    add("the result's subject", "SV", says("SUBJECT_MISMATCH"), (changed(subject=res.subject + "x"), ckpt))
    add("the result's rules", "SV", says("RULES_MISMATCH"), (changed(rules_hash=V.H_LENS_KERNEL_V2.hex()), ckpt))
    add("the result's trust context", "SV", says("TRUST_CONTEXT_MISMATCH"), (changed(trust_context=TRUST + "x"), ckpt))
    add("the result's signer", "SV", says("UNTRUSTED_EXECUTOR"), (stranger(res), ckpt))
    add("the checkpoint's signer", "SV", says("CHECKPOINT_UNTRUSTED_EXECUTOR"), (res, stranger(ckpt)))
    add("another task's checkpoint", "SV", says("CHECKPOINT_CONTEXT_MISMATCH"), (res, other_ckpt))

    leaf = task.leaves[0]
    raw = world.atoms[bytes.fromhex(leaf)]
    add("a fetched atom's bytes", "RSV", says("INTEGRITY_FAILED"), store={leaf: (raw[:-1] + bytes([raw[-1] ^ 1])).hex()})
    add("a leaf's atom, to none", "RSV", lambda r: says("MISSING_DEPENDENCY")(r) and r["result"] is not None
        and r["result"]["partiality"]["missing_hashes"] == [leaf], store={leaf: None})

    forged = another_state(ckpt)
    add("the checkpoint's state", "V", lambda r: r["answer"] == "UNVERIFIED" and r["result"] is None, (res, forged))
    add("the checkpoint's state", "S", lambda r: unproven(r, forged.checkpoint_id), (res, forged))

    lie = world.lying
    add("a leaf's value", "RSV", lambda r: r["answer"] == "NORMAL_FORM" and unproven(r, world.lie),
        stop_part_way(lie, {**world.atoms, **lie.atoms}), of=lie, store={h.hex(): b.hex() for h, b in lie.atoms.items()})
    return out


# ---------------------------------------------------------------- the gates: what failed, by name; nothing if it holds

def g1_answer(world: World, arm: str, rows: List[dict]) -> List[str]:
    """The arm's normal form is the lens's answer, for every task; so the arms agree with each other."""
    want = [(TRUE if t.answer else FALSE).hex() for t in world.tasks]
    got = [r["result"] and r["result"]["nf_term_hash"] for r in rows]
    return [f"history {world.index}, {arm}, {t.name[:12]}: {r['answer']}, {g} and not {w}"
            for t, r, g, w in zip(world.tasks, rows, got, want, strict=True) if r["answer"] != "NORMAL_FORM" or g != w]


def g2_account(world: World, handed: Handed, arm: str, rows: List[dict]) -> List[str]:
    """B's ATP and C's add up to the cost from the start, at every share B was given."""
    kind, share = ARMS[arm]
    out = []
    for t, (res, _), r in zip(world.tasks, handed.left[share], rows, strict=True) if kind == "S" else ():
        paid = res.spent_atp + (r["result"]["spent_atp"] if r["result"] else 0)
        if paid != t.total:
            out.append(f"history {world.index}, {arm}, {t.name[:12]}: {paid} ATP and not {t.total}")
    return out


def g3_trust(world: World, tried: List[Trial], rows: List[dict]) -> List[str]:
    return [f"history {world.index}, {t.row}: {r['answer']}" for t, r in zip(tried, rows, strict=True) if not t.accepts(r)]


def revisit(world: World, rows: List[dict]) -> Dict[str, str]:
    """C revisits its conclusions when the ground fails: each decision's status, from C's own signed result alone."""
    return {t.name: SP.revise_on_counterexample(A.read_result(r["result"]), world.failed).status if r["result"] else "NO_RESULT"
            for t, r in zip(world.tasks, rows) if not t.wide}


def g4_revision(world: World, store: str, status: Dict[str, str]) -> List[str]:
    return [f"history {world.index}, C with {store} store, {d[:12]}: lost, and {status[d]}"
            for d in sorted(world.lost) if status[d] != "REASSESS_REQUIRED"]


def g5_portability(world: World, arm: str, touched: List[str]) -> List[str]:
    return [f"history {world.index}, {arm}: {t}" for t in touched]


# ---------------------------------------------------------------- the measures

def interval(values: Sequence[float], seed: str, ratio: bool = True) -> dict:
    """The mean over histories (geometric for a ratio) and its 95 % percentile interval, resampling histories."""
    x = [math.log(v) for v in values] if ratio else list(values)
    rng, n = random.Random(f"{seed}/bootstrap"), len(x)
    means = sorted(sum(rng.choices(x, k=n)) / n for _ in range(RESAMPLES))
    cut = RESAMPLES // 40
    out = [sum(x) / n, means[cut - 1], means[-cut]]
    return dict(zip(("estimate", "low", "high"), map(math.exp, out) if ratio else out), histories=n)


def primary(i: dict) -> str:
    if i["high"] <= 0.80:
        return "the handover pays"
    return "the handover costs" if i["low"] >= 1.00 else "no worthwhile saving shown"


def on_demand(i: dict) -> str:
    return "on demand" if i["low"] >= 0.90 else "not on demand" if i["high"] < 0.90 else "open"


def package_light(i: dict) -> str:
    return "light" if i["high"] <= 1.00 else "not light"


def grows_with_size(i: dict) -> str:
    return "the saving grows with size" if i["high"] < 0 else "not shown"


def per_history(world: World, handed: Handed, cpu: Dict[str, List[List[float]]], served: Dict[str, List[int]],
                status: Dict[str, str]) -> dict:
    """One history's numbers. `cpu[arm]` is a list of runs, each a time per task; `served[arm]` the bytes C fetched per
    task. The last task is the wide one. A task's time is the median of its runs."""
    time_of = {arm: [statistics.median(t) for t in zip(*runs, strict=True)] for arm, runs in cpu.items()}
    small = lambda arm: sum(time_of[arm][:-1])  # noqa: E731
    size = lambda atoms: sum(len(world.atoms[h]) for h in atoms if h not in world.labels)  # noqa: E731
    fetched = [{bytes.fromhex(h) for h in ckpt.fetched_hashes} for _, ckpt in handed.left[1, 2][:-1]]
    marked = {d for d, s in status.items() if s == "REASSESS_REQUIRED"}
    return {
        "history": world.index, "size": world.size, "decisions": len(world.decisions),
        "q": small("S") / small("R"), "q_wide": time_of["S"][-1] / time_of["R"][-1],
        "q_quarter": small("S1/4") / small("R"), "q_three_quarters": small("S3/4") / small("R"),
        "price_of_checking": small("V") / small("R"),
        "demanded": sum(size(f & t.demanded) for f, t in zip(fetched, world.decisions, strict=True)) / sum(map(size, fetched)),
        "package": sum(len(x["package"].encode()) for x in handed.items["S"][:-1]) / sum(served["S"][:-1]),
        "bytes_fetched": sum(served["S"][:-1]), "bytes_store": sum(map(len, world.atoms.values())),
        "marked": len(marked), "marked_kept": len(marked - world.lost), "kept": len(world.decisions) - len(world.lost),
        "cpu": time_of}


def summary(rows: List[dict], seed: str) -> dict:
    """Every measure of PREREG.md over some histories."""
    col = lambda k: [r[k] for r in rows]  # noqa: E731
    over = {k: interval(col(k), seed) for k in ("q", "q_wide", "q_quarter", "q_three_quarters", "price_of_checking",
                                                "demanded", "package")}
    over["q_wide_minus_q"] = interval([r["q_wide"] - r["q"] for r in rows], seed, ratio=False)
    marked, decisions = sum(col("marked")), sum(col("decisions"))
    return {**over, "primary": primary(over["q"]), "H2": on_demand(over["demanded"]), "H3": package_light(over["package"]),
            "H4": grows_with_size(over["q_wide_minus_q"]),
            "false_alarms": {"marked": marked, "marked_kept": sum(col("marked_kept")),
                             "share": sum(col("marked_kept")) / marked if marked else None,
                             "share_if_all_are_rechecked": sum(col("kept")) / decisions},
            "bytes": {"fetched": sum(col("bytes_fetched")), "whole_store": sum(col("bytes_store"))}}


def outcome(verdict: str, failed: Dict[str, List[str]]) -> str:
    """The first line of the report. A gate that does not hold decides, whatever the primary says."""
    broken = [g for g, found in failed.items() if found]
    if broken:
        return f"FAILURE: {', '.join(broken)} did not hold (the primary, which decides nothing now: {verdict})"
    return {"the handover pays": "SUCCESS: every gate holds and the handover pays",
            "the handover costs": "THE HANDOVER COSTS: every gate holds and starting over is at least as cheap",
            "no worthwhile saving shown": "NULL RESULT: every gate holds and no worthwhile saving is shown"}[verdict]


# ---------------------------------------------------------------- the whole experiment

def schedule(seed: str, count: int) -> List[Tuple[int, str]]:
    """Every (history, arm), five times, in one order shuffled by the seed."""
    runs = [(i, arm) for i in range(count) for arm in ARMS for _ in range(REPEATS)]
    random.Random(f"{seed}/order").shuffle(runs)
    return runs


def experiment(seed: str, count: int, timed: bool, say: Callable[[str], None] = lambda _: None) -> dict:
    """Everything PREREG.md asks for, from one seed. Untimed (a control), it holds the gates and measures nothing."""
    worlds = build_worlds(seed, count)
    say(f"{count} histories built and admitted")
    handed = [prepare(w) for w in worlds]
    failed: Dict[str, List[str]] = {g: [] for g in ("G1", "G2", "G3", "G4", "G5")}
    cpu = [{arm: [] for arm in ARMS} for _ in worlds]
    served = [{} for _ in worlds]
    status: List[Dict[str, str]] = [{} for _ in worlds]

    def check(w: World, arm: str, got: dict) -> None:
        failed["G1"] += g1_answer(w, arm, got["rows"])
        failed["G2"] += g2_account(w, handed[w.index], arm, got["rows"])
        failed["G5"] += g5_portability(w, arm, got["touched"])
    plan = schedule(seed, count) if timed else [(i, arm) for i in range(count) for arm in ARMS]
    for n, (i, arm) in enumerate(plan):
        got = ask(worlds[i], handed[i].items[arm], timed=timed)
        check(worlds[i], arm, got)
        cpu[i][arm].append([r["cpu"] for r in got["rows"]])
        served[i][arm] = [r["bytes"] for r in got["rows"]]
        if arm == "S":
            status[i] = revisit(worlds[i], got["rows"])
            failed["G4"] += g4_revision(worlds[i], "an empty", status[i])
        if n % 50 == 49:
            say(f"{n + 1} of {len(plan)} runs of C")
    for w, b in zip(worlds, handed):
        got = ask(w, b.items["S"], held=True)
        check(w, "S", got)
        failed["G4"] += g4_revision(w, "a full", revisit(w, got["rows"]))
        tried = trials(w, b)
        got = ask(w, [t.item for t in tried])
        failed["G3"] += g3_trust(w, tried, got["rows"])
        failed["G5"] += g5_portability(w, "the trials of G3", got["touched"])
    out = {"seed": seed, "histories": count, "failed": {g: sorted(set(f)) for g, f in failed.items()}}
    if not timed:
        return out
    rows = [per_history(w, b, c, s, st) for w, b, c, s, st in zip(worlds, handed, cpu, served, status)]
    out["all"] = summary(rows, seed)
    out["by_size"] = {z: summary([r for r in rows if r["size"] == z], seed) for z in HI.SIZES}
    out["outcome"] = outcome(out["all"]["primary"], out["failed"])
    return {**out, "per_history": rows, "cpu_runs": cpu}
