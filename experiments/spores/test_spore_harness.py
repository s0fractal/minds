#!/usr/bin/env python3
"""Controls of the spore experiment's harness (PREREG.md): every gate is shown to fail when what it guards is broken.

    .venv/bin/python experiments/spores/test_spore_harness.py
    .venv/bin/python experiments/spores/test_spore_harness.py --mutants

Every history here comes from a seed that begins with `control-`. No arm is timed: where a time is needed, it is given.
"""
import contextlib
import dataclasses
import io
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import spore_harness as H  # noqa: E402
import spore_run as R  # noqa: E402

A, SP, V = H.A, H.SP, H.V
_MADE = {}


def made():
    """One history of size S, and what B left on it."""
    if not _MADE:
        world = H.build_worlds("control-a", 1)[0]
        _MADE.update(world=world, handed=H.prepare(world))
    return _MADE["world"], _MADE["handed"]


def sabotaged(body: str) -> Path:
    """C's program with something of it broken: `body` runs after its imports and before its work."""
    path = Path(tempfile.mkdtemp(prefix="spores-sabotage-")) / "c.py"
    path.write_text(f"import sys\nsys.path.insert(0, {str(HERE)!r})\nimport spore_agent as A\nSP = A.SP\n{body}\nA.main()\n")
    return path


def given_times(world, items, *, timed=False, held=False, program=None, _ask=H.ask):
    """`ask` without a clock: S is told to take half of R's time on every task, V all of it."""
    got = _ask(world, items, held=held)
    if timed:
        for r, item in zip(got["rows"], items):
            r["cpu"] = 0.5 if item["arm"] == "S" else 1.0
    return got


class TestSporeHarness(unittest.TestCase):
    def test_01_the_compiler(self):
        """`and` and two-of-three over every input; two grounds that hold have different addresses."""
        for n in (1, 2, 3):
            for bits in itertools.product((True, False), repeat=n):
                t = H.Terms()
                g = [t.ground(b, f"ground/G{i}") for i, b in enumerate(bits)]
                self.assertEqual(len(set(g)), n)
                self.assertEqual(H.evaluate(t.both(g), t.atoms)[0], all(bits))
                if n > 1:
                    self.assertEqual(H.evaluate(t.two_hold(g), t.atoms)[0], sum(bits) >= 2)
        self.assertEqual(sorted(["K10", "K2", "K1"], key=H.in_order), ["K1", "K2", "K10"])

    def test_02_admission_refuses_a_disagreement(self):
        """The term, the lens and the closure must agree before the failure and after it."""
        truth = H.HI.closure_truth
        wrong = {H.HI.RELY: H.HI.DROP, H.HI.DROP: H.HI.RELY}
        for when in ("before", "after"):
            def lie(h):
                out = truth(h)
                if (h["failed"] is None) == (when == "before"):
                    out["D03"] = wrong[out["D03"]]
                return out
            with mock.patch.object(H.HI, "closure_truth", lie), self.assertRaisesRegex(H.Refusal, "^D03 at"):
                H.build_worlds("control-a", 1)

    def test_03_the_package_has_one_form(self):
        world, handed = made()
        raw = handed.items["S"][0]["package"].encode()
        pkg = A.read_package(raw)
        self.assertEqual((pkg.result, pkg.checkpoint), handed.left[1, 2][0])
        self.assertTrue(pkg.result.verify_signature() and pkg.checkpoint.verify_signature())
        doc = json.loads(raw)
        bad = [raw + b" ", raw[:-1], b"[]", b"{}", json.dumps(doc).encode()]
        for change in ({"more": 1}, {"result": {**doc["result"], "more": 1}}, {"leaves": 3},
                       {"task": {**doc["task"], "more": 1}},
                       {"checkpoint": {k: v for k, v in doc["checkpoint"].items() if k != "sig"}},
                       {"checkpoint": {**doc["checkpoint"], "state_bytes_hex": doc["checkpoint"]["state_bytes_hex"] + "00"}}):
            bad.append(SP._canon({**doc, **change}))
        bad.append(SP._canon({k: v for k, v in doc.items() if k != "checkpoint"}))
        for b in bad:
            with self.assertRaises(A.PackageError):
                A.read_package(b)

    def test_04_every_gate_holds_and_nothing_is_timed(self):
        out = H.experiment("control-a", 1, timed=False)
        self.assertEqual(out["failed"], {g: [] for g in ("G1", "G2", "G3", "G4", "G5")})
        self.assertEqual(set(out), {"seed", "histories", "failed"})

    def test_05_g1_fails_on_another_answer(self):
        world, handed = made()
        lie = {"arm": "R", "atp": world.lying.total, "package": H.hand_over(world.lying),
               "store": {h.hex(): b.hex() for h, b in world.lying.atoms.items()}}
        rows = H.ask(world, [lie, *handed.items["R"][1:]])["rows"]
        self.assertEqual(rows[0]["answer"], "NORMAL_FORM")
        failed = H.g1_answer(world, "R", rows)
        self.assertEqual(len(failed), 1)
        self.assertIn(world.tasks[0].name[:12], failed[0])
        paused = H.ask(world, [{**i, "atp": 1} for i in handed.items["R"]])["rows"]
        self.assertEqual(len(H.g1_answer(world, "R", paused)), len(world.tasks))

    def test_06_g2_fails_when_c_does_bs_part_again(self):
        world, handed = made()
        for arm in ("S", "S1/4", "S3/4"):
            self.assertEqual(H.g2_account(world, handed, arm, H.ask(world, handed.items[arm])["rows"]), [])
        again = H.ask(world, handed.items["R"])["rows"]
        self.assertEqual(len(H.g2_account(world, handed, "S", again)), len(world.tasks))

    def test_07_g3_fails_on_what_was_not_changed_and_on_a_c_that_does_not_look(self):
        """No row's test accepts C's answer to the honest package, and a C without a check fails the rows of that check."""
        world, handed = made()
        tried = H.trials(world, handed)
        self.assertEqual(len(tried), 9 * 2 + 3 * 3 + 2)
        self.assertEqual(H.g3_trust(world, tried, H.ask(world, [t.item for t in tried])["rows"]), [])
        honest = H.ask(world, [handed.items[t.item["arm"]][0] for t in tried])["rows"]
        self.assertEqual(len(H.g3_trust(world, tried, honest)), len(tried))
        then = ("import dataclasses\nwas = SP.SporeExecutor.execute\ndef execute(self, *a, **k):\n    {}\n"
                "    res, ckpt = was(self, *a, **k)\n    if res.outcome == 'NORMAL_FORM':\n"
                "        res.partiality = dataclasses.replace(res.partiality, {})\n    return res, ckpt\n"
                "SP.SporeExecutor.execute = execute")
        for body, rows in (
                ("SP.SporeResult.verify_signature = lambda self: True", {"the result's signature"}),
                ("SP.SporeCheckpoint.verify_signature = lambda self: True", {"the checkpoint's signature"}),
                ("A.replayed = lambda *a: True", {"the checkpoint's state"}),
                (then.format("k['witnessed_deps'] = ()", ""), {"a leaf's value"}),
                (then.format("", "reliance='RELIABLE'"), {"the checkpoint's state", "a leaf's value"}),
                (then.format("", "history_link='VERIFIED_HERE'"), {"the checkpoint's state", "a leaf's value"})):
            got = H.ask(world, [t.item for t in tried], program=sabotaged(body))["rows"]
            failed = H.g3_trust(world, tried, got)
            self.assertEqual({f.split(", ", 1)[1].split(" [")[0] for f in failed}, rows, body)

    def test_08_g4_fails_on_the_defect_k1(self):
        """A C that records only what it fetched misses the failure when it held every atom before."""
        world, handed = made()
        self.assertTrue(world.lost)
        k1 = ("was = SP.SporeExecutor._fetch_needed\ndef only_fetched(self, *a):\n    r = was(self, *a)\n"
              "    return (*r[:4], r[3], *r[5:])\nSP.SporeExecutor._fetch_needed = only_fetched")
        for held, program, missed in ((False, None, 0), (True, None, 0), (False, k1, 0), (True, k1, len(world.lost))):
            extra = {"program": sabotaged(program)} if program else {}
            status = H.revisit(world, H.ask(world, handed.items["S"], held=held, **extra)["rows"])
            self.assertEqual(len(H.g4_revision(world, "a", status)), missed, (held, bool(program)))

    def test_09_g5_fails_on_a_c_that_looks_elsewhere(self):
        world, handed = made()
        items = handed.items["S"][:1]
        self.assertEqual(H.ask(world, items)["touched"], [])
        for look, event in (("open('/dev/null').close()", "open"), ("import os; os.listdir('/')", "os.listdir"),
                            ("import socket; socket.socket().connect_ex(('127.0.0.1', 9))", "socket.")):
            body = f"was = A.go_on\ndef go_on(*a):\n    {look}\n    return was(*a)\nA.go_on = go_on"
            touched = H.ask(world, items, program=sabotaged(body))["touched"]
            self.assertTrue(any(t.startswith(event) for t in touched), touched)
            self.assertTrue(H.g5_portability(world, "S", touched))

    def test_10_the_clock_runs_from_the_package_to_the_result(self):
        """With a counter in place of the clock: read twice for a package when timed, never when not."""
        world, handed = made()
        job = {"seed": H.KEYS["C"].hex(), "trusted": [H.PUB["B"]], "trust_context": H.TRUST, "held": False}
        ticks = itertools.count(0, 3)
        order = []
        go_on, made_by = A.go_on, SP.SporeExecutor.__init__
        with mock.patch.object(A.time, "process_time", lambda: order.append("clock") or next(ticks)), \
                mock.patch.object(A, "go_on", lambda *a: order.append("work") or go_on(*a)), \
                mock.patch.object(SP.SporeExecutor, "__init__", lambda s, *a, **k: order.append("C") or made_by(s, *a, **k)):
            self.assertEqual(A.one({**job, "timed": True}, world.atoms, handed.items["S"][0])["cpu"], 3)
            self.assertEqual(order, ["C", "clock", "work", "clock"])
            self.assertIsNone(A.one({**job, "timed": False}, world.atoms, handed.items["S"][0])["cpu"])
            self.assertEqual(order.count("clock"), 2)

    def test_11_q_from_given_times(self):
        """A task's time is the median of its runs, q the ratio of sums over the decisions, the wide task apart."""
        world, handed = made()
        n = len(world.decisions)
        runs = lambda each, wide: [[each] * n + [wide], [each] * n + [wide], [each * 50] * n + [wide * 50]]  # noqa: E731
        cpu = {"R": runs(2.0, 10.0), "S": runs(1.0, 2.0), "V": runs(3.0, 9.0), "S1/4": runs(1.5, 1.0), "S3/4": runs(0.5, 1.0)}
        served = {arm: [100] * n + [7] for arm in H.ARMS}
        status = {t.name: "REASSESS_REQUIRED" for t in world.decisions}
        row = H.per_history(world, handed, cpu, served, status)
        self.assertEqual([row[k] for k in ("q", "q_wide", "q_quarter", "q_three_quarters", "price_of_checking")],
                         [0.5, 0.2, 0.75, 0.25, 1.5])
        self.assertEqual(row["package"], sum(len(i["package"]) for i in handed.items["S"][:-1]) / (100 * n))
        self.assertEqual((row["marked"], row["marked_kept"], row["kept"]), (n, n - len(world.lost), n - len(world.lost)))
        # what is asked for is counted once, without labels, and against what B fetched
        lit = lambda h: world.atoms[h][0] == H.G.LITERAL  # noqa: E731
        size = lambda hs: sum(len(world.atoms[h]) for h in hs if not lit(h))  # noqa: E731
        closure = [{bytes.fromhex(h) for h in c.fetched_hashes} for _, c in handed.left[1, 2][:-1]]
        self.assertEqual(row["demanded"], sum(size(t.demanded) for t in world.decisions) / sum(map(size, closure)))

    def test_12_intervals_and_verdicts(self):
        i = H.interval([0.5, 2.0] * 16, "control-i")
        self.assertAlmostEqual(i["estimate"], 1.0)
        self.assertTrue(0.6 < i["low"] < 1 < i["high"] < 1.6)
        self.assertEqual(i, H.interval([0.5, 2.0] * 16, "control-i"))
        self.assertNotEqual(i, H.interval([0.5, 2.0] * 16, "control-j"))
        self.assertAlmostEqual(H.interval([-1.0, 3.0], "control-i", ratio=False)["estimate"], 1.0)
        at = lambda low, high: {"estimate": low, "low": low, "high": high}  # noqa: E731
        pays, costs, null = "the handover pays", "the handover costs", "no worthwhile saving shown"
        for low, high, want in ((0.5, 0.80, pays), (0.5, 0.81, null), (0.81, 0.99, null), (0.99, 1.2, null),
                                (1.0, 1.2, costs)):
            self.assertEqual(H.primary(at(low, high)), want)
        self.assertEqual([H.on_demand(at(*x)) for x in ((0.90, 1), (0.8, 0.95), (0.8, 0.90), (0.8, 0.89))],
                         ["on demand", "open", "open", "not on demand"])
        self.assertEqual([H.package_light(at(0, x)) for x in (1.0, 1.01)], ["light", "not light"])
        self.assertEqual([H.grows_with_size(at(-1, x)) for x in (-0.01, 0)], ["the saving grows with size", "not shown"])
        holds = {g: [] for g in ("G1", "G2")}
        self.assertTrue(H.outcome(pays, holds).startswith("SUCCESS"))
        self.assertTrue(H.outcome(null, holds).startswith("NULL RESULT"))
        self.assertTrue(H.outcome(costs, holds).startswith("THE HANDOVER COSTS"))
        self.assertRegex(H.outcome(pays, {**holds, "G2": ["x"]}), "^FAILURE: G2 ")

    def test_13_the_whole_run_on_given_times(self):
        """The timed path from the seed to the verdict, with the clock's readings given: five runs of every arm."""
        runs = H.schedule("control-a", 3)
        self.assertEqual({runs.count(x) for x in runs}, {5})
        self.assertEqual(len(runs), 3 * len(H.ARMS) * 5)
        self.assertNotEqual([i for i, _ in runs], sorted(i for i, _ in runs))
        world, handed = made()
        with mock.patch.object(H, "build_worlds", lambda seed, count: [world]), \
                mock.patch.object(H, "ask", given_times), mock.patch.object(H, "REPEATS", 2), \
                mock.patch.object(H, "RESAMPLES", 100), mock.patch.object(H.HI, "SIZES", {"S": ()}):
            out = json.loads(json.dumps(H.experiment("control-a", 1, timed=True)))
        self.assertAlmostEqual(out["all"]["q"]["estimate"], 0.5)
        self.assertAlmostEqual(out["all"]["price_of_checking"]["estimate"], 1.0)
        self.assertEqual(out["outcome"], "SUCCESS: every gate holds and the handover pays")

    def test_14_the_runner_finds_the_freeze_or_refuses(self):
        with tempfile.TemporaryDirectory(prefix="spores-freeze-") as d:
            root = Path(d)
            git = lambda *a: R.git(root, "-c", "user.name=c", "-c", "user.email=c@invalid", *a)  # noqa: E731

            def put(path, text):
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_text(text)

            def merge(path, text):
                git("checkout", "-q", "-b", "work")
                put(path, text)
                git("add", "-A")
                git("commit", "-q", "-m", path)
                git("checkout", "-q", "main")
                git("merge", "-q", "--no-ff", "-m", f"merge {path}", "work")
                git("branch", "-q", "-D", "work")
                return git("rev-parse", "HEAD")

            def refused(why):
                with self.assertRaisesRegex(SystemExit, why):
                    R.find_freeze(root)
            git("init", "-q", "-b", "main")
            frozen = ("experiments/theses/spore.py", "experiments/witness/histories.py", "vars1.py", "requirements.txt",
                      "verify/minds_verify.py", "kernel/run.mjs")
            for f in frozen:
                put(f, "1")
            git("add", "-A")
            git("commit", "-q", "-m", "start")
            merge(f"{R.HOME}/PREREG.md", "1")
            refused("no freeze yet")
            freeze = merge(f"{R.HOME}/spore_run.py", "1")
            self.assertEqual(R.find_freeze(root), freeze)
            merge("README.md", "1")
            merge(f"{R.HOME}/REPORT.md", "1")
            put(f"{R.HOME}/run/result.json", "1")
            self.assertEqual(R.find_freeze(root), freeze)
            for f in (*frozen, f"{R.HOME}/spore_run.py", f"{R.HOME}/PREREG.md"):
                put(f, "2")
                refused(f"differs from the freeze {freeze}: {f}")
                put(f, "1")
            put(f"{R.HOME}/more.py", "1")
            refused("more.py")
            (root / R.HOME / "more.py").unlink()
            self.assertNotEqual(merge(f"{R.HOME}/spore_run.py", "3"), freeze)
            self.assertNotEqual(R.find_freeze(root), freeze)
            put(f"{R.HOME}/spore_run.py", "4")
            git("commit", "-q", "-a", "-m", "straight to main")
            refused("not a merge")

    def test_15_one_run_counts(self):
        """With a result there, the runner does nothing; and it takes no seed."""
        with tempfile.TemporaryDirectory(prefix="spores-once-") as d, contextlib.redirect_stdout(io.StringIO()), \
                mock.patch.object(R, "ROOT", Path(d)), mock.patch.object(R, "find_freeze", lambda root: "control-f"), \
                mock.patch.object(H, "experiment", side_effect=AssertionError("it ran")):
            (Path(d) / R.HOME / "run").mkdir(parents=True)
            with self.assertRaises(SystemExit):
                R.main(["--seed=control-x"])
            (Path(d) / R.HOME / "run" / "result.json").write_text("{}")
            with self.assertRaisesRegex(SystemExit, "one run counts"):
                R.main([])
            self.assertFalse((Path(d) / R.HOME / "run" / "started.jsonl").exists())


# ---------------------------------------------------------------- mutants (--mutants): file, text, replacement, test

HARNESS, AGENT, RUN = "spore_harness.py", "spore_agent.py", "spore_run.py"
MUTANTS = [
    (HARNESS, "self.app(y, G.K_H, z)", "self.app(y, z, G.K_H)", "test_01_the_compiler"),
    (HARNESS, "int(x) if x.isdigit() else x", "x", "test_01_the_compiler"),
    (HARNESS, "    agree(Snapshot(repo, after), HI.closure_truth(h))\n", "", "test_02_admission_refuses_a_disagreement"),
    (HARNESS, "    agree(snap, HI.closure_truth({**h, \"failed\": None}))\n", "", "test_02_admission_refuses_a_disagreement"),
    (AGENT, "    if not same:", "    if False:", "test_03_the_package_has_one_form"),
    (AGENT, "resume_from=ckpt,", "resume_from=None,", "test_04_every_gate_holds_and_nothing_is_timed"),
    (AGENT, "witnessed_deps=pkg.leaves", "witnessed_deps=()", "test_04_every_gate_holds_and_nothing_is_timed"),
    (AGENT, 'if arm == "V" and not replayed(ex, pkg.task, ckpt):', "if False:", "test_04_every_gate_holds_and_nothing_is_timed"),
    (AGENT, "expected_trust_context=ex.trust_context", "expected_trust_context=None",
     "test_04_every_gate_holds_and_nothing_is_timed"),
    (HARNESS, 'if r["answer"] != "NORMAL_FORM" or g != w', 'if r["answer"] != "NORMAL_FORM"',
     "test_05_g1_fails_on_another_answer"),
    (HARNESS, "        if paid != t.total:", "        if paid < t.total:", "test_06_g2_fails_when_c_does_bs_part_again"),
    (HARNESS, "set(witnessed) <= set(row", "set() <= set(row",
     "test_07_g3_fails_on_what_was_not_changed_and_on_a_c_that_does_not_look"),
    (HARNESS, 'and p["reliance"] == "CONDITIONAL"', "",
     "test_07_g3_fails_on_what_was_not_changed_and_on_a_c_that_does_not_look"),
    (HARNESS, 'p["history_link"] == "WITNESSED" and ', "",
     "test_07_g3_fails_on_what_was_not_changed_and_on_a_c_that_does_not_look"),
    (HARNESS, 'if status[d] != "REASSESS_REQUIRED"]', 'if status[d] == "NO_RESULT"]', "test_08_g4_fails_on_the_defect_k1"),
    (HARNESS, '"held": held,', '"held": False,', "test_08_g4_fails_on_the_defect_k1"),
    (AGENT, "    watch(seen)\n", "", "test_09_g5_fails_on_a_c_that_looks_elsewhere"),
    (AGENT, "    begun = clock()\n    try:\n", "    try:\n        begun = 0\n",
     "test_10_the_clock_runs_from_the_package_to_the_result"),
    (HARNESS, "statistics.median(t)", "statistics.mean(t)", "test_11_q_from_given_times"),
    (HARNESS, "sum(time_of[arm][:-1])", "sum(time_of[arm])", "test_11_q_from_given_times"),
    (HARNESS, "for h in atoms if h not in world.labels", "for h in atoms", "test_11_q_from_given_times"),
    (HARNESS, 'if i["high"] <= 0.80:', 'if i["estimate"] <= 0.80:', "test_12_intervals_and_verdicts"),
    (HARNESS, 'if i["high"] <= 0.80:', 'if i["high"] <= 0.85:', "test_12_intervals_and_verdicts"),
    (HARNESS, "    if broken:", "    if False:", "test_12_intervals_and_verdicts"),
    (HARNESS, 'random.Random(f"{seed}/bootstrap")', "random.Random(0)", "test_12_intervals_and_verdicts"),
    (HARNESS, "for _ in range(REPEATS)]", "for _ in range(1)]", "test_13_the_whole_run_on_given_times"),
    (HARNESS, "    random.Random(f\"{seed}/order\").shuffle(runs)\n", "", "test_13_the_whole_run_on_given_times"),
    (RUN, "    if changed:", "    if False:", "test_14_the_runner_finds_the_freeze_or_refuses"),
    (RUN, '"verify/minds_verify.py", ', "", "test_14_the_runner_finds_the_freeze_or_refuses"),
    (RUN, '    if (run / "result.json").exists():', "    if False:", "test_15_one_run_counts"),
]


def copy_tree(tree: Path) -> Path:
    """What the harness runs on, and nothing else."""
    for part in ("experiments/spores", "experiments/theses", "experiments/witness", "verify", "kernel", "kernel2"):
        shutil.copytree(ROOT / part, tree / part, ignore=shutil.ignore_patterns("target", "__pycache__", "run"))
    for part in ("vars1.py", "meter.py"):
        shutil.copy2(ROOT / part, tree / part)
    return tree


def run_test(tree: Path, test: str):
    p = subprocess.run([sys.executable, str(tree / R.HOME / "test_spore_harness.py"), f"TestSporeHarness.{test}"],
                       capture_output=True, text=True)
    return p.returncode, p.stderr


def run_mutant(mutant) -> str:
    """One mutant in a copy of its own; its test must fail, on an assertion. Empty when it does."""
    name, find, put, test = mutant
    with tempfile.TemporaryDirectory(prefix="spores-mutant-") as d:
        path = copy_tree(Path(d)) / R.HOME / name
        source = path.read_text()
        if source.count(find) != 1:
            return f"BAD_MUTANT: found {source.count(find)} times"
        path.write_text(source.replace(find, put))
        code, err = run_test(Path(d), test)
        return "" if code and "AssertionError" in err else f"SURVIVED\n{err[-600:]}"


def run_mutants() -> int:
    """All of them, one worker per CPU. Nothing here is timed, so they may share the machine."""
    with ThreadPoolExecutor(os.cpu_count()) as pool, tempfile.TemporaryDirectory(prefix="spores-mutants-") as d:
        tree, tests = copy_tree(Path(d)), sorted({m[3] for m in MUTANTS})
        for test, (code, err) in zip(tests, pool.map(lambda t: run_test(tree, t), tests)):
            if code:
                print(f"BASELINE_RED {test}\n{err}")
                return 2
        survived = 0
        for n, (m, how) in enumerate(zip(MUTANTS, pool.map(run_mutant, MUTANTS)), 1):
            print(f"SH-M{n} {m[3]}: {how or 'KILLED'}", flush=True)
            survived += bool(how)
    print(f"spore harness mutants: {len(MUTANTS) - survived}/{len(MUTANTS)} killed")
    return 1 if survived else 0


if __name__ == "__main__":
    if "--mutants" in sys.argv:
        sys.exit(run_mutants())
    unittest.main()
