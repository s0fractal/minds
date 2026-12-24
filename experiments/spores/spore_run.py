#!/usr/bin/env python3
"""The one run of the spore experiment (PREREG.md). It takes no seed: it finds the freeze, and refuses anything else.

    .venv/bin/python experiments/spores/spore_run.py --check   # is this checkout the frozen one? runs nothing
    .venv/bin/python experiments/spores/spore_run.py           # the run: writes experiments/spores/run/

The freeze is the last merge into `main` that changed `experiments/spores/` outside `run/` and `REPORT.md`, which the run
itself leaves there. A run that was interrupted starts from its beginning; `run/started.jsonl` keeps every start.
"""
import datetime
import json
import os
import platform
import subprocess
import sys
from pathlib import Path
from typing import List

ROOT = Path(__file__).resolve().parents[2]
HOME = "experiments/spores"
OWN = [HOME, f":(exclude){HOME}/run", f":(exclude){HOME}/REPORT.md"]
# PREREG.md, "Before the run", 4; the last two are what vars1.py runs from: its signatures and the lens's host
FROZEN = [*OWN, "experiments/theses/spore.py", "experiments/witness/histories.py", "vars1.py", "requirements.txt",
          "verify/minds_verify.py", "kernel/run.mjs"]


def git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True, text=True).stdout.strip()


def find_freeze(root: Path) -> str:
    """The freeze's full commit id, or SystemExit naming why this checkout may not run."""
    refs = git(root, "for-each-ref", "--format=%(refname)", "refs/remotes/origin/main", "refs/heads/main").split()
    main = next((r for r in ("refs/remotes/origin/main", "refs/heads/main") if r in refs), None)
    if main is None:
        raise SystemExit("no main here: fetch it")
    freeze = git(root, "log", "-1", "--first-parent", "--format=%H", main, "--", *OWN)
    if not freeze or len(git(root, "rev-list", "--parents", "-n", "1", freeze).split()) != 3:
        raise SystemExit(f"the last change of {HOME} on main is not a merge: {freeze or 'none'}")
    if not git(root, "ls-tree", freeze, f"{HOME}/spore_run.py"):
        raise SystemExit(f"no freeze yet: {freeze} is before the harness")
    changed = differing(root, freeze)
    if changed:
        raise SystemExit(f"this checkout differs from the freeze {freeze}: {', '.join(changed)}")
    return freeze


def differing(root: Path, freeze: str) -> List[str]:
    """Frozen paths whose bytes here are not the freeze's, and files the freeze does not have."""
    new = git(root, "ls-files", "--others", "--", *OWN).splitlines()
    return git(root, "diff", "--name-only", freeze, "--", *FROZEN).splitlines() + [p for p in new if "__pycache__" not in p]


def machine() -> dict:
    cpu = Path("/proc/cpuinfo")
    names = [x.split(":", 1)[1].strip() for x in cpu.read_text().splitlines() if x.startswith("model name")] if cpu.exists() else []
    if sys.platform == "darwin":
        names = [subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()]
    return {"platform": platform.platform(), "cpu": names[0] if names else platform.processor(), "cpus": os.cpu_count(),
            "python": sys.version, "load": os.getloadavg()}


def main(argv: List[str]) -> None:
    freeze = find_freeze(ROOT)
    print(f"freeze {freeze}")
    if argv == ["--check"]:
        return
    if argv:
        raise SystemExit(__doc__)
    run = ROOT / HOME / "run"
    if (run / "result.json").exists():
        raise SystemExit("the run was made: one run counts")
    run.mkdir(exist_ok=True)
    now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")  # noqa: E731
    with open(run / "started.jsonl", "a") as f:
        f.write(json.dumps({"at": now(), "freeze": freeze, "machine": machine()}) + "\n")
    # The histories' commits, and so the tasks' subjects, are the same whoever runs this and whenever
    os.environ.update(GIT_AUTHOR_DATE="2026-12-24T00:00:00Z", GIT_COMMITTER_DATE="2026-12-24T00:00:00Z")
    sys.path.insert(0, str(ROOT / HOME))
    import spore_harness as H
    out = H.experiment(freeze, H.HISTORIES, timed=True, say=lambda s: print(f"{now()} {s}", flush=True))
    starts = (run / "started.jsonl").read_text().splitlines()
    out["run"] = {"starts": [json.loads(x) for x in starts], "ended": now(), "load": os.getloadavg()}
    part = run / "result.json.part"
    part.write_text(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    part.rename(run / "result.json")
    print(out["outcome"])
    if len(starts) > 1:
        print(f"This is start {len(starts)}: the report must say that the run was interrupted.")


if __name__ == "__main__":
    main(sys.argv[1:])
