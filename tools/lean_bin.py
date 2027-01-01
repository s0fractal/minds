"""A Lean program the tests ask, and only one built from the sources beside it: one built earlier answers by the model as
it was then, and a test that asks it agrees or disagrees with a model nobody reads any more."""
import fcntl
import functools
import json
import shutil
import subprocess
from pathlib import Path


@functools.lru_cache(maxsize=None)
def current(binary: Path) -> Path:
    """`binary` (PROOFS/.lake/build/bin/NAME), or RuntimeError: it is not built, `lake` says its sources changed since, or the
    file is not the one that build made. `lake` compares the sources with the trace beside the program and never the program
    itself: an older one put back beside a newer trace passes as current (Codex on #230). `--rehash` has it write NAME.hash of
    the file as it is, and the trace holds the hash of what was built. Without `lake` nothing here can tell, and the file is
    taken as it is."""
    proofs, name = binary.parents[3], binary.name
    if not binary.exists():
        raise RuntimeError(f"{name} is not built: cd proofs && lake build {name}")
    if shutil.which("lake") is None:
        return binary
    trace, is_now = (binary.with_name(f"{name}.{x}") for x in ("trace", "hash"))
    with (proofs / ".lake" / "asked.lock").open("w") as lock:       # NAME.hash is written anew by each that asks
        fcntl.flock(lock, fcntl.LOCK_EX)
        if subprocess.run(["lake", "build", "--no-build", "--rehash", name], cwd=proofs, capture_output=True).returncode:
            raise RuntimeError(f"{name} was built from other sources: cd proofs && lake build {name}")
        if json.loads(trace.read_text())["outputs"] != is_now.read_text().strip():
            raise RuntimeError(f"{name} is not the program its build made: rm {binary} && cd proofs && lake build {name}")
    return binary
