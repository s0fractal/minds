"""A Lean program the tests ask, and only one built from the sources beside it: one built earlier answers by the model as
it was then, and a test that asks it agrees or disagrees with a model nobody reads any more."""
import functools
import shutil
import subprocess
from pathlib import Path


@functools.lru_cache(maxsize=None)
def current(binary: Path) -> Path:
    """`binary` (PROOFS/.lake/build/bin/NAME), or RuntimeError: it is not built, or `lake` says its sources changed since.
    Without `lake` nothing here can tell, and it is taken as it is."""
    proofs, name = binary.parents[3], binary.name
    if not binary.exists():
        raise RuntimeError(f"{name} is not built: cd proofs && lake build {name}")
    if shutil.which("lake") and subprocess.run(["lake", "build", "--no-build", name], cwd=proofs, capture_output=True).returncode:
        raise RuntimeError(f"{name} was built from other sources: cd proofs && lake build {name}")
    return binary
