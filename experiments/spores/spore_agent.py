"""Agent C of the spore experiment (PREREG.md), and the package it is handed.

The package is the reader from bytes that `spore.py` lacks (PREREG.md, K5): canonical JSON of the task, the leaves taken
on its author's word and, in the arms S and V, B's signed result and checkpoint. Anything but the exact form is refused.

Run as a program this is C's whole process: one job on stdin (C's key, whom it trusts, the by-hash store, the packages),
one answer on stdout. It imports nothing of the harness, and an audit hook reports whatever it opens, lists, starts or
connects to between its last import and its answer (gate G5).
"""
import dataclasses
import json
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "theses"))
import spore as SP  # noqa: E402

SR = SP.SR
PACKAGE_FORMAT = "minds.spore-package/1"
FETCHES = 1_000_000  # never the bound that stops an agent here: ATP is the budget the experiment splits
WATCHED = ("open", "import", "os.", "socket.", "subprocess.", "shutil.", "glob.", "ctypes.", "mmap.", "sqlite3.")


class PackageError(ValueError):
    """Bytes that are not a package in its one canonical form."""


# ---------------------------------------------------------------- the package

@dataclasses.dataclass
class Package:
    task: SP.TaskSpec
    leaves: Tuple[str, ...]
    result: Optional[SP.SporeResult] = None
    checkpoint: Optional[SP.SporeCheckpoint] = None

    def to_bytes(self) -> bytes:
        doc = {"format": PACKAGE_FORMAT, "task": self.task.to_dict(), "leaves": list(self.leaves)}
        if self.result is not None:
            doc["result"] = result_doc(self.result)
            doc["checkpoint"] = checkpoint_doc(self.checkpoint)
        return SP._canon(doc)


def result_doc(r: SP.SporeResult) -> dict:
    return {**r.body_dict(), "sig": r.sig}


def checkpoint_doc(c: SP.SporeCheckpoint) -> dict:
    """The signed body names the state by its hash; the state itself travels beside it, once."""
    return {**c.body_dict(), "state_bytes_hex": c.state_bytes_hex, "sig": c.sig}


def _build(cls, doc: dict, **typed):
    """`cls` from the fields of its document: lists back to tuples, the nested parts as given."""
    names = {f.name for f in dataclasses.fields(cls)}
    kept = {k: tuple(v) if isinstance(v, list) else v for k, v in doc.items() if k in names}
    return cls(**{**kept, **typed})


def read_result(doc: dict) -> SP.SporeResult:
    return _build(SP.SporeResult, doc, remaining_budget=SP.Budget.from_dict(doc["remaining_budget"]),
                  partiality=_build(SP.PartialityVector, doc["partiality"]))


def read_checkpoint(doc: dict) -> SP.SporeCheckpoint:
    return _build(SP.SporeCheckpoint, doc, remaining_budget=SP.Budget.from_dict(doc["remaining_budget"]))


def read_package(raw: bytes) -> Package:
    """The package of these bytes. It is written again and compared, so an unknown, missing or reordered field, or a
    state that is not the one the body names, is refused here and never dropped."""
    try:
        doc = json.loads(raw)
        task = _build(SP.TaskSpec, doc["task"])
        carried = "result" in doc or "checkpoint" in doc
        pkg = Package(task, tuple(doc["leaves"]), *((read_result(doc["result"]), read_checkpoint(doc["checkpoint"]))
                                                   if carried else ()))
        same = pkg.to_bytes() == raw
    except (ValueError, KeyError, TypeError, AttributeError, RecursionError) as e:
        raise PackageError(f"malformed: {type(e).__name__}: {e}") from None
    if not same:
        raise PackageError("not the canonical bytes of a package")
    return pkg


# ---------------------------------------------------------------- the store

class Store:
    """Answers one question: the bytes under this hash. It counts what it served."""

    def __init__(self, atoms: Dict[bytes, bytes]):
        self._atoms, self.bytes, self.fetches = atoms, 0, 0

    def get(self, h: bytes) -> Optional[bytes]:
        raw = self._atoms.get(h)
        if raw is not None:
            self.bytes, self.fetches = self.bytes + len(raw), self.fetches + 1
        return raw


# ---------------------------------------------------------------- what C does

def replayed(ex: SP.SporeExecutor, task: SP.TaskSpec, ckpt: SP.SporeCheckpoint) -> bool:
    """V's own step: is B's state the one this task reaches? False only when a replay says no. A checkpoint of another
    task, and an atom that is missing or corrupt, are left to `execute`, which names them before it uses the state."""
    if (ckpt.task_id, ckpt.rules_hash) != (task.task_id, task.rules_hash):
        return True
    root = bytes.fromhex(task.input_term_hash)
    *_, reached, missing, error = ex._fetch_needed([root], SP.Budget(0, FETCHES, 0, 0))
    if missing or error:
        return True
    env = SR.Environment([bytes.fromhex(h) for h in reached], ex.local_atoms)
    basis, _, _ = SR.verify(SR.root(root, env), env, SP._canon(ckpt.sr_checkpoint), bytes.fromhex(ckpt.state_bytes_hex))
    return basis == SR.REPLAYED


def go_on(arm: str, raw: bytes, ex: SP.SporeExecutor, atp: int) -> Tuple[str, Optional[SP.SporeResult]]:
    """C's work on one package, from its bytes to a signed result: `(answer, result)`. R starts over; S trusts B's key
    and goes on from the checkpoint; V replays the checkpoint first. With no result, the answer says why C stopped."""
    pkg = read_package(raw)
    ckpt = None
    if arm != "R":
        if pkg.result is None:
            return "NOTHING_TO_GO_ON_FROM", None
        ok, code, _ = SP.receive_result(pkg.result, expected_task=pkg.task, trusted_executors=ex.trusted_executors,
                                        expected_trust_context=ex.trust_context)
        if not ok:
            return code, None
        ckpt = pkg.checkpoint
        if arm == "V" and not replayed(ex, pkg.task, ckpt):
            return "UNVERIFIED", None
    res, _ = ex.execute(pkg.task, SP.Budget(atp=atp, fetches=FETCHES, spawns=0, depth=0), resume_from=ckpt,
                        witnessed_deps=pkg.leaves)
    return res.partiality.stop_reason or res.outcome, res


def one(job: dict, atoms: Dict[bytes, bytes], item: dict) -> dict:
    """One package of a job. The executor holds C's own key and settings; it is made before the clock starts, and it
    holds no atom unless the job says it held them all."""
    patch = {bytes.fromhex(h): v and bytes.fromhex(v) for h, v in item.get("store", {}).items()}
    store = Store({h: b for h, b in {**atoms, **patch}.items() if b is not None})
    ex = SP.SporeExecutor(bytes.fromhex(job["seed"]), local_atoms=atoms if job["held"] else {}, remote_fetch=store.get,
                          trust_context=job["trust_context"], trusted_executors=set(job["trusted"]))
    raw = item["package"].encode()
    clock = time.process_time if job["timed"] else lambda: 0
    begun = clock()
    try:
        answer, res = go_on(item["arm"], raw, ex, item["atp"])
    except Exception as e:  # an answer like any other: the gates read it, and no gate accepts it
        answer, res = f"CRASHED:{type(e).__name__}: {e}", None
    spent = clock() - begun
    return {"answer": answer, "result": res and result_doc(res), "bytes": store.bytes, "fetches": store.fetches,
            "cpu": spent if job["timed"] else None}


# ---------------------------------------------------------------- C's process

def watch(seen: List[str]) -> None:
    """Record every event by which this process could reach something other than its stdin."""
    def hook(event: str, args: tuple) -> None:
        if event.startswith(WATCHED):
            seen.append(f"{event} {args[0] if args else ''}"[:200])
    sys.addaudithook(hook)


def main() -> None:
    seen: List[str] = []
    watch(seen)
    job = json.loads(sys.stdin.buffer.read())
    atoms = {bytes.fromhex(h): bytes.fromhex(b) for h, b in job["store"].items()}
    rows = [one(job, atoms, item) for item in job["items"]]
    sys.stdout.buffer.write(json.dumps({"rows": rows, "touched": list(seen)}).encode())
    sys.stdout.buffer.flush()


if __name__ == "__main__":
    main()
