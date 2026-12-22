"""The live chain through three verifiers: vars1.py, verify/minds_verify.py, verify/minds_verify.mjs (README.md here).

    .venv/bin/python experiments/live-chain-readers/run.py [EVERY]     # every nth release and projection; read only"""
import collections
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tools")]
import minds_chain as M  # noqa: E402
import vars1 as V  # noqa: E402

READERS = ([sys.executable, "vars1.py"], [sys.executable, "-I", "verify/minds_verify.py"], ["node", "verify/minds_verify.mjs"])


def ask(reader, *args):
    p = subprocess.run([*reader, *map(str, args)], capture_output=True, text=True, cwd=ROOT)
    return p.returncode, p.stdout


def tally(title, answers):
    """Exit codes of each reader, and how often the two offline files gave other bytes."""
    print(title, dict(collections.Counter(tuple(a[0] for a in row) for row in answers)),
          "| offline files differ:", sum(row[-1] != row[-2] for row in answers))


def main(every):
    repo = V.GitVarsRepo(ROOT)
    chain = repo.commit_chain(repo.ref_commit(M.SCOPE))
    atoms, cells, _ = repo.read_cas_tree(chain[-1])
    at = {c: i for i, c in enumerate(chain)}
    releases = sorted(i for i, c in cells.items() if c.h_schema == V.H_SCHEMA["decision"]
                      and V.parse_utf8(atoms[c.h_payload]).startswith("minds release "))
    projections = sorted((at[t], i) for i, c in cells.items() if c.h_schema == V.H_SCHEMA["projection"]
                         and (t := V.parse_utf8(atoms[c.slots[0]])) in at)
    print(f"chain {len(chain)} commits, {len(releases)} releases, {len(projections)} projections; every {every}")
    keys = [k.hex() for k in M.roster(repo)]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(5) as pool:
        def put(name, bundle):
            (Path(d) / name).write_text(json.dumps(bundle))
            return Path(d) / name
        rel = [put(f"r{n}", V.export_attestation(repo, M.SCOPE, i, M.covering_projection(repo, i)))
               for n, i in enumerate(releases[::every])]
        pro = [put(f"p{n}", V.export_projection(repo, M.SCOPE, i)) for n, (_, i) in enumerate(projections[::every])]
        for k in keys:
            tally(f"releases, {k[:8]} pinned:",
                  list(pool.map(lambda f, k=k: [ask(r, "verify-attestation", f, "--require", k) for r in READERS], rel)))
        pairs = list(zip(pro, pro[1:]))
        for title, turn in (("a later projection extends:", 1), ("an earlier one does not:", -1)):
            tally(title, list(pool.map(lambda p, t=turn: [ask(r, "verify-extends", *p[::t]) for r in READERS[1:]], pairs)))


if __name__ == "__main__":
    main(max(1, int(sys.argv[1])) if len(sys.argv) > 1 else 1)
