#!/usr/bin/env python3
"""Which claims (claims.json) the commits between two commits touched: what the release page says main changed since
the release it shows (tools/publish_site.py), and a command.

    python3 tools/claims_touched.py BASE [HEAD]      # HEAD: this checkout's by default

A commit touches a claim when it changes the claim's own entry, or a file the claim rests on: the document that carries
its text with the data it is rendered from, the file each named witness is in (`check_claims.witness_files`), and the file
each of its mutants changes. Every commit of BASE..HEAD is read, not the difference of the two trees, so a change that a
later commit took back is still a touch; a merge counts for what differs from each of its parents. The grain is the
file: one edit of test_vars1.py touches every claim with a witness there. What those files import is not followed.

No answer, never an empty one, where it cannot be known: BASE is not an ancestor of HEAD, or this clone is shallow."""
from __future__ import annotations

import fnmatch
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import check_claims as CC  # noqa: E402

CLAIMS, SPIKE_MUTANTS = "claims.json", f"{CC.WITNESS}/mutants.json"
TEXT = {None: ("VARS-1-SPEC.md", "spec.json"), "ASSURANCE.md": ("ASSURANCE.md", "assurance.json")}


class Tree:
    """The files of one commit, read from Git once each."""

    def __init__(self, root: Path, commit: str) -> None:
        self.root, self.commit = root, commit
        self.names = _git(root, "ls-tree", "-r", "-z", "--name-only", commit).split("\0")
        self._text: dict[str, str] = {}

    def text(self, path: str) -> str:
        if path not in self._text:
            self._text[path] = _git(self.root, "show", f"{self.commit}:{path}") if path in self.names else ""
        return self._text[path]

    def files(self, pattern: str):
        flat = pattern.replace("/**/", "/")              # fnmatch's * crosses a slash, so this is every depth
        return [(p, self.text(p)) for p in self.names if fnmatch.fnmatchcase(p, flat)]

    def json(self, path: str, empty):
        return json.loads(self.text(path) or empty)

    def claims(self) -> dict[str, dict]:
        return {c["id"]: c for c in self.json(CLAIMS, '{"claims": []}')["claims"]}


def _git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, check=True).stdout.decode()


def rests_on(claim: dict, tree: Tree) -> set[str]:
    """The files `claim` rests on, as `tree` holds them."""
    spike = {m: {**mu, "file": f"{CC.WITNESS}/{mu.get('file', 'check.py')}"} for m, mu in tree.json(SPIKE_MUTANTS, "{}").items()}
    mutants = {**tree.json("mutants.json", "{}"), **spike}
    out = set(TEXT.get(claim.get("source"), (claim.get("source"),)))
    for w in claim.get("witnesses", []):
        out.update(CC.witness_files(w, tree.files))
    out.update(mutants[m]["file"] for m in claim.get("mutants", []) if m in mutants)
    return out


def touched(root: Path, base: str, head: str = "HEAD") -> dict | None:
    """{claims: {id: [what touched it]}, of: how many claims HEAD has} for the commits of base..head; None: not known."""
    try:
        if _git(root, "rev-parse", "--is-shallow-repository").strip() != "false":
            return None
        base, head = (_git(root, "rev-parse", "--verify", f"{x}^{{commit}}").strip() for x in (base, head))
        _git(root, "merge-base", "--is-ancestor", base, head)
    except subprocess.CalledProcessError:
        return None
    changed = set(_git(root, "log", "-z", "--format=", "--name-only", "--no-renames", "-c", f"{base}..{head}").split("\0"))
    changed = {p.strip("\n") for p in changed} - {""}
    trees = Tree(root, base), Tree(root, head)
    entries: dict[str, list[dict]] = {}                  # each version of a claim the history in between held
    for t in trees:
        for cid, c in t.claims().items():
            entries.setdefault(cid, []).append(c)
    own = set()
    if CLAIMS in changed:
        for line in _git(root, "log", "--format=%H %P", f"{base}..{head}", "--full-history", "--", CLAIMS).splitlines():
            commit, *parents = line.split()
            now, before = Tree(root, commit).claims(), [Tree(root, p).claims() for p in parents]
            for cid in set(now).union(*before):
                if all(now.get(cid) != b.get(cid) for b in before):
                    own.add(cid)
                    entries.setdefault(cid, []).extend(x for x in [now.get(cid), *(b.get(cid) for b in before)] if x)
    out = {}
    for cid, versions in entries.items():
        why = {f for c in versions for t in trees for f in rests_on(c, t)} & changed
        if why or cid in own:
            out[cid] = sorted(why) + ([f"its entry in {CLAIMS}"] if cid in own else [])
    return {"claims": dict(sorted(out.items())), "of": len(trees[1].claims())}


def by_what(claims: dict[str, list[str]]) -> dict[str, int]:
    """How many claims each changed file touched, most first."""
    n: dict[str, int] = {}
    for why in claims.values():
        for w in why:
            n[w] = n.get(w, 0) + 1
    return dict(sorted(n.items(), key=lambda x: (-x[1], x[0])))


def main(argv: list[str]) -> int:
    if not 1 <= len(argv) <= 2 or argv[0].startswith("-"):
        print(__doc__)
        return 2
    got = touched(ROOT, *argv)
    if got is None:
        print("not known: the base is not an ancestor of the head, or this clone is shallow")
        return 2
    print(f"{len(got['claims'])} claims touched; {got['of']} at the head")
    for w, n in by_what(got["claims"]).items():
        print(f"  {n:4} {w}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
