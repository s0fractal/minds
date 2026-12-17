#!/usr/bin/env python3
"""Which claims (claims.json) the commits between two commits touched: what the release page says main changed since
the release it shows (tools/publish_site.py), and a command.

    python3 tools/claims_touched.py BASE [HEAD]      # HEAD: this checkout's by default

A commit touches a claim when it changes the claim's own entry, or a file the claim rests on: the document that carries
its text with the data it is rendered from, the file each named witness is in (`check_claims.witness_place`), and the file
each of its mutants changes, as any commit since BASE had them. Every commit of BASE..HEAD is read, not the difference of the two trees, so a change that a
later commit took back is still a touch. A merge counts for what differs from any parent that holds BASE: taking the older
side of a file changes it since BASE, though no commit in between did. The grain is the file: one edit of test_vars1.py touches every claim with a witness there. What those files import is not
followed, and a mutant's own definition is not counted.

No answer, never an empty one, where it cannot be known: BASE is not an ancestor of HEAD, or this clone is shallow."""
from __future__ import annotations

import fnmatch
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import check_claims as CC  # noqa: E402

CLAIMS, SPIKE_MUTANTS = "claims.json", f"{CC.WITNESS}/mutants.json"
TEXT = {None: ("VARS-1-SPEC.md", "spec.json"), "ASSURANCE.md": ("ASSURANCE.md", "assurance.json")}


class Tree:
    """The files of one commit, by the ids Git gives their bytes: `read` keeps each text, `held` each witness found or not
    in one, so a history is read once for each version of a file, not once for each commit."""

    def __init__(self, root: Path, commit: str, read: dict, held: dict) -> None:
        self.root, self.read, self.held = root, read, held
        rows = [r.split("\t", 1) for r in _git(root, "ls-tree", "-r", "-z", commit).split("\0") if r]
        self.ids = {path: meta.split()[2] for meta, path in rows}

    def text(self, path: str) -> str:
        oid = self.ids.get(path)
        if oid not in self.read:
            self.read[oid] = _git(self.root, "cat-file", "blob", oid) if oid else ""
        return self.read[oid]

    def json(self, path: str, empty):
        return json.loads(self.text(path) or empty)

    def claims(self) -> dict[str, dict]:
        return {c["id"]: c for c in self.json(CLAIMS, '{"claims": []}')["claims"]}

    def mutated(self) -> dict[str, str]:
        """{mutant id: the file it changes}."""
        spike = {m: f"{CC.WITNESS}/{mu.get('file', 'check.py')}" for m, mu in self.json(SPIKE_MUTANTS, "{}").items()}
        return {**{m: mu["file"] for m, mu in self.json("mutants.json", "{}").items()}, **spike}

    def holds(self, w: str) -> set[str]:
        """The files that hold witness `w` (check_claims.witness_place)."""
        files, line = CC.witness_place(w)
        flat, out = files.replace("/**/", "/"), set()    # fnmatch's * crosses a slash, so this is every depth
        for path in fnmatch.filter(self.ids, flat) if files else ():
            key = line, self.ids[path]
            if key not in self.held:
                self.held[key] = re.search(line, self.text(path), re.M) is not None
            if self.held[key]:
                out.add(path)
        return out

    def rests(self) -> dict[str, set[str]]:
        """{claim id: the files it rests on}."""
        mutated = self.mutated()
        return {cid: {*TEXT.get(c.get("source"), (c.get("source"),)), *(f for w in c.get("witnesses", []) for f in self.holds(w)),
                      *(mutated[m] for m in c.get("mutants", []) if m in mutated)} for cid, c in self.claims().items()}


def _git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, check=True).stdout.decode()


def _steps(root: Path, base: str, head: str) -> list[tuple[str, list[str], bool, set[str]]]:
    """(commit, the parents it is compared with, whether any of them is enough, the paths it changed), base..head. A commit
    is compared with its parents that descend from `base`, and what differs from any of them is a change; a parent that does
    not lacks what `base` had already, and the difference from it is no change since. A commit with no such parent (of a
    branch that began before `base`) changed what differs from all of its parents."""
    rows = [x.split() for x in _git(root, "rev-list", "--parents", f"{base}..{head}").splitlines()]
    since = {base, *_git(root, "rev-list", "--ancestry-path", f"{base}..{head}").split()}
    against = [(c, [p for p in parents if p in since] or parents, bool(since & {*parents})) for c, *parents in rows]
    told = subprocess.run(["git", "-C", str(root), "diff-tree", "--stdin", "--always", "-r", "-z", "--name-only", "--format=%x01"],
                          input="".join(f"{c} {p}\n" for c, ps, _ in against for p in ps).encode(), capture_output=True, check=True)
    edges = iter([{n.strip("\n") for n in part.split("\0")} - {""} for part in told.stdout.decode().split("\x01")[1:]])
    return [(c, ps, some, _differs([next(edges) for _ in ps], some)) for c, ps, some in against]


def _differs(sides: list[set], some: bool) -> set:
    return (set.union if some else set.intersection)(*sides) if sides else set()


def touched(root: Path, base: str, head: str = "HEAD") -> dict | None:
    """{claims: {id: [what touched it]}, of: how many claims HEAD has} for the commits of base..head; None: not known."""
    try:
        if _git(root, "rev-parse", "--is-shallow-repository").strip() != "false":
            return None
        base, head = (_git(root, "rev-parse", "--verify", f"{x}^{{commit}}").strip() for x in (base, head))
        _git(root, "merge-base", "--is-ancestor", base, head)
    except subprocess.CalledProcessError:
        return None
    steps, read, held = _steps(root, base, head), {}, {}
    changed = set().union(*(paths for *_, paths in steps))
    tree = lambda commit: Tree(root, commit, read, held)  # noqa: E731
    rests: dict[str, set[str]] = {}                      # on what each claim rested in any commit since
    for commit in (base, *(c for c, *_ in steps)):
        for cid, files in tree(commit).rests().items():
            rests.setdefault(cid, set()).update(files)
    own = set()
    for commit, parents, some, paths in steps:
        if CLAIMS not in paths:
            continue
        now, before = tree(commit).claims(), [tree(p).claims() for p in parents]
        own |= _differs([{c for c in {*now, *b} if now.get(c) != b.get(c)} for b in before], some)
    why = {cid: sorted(rests.get(cid, set()) & changed) + ([f"its entry in {CLAIMS}"] if cid in own else [])
           for cid in sorted({*rests, *own})}
    return {"claims": {cid: w for cid, w in why.items() if w}, "of": len(tree(head).claims())}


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
