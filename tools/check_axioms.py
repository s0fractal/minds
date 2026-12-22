#!/usr/bin/env python3
"""What the theorems our claims name rest on, asked of Lean itself (proofs/README.md: no `sorry`, no axiom of our own).

    python3 tools/check_axioms.py        # after `lake build && lake build Vars1Sigma` in proofs/

tools/check_claims.py finds a theorem by its name in the text of a file. That does not say that the file is imported, that
the lines are no comment, or that the proof is one: `lake build` only warns of a `sorry`. Here Lean loads the built
modules and names, for every theorem in them, the axioms its proof reaches (`collectAxioms`, what `#print axioms` prints).
Each theorem a claim names must be there, once, and reach nothing but Lean's own three."""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEANS_OWN = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ("Vars1", "Vars1Sigma")
ASK = "\n".join([*(f"import {m}" for m in MODULES), "import Lean.Util.CollectAxioms", "import Lean.Elab.Command", """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n, c) in env.constants.map₁.toList do
    if let .thmInfo _ := c then
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!
        if !n.isInternal && ![`Init, `Std, `Lean, `Lake].contains m.getRoot then
          let ax ← liftCoreM (collectAxioms n)
          IO.println s!"{n} {ax.toList}"
"""])


def ask(source: str = ASK) -> str:
    """What Lean prints for `source` with the built proofs on its path; RuntimeError when it refuses it."""
    out = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "proofs", input=source, capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError((out.stdout + out.stderr).strip()[:500])
    return out.stdout


def named(claims: dict) -> set:
    """The theorems the claims of claims.json name as witnesses."""
    return {w[len("lean:"):] for c in claims["claims"] for w in c.get("witnesses", []) if w.startswith("lean:")}


def problems(printed: str, names: set) -> list:
    """Why the theorems `names` are not each proved once from Lean's own axioms, by what Lean printed ("name [axioms]")."""
    found = [(m[1], {a.strip() for a in m[2].split(",") if a.strip()}) for m in re.finditer(r"^(\S+) \[(.*)\]$", printed, re.M)]
    out = []
    for name in sorted(names):
        hits = [(full, axioms) for full, axioms in found if full == name or full.endswith("." + name)]
        if len(hits) != 1:
            out.append(f"{name}: {len(hits)} theorems of this name in the built modules: {sorted(f for f, _ in hits)}")
        out += [f"{full}: rests on {', '.join(sorted(axioms - LEANS_OWN))}" for full, axioms in hits if axioms - LEANS_OWN]
    return out


def main() -> int:
    names = named(json.loads((ROOT / "claims.json").read_text()))
    bad = problems(ask(), names)
    print("\n".join(bad) or f"{len(names)} theorems named by claims: each is proved once, from {', '.join(sorted(LEANS_OWN))} at most")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
