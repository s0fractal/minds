# Thesis studies (`experiments/theses/`)

Executable Python studies and mutation harnesses paired with the Lean 4 developments under `proofs/Vars1/`. Per
`AGENTS.md` Rule #5, a thesis study lives here until a consumer wires it through `vars1.py` or `tools/minds_chain.py`
against an open obligation.

| Study | Module & tests | Lean counterpart | Document |
|---|---|---|---|
| Metered portable agent spores (`AS-1..AS-8`) | `spore.py`, `test_spore.py` (`--mutants`) | `proofs/Vars1/Spore.lean` | `SPORE.md`, `AGENT-SPORE-DIRECTION.md` |
| Strategic coalitional viability & blocking power | `coalition.py`, `test_coalition.py` | `proofs/Vars1/Coalition.lean` | `COALITION.md` |
| Relational identity vs. fork continuity (`D21`) | `identity.py`, `test_identity.py` | `proofs/Vars1/Identity.lean` | `IDENTITY.md` |
| Safe trajectories & monotone semantic mass (`D22`, `D26`) | `trajectory.py`, `test_trajectory.py` | `proofs/Vars1/Trajectory.lean` | `TRAJECTORY.md` |
| Non-manipulative compatibility (`D23..D25`) | `compatibility.py`, `test_compatibility.py` | `proofs/Vars1/Compatibility.lean` | `COMPATIBILITY.md` |

The first experiment on spores is pre-registered in [../spores/PREREG.md](../spores/PREREG.md); its harness and one runner are
beside it (`spore_run.py`), and the controls are in `test_spore_harness.py`. It was run once, on 2026-12-24:
every gate held, and going on from another agent's checkpoint cost twice the time of starting over
([../spores/REPORT.md](../spores/REPORT.md)).

All five `Test*` suites remain imported by `test_vars1.py`, so `python3 -m unittest test_vars1` runs them on every check:

```sh
for t in spore coalition identity trajectory compatibility; do
  .venv/bin/python "experiments/theses/test_${t}.py"
done
.venv/bin/python experiments/theses/test_spore.py --mutants
```
