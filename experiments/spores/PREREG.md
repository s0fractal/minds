# Agent spores, the first experiment: pre-registration

Written 2026-12-24, before any harness exists and before any run. It registers the experiment that
[AGENT-SPORE-DIRECTION.md](../theses/AGENT-SPORE-DIRECTION.md) describes under "The first end-to-end experiment", on
the prototype [spore.py](../theses/spore.py). **[A1]** to **[A12]** mark the writer's own assumptions: choices that neither the
direction nor the owner made. They are listed again at the end.

**Two steps.** This file fixes the question, the arms, the measures and the thresholds when it merges into `main`. The
harness comes in a later pull request; the merge that brings it is the **freeze**, and its full commit id is the seed of
the data. No threshold moves after this file merges. Before the freeze anything else may change only by a dated
amendment here that says what had been seen when it was written.

## The question

Agent A hands over a task. Agent B, on a smaller budget, stops part way and signs a checkpoint. Agent C goes on from it.
Later a ground of the task fails and C revisits its conclusion.

**Goal:** learn whether, on tasks of the size minds has, going on from another agent's checkpoint costs C less than
starting over, with no bound of trust lost on the way. The answer says whether the spore is worth developing past a study.

**Hypothesis (H1).** On tasks that ask whether one decision is in force, C spends at most 0.80 of the CPU time that
starting over takes, when B did half of the work.

## Known when writing

Read from the code, or run on toy terms of `test_spore.py`'s kind. The registered tasks were not built or timed.

- **The metered work is no hypothesis.** `sigma_resume` is deterministic, so B's steps and C's add up to a run from the
  start (`test_11`). A C that replays B's part before trusting it (`sigma_resume.verify`) pays for all of it again. So
  whatever a checkpoint saves C in ATP is the price of B's word, never a gain that needs no trust.
- **What is open is the overhead.** C checks two signatures, reads the state and signs; for a small task that may cost
  more than the steps it saves. No timing was taken.
- **K1. A dependency C already holds is not recorded.** `execute` puts only what it *fetched* into `deps_used`. On
  `I(I(I K))` a C with an empty store answers `REASSESS_REQUIRED` when the inner atom fails; a C that holds the atoms
  answers `UNAFFECTED`. `test_11` passes because it hands `revise_on_counterexample` a dependency graph written by hand.
- **K2. Leftover credit is counted twice.** A paused checkpoint keeps the credit B could not spend, and B's
  `remaining_budget` keeps it too. When `total` is the task's cost from the start and B was granted `b`, a C granted
  `total - b` is refused with `INTERNAL_METER_OVERFLOW` whenever B stopped with credit left (6 of 11 splits of that term).
- **K3. The prototype fetches all that is reachable, not what is demanded.** On `K K x` with `x` missing it answers
  `MISSING_DEPENDENCY`; `sigma_resume` alone reaches the normal form.
- **K4. `history_link` says `VERIFIED_HERE` where no history was looked at,** unless the caller names its inputs in
  `witnessed_deps`.
- **K5. A checkpoint and a result have no reader from bytes,** and a checkpoint does not name its trust context.

K1 and K2 are defects, and testing for a known defect is no experiment. **They are repaired in `spore.py`, each with a
test, before the freeze** (done on 2026-12-24, in the commit after this file's first: tests 13 and 14 of
`test_spore.py`; the two paragraphs above describe the prototype before it). K3 is left as it is and measured (H2). K4 is met by the harness, which names
every leaf in `witnessed_deps`. The missing reader (K5) is a part of the harness. **[A1]**

## Tasks

**Histories.** 32 histories, `experiments/witness/histories.py` unchanged: `seeds(<freeze>, 32)`, sizes S (12 decisions)
and L (30) in turn, each admitted as a real VARS-1 chain. All decisions are in force; then one ground fails. **[A2]**

**The term.** "Is decision D in force?" becomes one Book I term. This compiler is a new part. **[A3]**
- True is `K`, false is `K I`. `and(a, b)` is `a b (K I)`.
- A ground is an atom of its own, `K v label`: `v` is its value and `label` a literal of its name, so two grounds that
  hold have different addresses.
- A check is the `and` of its grounds; an approval the `and` of the checks it relies on; D the `and` of its own checks and
  of "two approvals hold". For approvals a, b that is `and(a, b)`; for a, b, c it is `a (b K c) (and(b, c))`.
- Operands go in the order of their ids.

**Admission.** For every decision, before and after the failure, the term's normal form must agree with the lens on the
chain and with `closure_truth`, which shares no code with it. The harness refuses a history on which they differ.

**Subject.** The scope, the chain commit read and the decision's cell id. That the leaves are what that commit says is
the package's word: the leaves are `taken_on_witness` in every arm.

Besides one task per decision there is one **wide** task per history, the `and` of all its decisions.

## Arms

B is given `floor(total / 2)` ATP, where `total` is the task's cost from the start, and stops with `ATP_EXHAUSTED`. **[A4]**
C is given `total`. C starts with an empty store, and fetches by hash from a store that answers nothing else.

| arm | C receives | C does |
|---|---|---|
| **R**, the baseline: start over | the task | runs it from the start |
| **S**, the spore | the task, B's signed result and checkpoint | `receive_result`, then goes on from the checkpoint, trusting B's key |
| **V**, the spore, checked | the same | replays the checkpoint with `sigma_resume.verify`, then goes on |

R is the baseline because it is what C can do today with no spore at all. **[A5]** V shows what is left of the saving when
B is not trusted.

Each arm of C runs in a process of its own, with nothing of B's but the package's bytes. The clock is `time.process_time`,
from the package's bytes in hand to C's signed result, imports left out. Each (history, arm) runs five times, in an order
shuffled by the seed, on one machine with nothing else running; the report names it. A task's time is the median of the five.

## Primary measure and rule

For each history, `q` is C's time in S summed over its decision tasks, divided by the same sum in R. The estimate is the
geometric mean of the 32 `q`; its 95 % interval resamples histories 10000 times, seeded by the freeze.

| verdict | when |
|---|---|
| **the handover pays** | the interval's upper end is at most 0.80 |
| **the handover costs** | the interval's lower end is at least 1.00 |
| **no worthwhile saving shown** (the null result) | anything else |

0.80 is an assumption about what is worth a new layer. **[A6]** It can be met and can be missed: C still has half of the
ATP to spend, so `q` can come near 0.5, and nothing holds it below 1.

## Gates

Each must hold in every case. **One failure makes the experiment a failure, named by its gate, whatever the primary says.**

- **G1, the answer.** R, S and V reach the same normal form, and it is the lens's answer.
- **G2, the account.** B's ATP and C's in S add up to `total`, for every task.
- **G3, the bounds of trust.** Every row below, on the first decision of every history. Where a signed field changes, B's
  own key signs it again, so the signature is not what catches it. The code must name what was changed; that is the
  direction's "locate the cause of a disagreement". **[A7]**

| what is changed | C must answer |
|---|---|
| a byte of the result's or the checkpoint's signature | `BAD_SIGNATURE`; `CHECKPOINT_BAD_SIGNATURE` |
| the result's task, subject, rules or trust context | `TASK_`, `SUBJECT_`, `RULES_` or `TRUST_CONTEXT_MISMATCH` |
| the signer, to a key C does not trust | `UNTRUSTED_EXECUTOR`; `CHECKPOINT_UNTRUSTED_EXECUTOR` |
| the checkpoint, to one of another task | `CHECKPOINT_CONTEXT_MISMATCH` |
| a fetched atom's bytes | `INTEGRITY_FAILED` |
| a leaf's atom, to none | `MISSING_DEPENDENCY` with its hash, and no verdict |
| the checkpoint's state, to one B never reached | in V: `UNVERIFIED`, and C does not go on. In S nothing catches it: C's result must say `WITNESSED` and `CONDITIONAL` and name the checkpoint in `taken_on_witness` |
| a leaf's value, against the chain | not caught in any arm: the leaf must be in `taken_on_witness`, and no result may say `VERIFIED_HERE` or `RELIABLE` |

- **G4, the revision.** When the ground fails, no decision that `what_if` lists as lost may be `UNAFFECTED`, for a C that
  began with an empty store and for one that held every atom. C is given no dependency graph.
- **G5, the portability.** C's process reads the package and the by-hash store, no other file, directory or catalogue.

## Secondary measures

Reported with their thresholds; none changes the verdict, and no correction is made for their number. Intervals as above.

| measure | threshold | what is known |
|---|---|---|
| **H2, unfolding on demand:** of the bytes B fetches for a decision task, the share the whole evaluation demands (a store that records what `sigma_resume` asks for). Labels are left out of both: the encoding, not the task, makes them undemanded | on demand if the lower end is at least 0.90; not, if the upper end is below it; else open | the prototype fetches the closure (K3); how much of it is idle is open |
| **H3, the package:** its bytes over the bytes of atoms C fetches | light if the upper end is at most 1.00 | S always costs C more bytes than R, by the package: C fetches the same atoms again |
| **H4, size:** `q` on the wide task minus `q` on the decision tasks | the saving grows with size if the upper end is below 0 | none |
| **the price of checking:** C's time in V over R | none; reported | its ATP is R's by construction |
| **false alarms:** of the decisions marked `REASSESS_REQUIRED`, the share `what_if` keeps in force | none; reported beside re-checking every decision | near a quarter, if the histories are like G6's (123 lost, 39 on a margin) |

Also reported: all of it for S and L apart; the bytes fetched against those of the whole store; `q` when B is given a quarter
or three quarters of `total`.

## Outcomes

- **Success:** every gate holds and the handover pays. It says that a handover is worth its overhead for a C that trusts B's
  key. It wires nothing into the core: that needs a consumer and its own review (`AGENTS.md`, rule 5).
- **Null:** every gate holds and no worthwhile saving is shown. It is reported as a null result, in the first line of the
  report. The prototype stays a study. There is no second run on other seeds, sizes or splits to look for a saving; H4
  may be a reason for a new registration, never for another reading of this one. **[A8]**
- **The handover costs:** every gate holds and starting over is at least as cheap. Reported so; same consequence as the null.
- **Failure:** a gate does not hold. The primary is still reported, as a number that decides nothing.
- **Void:** the harness was wrong. Every number of the run is still reported, and the protocol repeats from a new freeze.

One run counts. An interrupted run starts again from its beginning, and the report says so.

## Before the run

1. The duty is a roadmap record, as the direction asks: a goal and an obligation, signed by the actor who takes it.
2. K1 and K2 are repaired.
3. The harness merges, with a control for each gate that makes the gate fail, and mutants. Its controls use seeds that
   begin with `control-`, and may check that `q` is computed from given times; they do not time the arms. **[A9]**
4. The runner finds the freeze itself, and refuses to run when `experiments/spores/`, `spore.py`, `histories.py`, `vars1.py` or
   `requirements.txt` differ from it.

The run needs no model, no network and no money.

## Predictions

Written by the author of this file, with nothing timed.

1. H1: no worthwhile saving shown. A decision's term is small, and Ed25519 in pure Python is slow.
2. H2: not on demand. The third approval is often idle.
3. H3: light. H4: the saving grows with size.
4. Every gate holds, once K1 and K2 are repaired.

## What it cannot say

- **B and C are executors, not minds.** No model reads anything. Whether an agent understands a package without its
  author's explanation, which the direction asks too, is not tested. **[A10]**
- **It does not close the direction's experiment.** The direction asks for Warrant 3 records as the signed results; the prototype
  signs in a form of its own, and no schema for a spore is adopted. The payload is a term made from a chain, not a minds
  bundle. Child spores are not used. **[A11]**
- **The histories are synthetic,** and made by the generator of the G6 pilot.
- **Time is this implementation's:** pure Python, one machine. A compiled signature or evaluator moves `q` either way. **[A12]**
- **The clock leaves out the network.** Bytes are reported by themselves, not turned into time.

## The assumptions

| | assumed | instead of |
|---|---|---|
| A1 | known defects are repaired first, K3 is measured | testing the prototype exactly as it stands, which G4 would fail for certain |
| A2 | 32 histories of the G6 generator | the live chain, which has no failed ground to revisit |
| A3 | the question is compiled to Book I, in this encoding | the lens itself: it is wasm, and `sigma_resume` does not run it |
| A4 | B does half | a budget B chooses |
| A5 | the baseline is starting over | trusting B's final answer, which needs no spore and leaves C nothing to continue |
| A6 | a fifth saved is worth a layer; below that is null | any saving above zero |
| A7 | naming the changed field is locating the cause | finding the first step at which two runs part |
| A8 | no search for a saving after a null | trying larger tasks until one pays |
| A9 | the harness's controls time nothing | calibrating the interval first, which would show the answer |
| A10 | executors stand in for agents | readers that are models, as in G6 |
| A11 | the prototype's own signatures are enough here | adopting a Warrant schema for this run |
| A12 | CPU time on one machine is the cost that decides | ATP, whose saving is known, or bytes, whose sign is known |

## Amendments

**2026-12-24, before the freeze, with the harness.** Seen when this was written: the gates and the controls on histories
whose seeds begin with `control-`. Nothing was timed, and no measure of those histories was read. No threshold, arm, gate
or measure changes.

- **K6, repaired like K1 and K2. The prototype could not reach a false conclusion.** It left `K I` out as an atom known
  everywhere, but Book I knows only I, K and S, so `sigma_resume` stopped every false term with `BLOCKED_REFERENCE`. Every
  task of the arms is true, so only the row "a leaf's value, against the chain" of G3 meets it: C refused by accident, where
  the row says that nothing catches the lie. `spore.py` now fetches `K I` like any other atom (test 15 of `test_spore.py`). This adds
  one 66-byte atom to what every agent fetches; a true task never demands it, so it lowers H2's share a little.
- **How the text is read where it leaves a choice:**
  - *Tasks.* An `and` of more than two folds from the right. "The order of their ids" is that of the names on the chain,
    numbers as numbers (K2 before K10). The wide task's subject has `*` in place of a cell id.
  - *Clock.* C's executor, with its own key and the store in memory, is made before the clock starts, in every arm. One process
    runs one (history, arm) over all its tasks, each with an empty store. The splits at a quarter and three quarters are
    two more arms of the same shuffle.
  - *G3.* What changes the package is tried in S and V; what changes the store or a leaf, in R as well.
  - *Intervals.* Percentiles 2.5 and 97.5 of the resampled means; ratios have a geometric mean, H4's difference an arithmetic one. H2
    and H3 are ratios of sums over a history's decision tasks; H3 counts the whole package of S, the task included.
  - *Freeze.* The last merge into `main` that changed `experiments/spores/` outside `run/` and `REPORT.md`, so that a void run can
    repeat from a new one. The runner also compares `verify/minds_verify.py` (the signatures being timed) and
    `kernel/run.mjs`.

## Deviations

Any departure from this file is reported in `REPORT.md` beside it as a deviation, with its reason.
