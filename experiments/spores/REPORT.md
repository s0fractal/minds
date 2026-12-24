# Agent spores, the first experiment: report

**THE HANDOVER COSTS: every gate holds and starting over is at least as cheap.** Going on from B's checkpoint took C
**2.05 times** the CPU time of starting over (95 % interval 2.048 to 2.056, 32 histories). The threshold for a saving was 0.80.

Registered in [PREREG.md](PREREG.md), run once on 2026-12-24, 12:31 to 12:39 UTC, at the freeze
`e29707c7e31d7af93609432d1b1d6d5ea29e5f53` (s0fractal/minds#208). One start, no interruption. All numbers are in
[run/result.json](run/result.json); [run/started.jsonl](run/started.jsonl) names the machine: Apple M4 Pro, macOS 27.3, Python 3.15.3.

By the registration, the consequence is that of a null result: the prototype stays a study, and there is no second run on
other seeds, sizes or splits to look for a saving.

## Gates

No case failed in any of the five: G1 the answer, G2 the account, G3 the bounds of trust, G4 the revision, G5 the portability.
So the handover is correct in all that was tried. It is not cheap.

## Measures

Ratios are geometric means over histories, with 95 % intervals.

| measure | value | verdict |
|---|---|---|
| **primary: `q`**, S over R, B did half | 2.052 (2.048 to 2.056) | **the handover costs** |
| `q`, B did a quarter / three quarters | 2.056 (2.053 to 2.058) / 2.048 (2.045 to 2.052) | none registered |
| H2, share of fetched bytes the evaluation demands | 0.841 (0.832 to 0.850) | not on demand |
| H3, the package's bytes over the bytes C fetches | 6.17 (6.08 to 6.27) | not light |
| H4, `q` on the wide task minus `q` on decisions | −0.36 (−0.40 to −0.32) | the saving grows with size |
| `q` on the wide task | 1.69 (1.65 to 1.73) | none registered |
| the price of checking, V over R | 2.069 (2.067 to 2.072) | none registered |
| false alarms: marked decisions that stay in force | 78 of 353 (22 %); re-checking all: 59 % | none registered |
| bytes fetched over all decision tasks, against the whole stores | 873 568 against 523 152 | none registered |

"The saving grows with size" is H4's registered name. There is no saving at either size: on the wide task the handover still costs, only less.

| size | `q` | `q`, wide | demanded | package | false alarms |
|---|---|---|---|---|---|
| S, 12 decisions | 2.052 | 1.80 | 0.844 | 6.21 | 28 of 123 |
| L, 30 decisions | 2.053 | 1.58 | 0.838 | 6.13 | 50 of 230 |

A separate computation of `q` and its interval from the raw times, with another bootstrap seed, gives the same estimate and the same interval to three decimals.

## Predictions

| | predicted | came out |
|---|---|---|
| 1 | no worthwhile saving shown | right that nothing is saved, wrong by a class: the handover costs twice as much |
| 2 | not on demand | right |
| 3 | the package is light | **wrong**: six times what C fetches |
| 4 | the saving grows with size; every gate holds | right |

## Why, looked at after the run

This section was not registered and decides nothing.

- **The time is signatures.** One signature in this pure Python takes about 2.6 ms and one check about 2.8 ms (200 of each, on
  the same machine). In every arm C signs twice; in S and V it also checks B's two signatures. That accounts for about
  5.2 of R's 5.5 ms on a decision task, and for 5.6 of the 5.8 ms that S adds.
- **What the checkpoint saves is almost nothing here.** V replays B's half and S does not, and V takes only 0.1 ms longer on a
  decision task and 1 ms longer on the wide one. That is why the share B did hardly moves `q`.
- **So `q` measured the price of two signature checks against an evaluation that costs next to nothing.** A handover between
  executors could pay where the work saved costs more than checking who did it: larger work, or faster signatures. Neither was tested.
  That is a hypothesis for a new registration, if a consumer ever has such work, and no reading of this one.

## Deviations

- **The machine was not idle.** The registration asks for one machine with nothing else running. This was a desktop in use: the load
  average was 2.2 at the start and 1.3 at the end, on 14 cores, and a review job wakes there every five minutes. The clock is
  CPU time, and over the five repeats of a task in R and S the spread (largest minus smallest, over the median) was 2 % in the median
  and 7 % at the 95th percentile. It cannot turn 2.05 into less than 1.

## What it does not say

What [PREREG.md](PREREG.md) lists under "What it cannot say" stands: B and C are programs and not minds, the histories are synthetic, and
the times are those of pure Python on one machine.
