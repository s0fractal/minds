# Strangers read VARS-1

Nothing tests the words of a rule: a witness holds the code to the claim, and a claim quotes the words. Here eight local models, each
alone, write a rule of VARS-1-SPEC.md as a function over whole numbers from its words, a coding of the inputs and two or three examples.
Each program is run on a grid beside a reference. Several programs wrong alike point at the words; one wrong alone, at its model.

Each `NN-*.json` holds what was sent (words, coding, examples) and what was not (reference, grid, and `expected`, the misreading the asker
foretold). They were committed before anyone was asked. Four sentences were then reworded and committed, and the same models asked
again (`again/`) with coding, examples and grid unchanged. The asking is `fed draft` of s0fractal/myc (branch `claude/draft-words`).

    python3 -I experiments/strangers-read/compare.py     # both tables, from the answers kept here

## Results, 2026-12-22

How many of eight agree with the reference on the whole grid:

| rule | first | after rewording | what was misread |
| --- | --- | --- | --- |
| 01 an edge is authorized (§4.1, 3) | 2 | 7 | a quorum does not license `supersedes` or `retires`, only the author's right does: five the same |
| 02 Superseded (§4.2) | 5 | 8 | a superseded `w` counts without an authorized edge: two the same |
| 04 an endorsement withdrawn (§4.2) | 3 | 6 | another key's INVALID verdict withdraws too: three the same |
| 08 exit of `verify-equivocation` (§4.4) | 3 | 5 | chains of different genesis exit 4: two the same; the code was not stated |
| 07 overlap | 8 | not asked again | |
| 06 veto, 05 rotation waits | 3, 1 | not asked again | no two alike: slips of the models, or a rule too long for them |
| 03 Active | 1 | not asked again | the asker's fault: most of it on inputs that cannot be (more authorized edges than edges) |

**01 matters most.** Someone writing another lens from the old sentence would refuse a rebinding that a full quorum sealed, and the two
lenses would name different Active cells on one chain. The code, both kernels and the Lean model were never in doubt; no rule changed.

## New readers, the same day

Six models of other families read the old and the new words of 01, 02, 04 and 08 (plan and answers: `experiments/strangers-read/fresh` of
s0fractal/warrant). Of six: 01 went from 1 to 3, 02 stayed at 3, 04 at 2, and 08 fell from 2 to 1. Over eleven rules of both repositories the new
words are **not shown to help** by the bar set beforehand (9 pairs won, 3 lost, one-sided sign test 0.073); only 01 gained here. The table above looks
better because the words were chosen on those eight readers' answers.

08 lost because "a key sealed both" was read as exactly one. The sentence now says "at least one key" (`fresh/08-fork-exit-one-key.json`), and 8 of all
fourteen read it rightly; four still overlook that chains of different genesis are no fork.

## Limits

One author wrote the questions, the references and the new words, and had read the first answers. The same models answered both times, once
each: a difference of one or two is noise. The references of 01 to 04 were compared with `vars1.py` by reading, not by running it.
Programs are compared by truth value here (by number for 08); `fed draft` is stricter and refuses `in (1, 2)`, so its own count for 01 is 2, then 3.
Local models are weak readers: agreement among them does not show that the words are clear.
