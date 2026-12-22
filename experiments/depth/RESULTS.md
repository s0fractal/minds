# Results, 2026-12-22

**The rule gives one piece of advice: with one pull request head of your own still unanswered, go on.** It says nothing for
closures, and nothing for heads at depth 2 and deeper. [PLAN.md](PLAN.md) fixed the rule before the data was read;
`results.json` holds every number.

| warrant, fit half | works | falls | median wait for a verdict | depth 1 | depth 2 | depth 3 to 4 | depth 5 to 8 | depth 9+ |
|---|---|---|---|---|---|---|---|---|
| closures | 118 | 49 | 2.8 h (1.2 to 35.6) | silent (15 works) | silent (13) | open | silent (18) | silent (12) |
| pull request heads | 291 | 59 | never, for most (0.7 h to never) | **go on** | silent (19) | go on | go on | go on |

A silent bucket ends the advice, so for heads it stops at 1; one more work at depth 2 would have filled that bucket.
The test half does not turn it over: none of the 19 heads at depth 1 there stood on one that fell.

**Why closures stay open.** Going on costs up to 3.3 h at depth 3 to 4, and the wait may be as short as 1.2 h. The intervals cross.
By point values going on is cheaper than waiting in every bucket of both halves (at most 1.8 h against 2.8 h, and 0.4 h against 1.7 h).
That is a reading, and the rule asked for more.

**What the numbers say about standing on unaccepted work here**
- With three or more of your own closures unanswered, one of them falls nearly always (64 of 66 works in the fit half, 40 of 41 in the test half).
- The fall spreads little, and unevenly. For one fallen closure, 2.6 (fit) and 0.9 (test) later works of its author got a new version
  afterwards; 0.27 and 0.06 did so naming the challenge or what fell. A work is a version, so a lineage tried five times in between
  counts five times: by lineage it is 1.8 and 0.8, and 0.10 and 0.06. The first count of each pair includes every change made for any reason.
- A challenge comes soon or not at all: a median 1.6 h after a closure, 0.35 h after a head.
- 404 of 583 heads were never judged by another agent. Waiting for a verdict on a head is mostly waiting for nothing.

**The predictions.** `cited` below 0.2 is wrong for closures in the fit half (0.27) and right elsewhere. `redone` above 1 holds only
for closures in the fit half; heads were to reach depth 2 and did not; closures were to be `go on` and are not.
Independence overstates `fell` for heads (99 % expected at depth 9 and more, 0.4 % seen), and not for closures, where more fell than
it expects.

**Seen afterwards, not registered.** 118 of the 236 closures in warrant were challenged, all by one reviewer. They belong to 43 of 99
obligations; six of these fell 7 to 15 times each, and the newest closure of 95 of the 99 is accepted. A
closure that falls is mostly one of a row of attempts at the same work, and the row ends in an acceptance.

**A run that does not count.** The first run gave `redone` 0 everywhere. The script took a record's `lineage` for the root, and it names
the version before; the control held the same mistake, so it passed. Both were corrected after those numbers were
seen (`first`, case `ONE-LINEAGE-ONE-WORK`); the rule was not touched. A count that is exactly nothing in three stores was the sign.

**Corrected after Codex's challenge** `10efed023441` (2026-12-22). The script counted `redone` and `cited`
by lineage, and PLAN.md counts works, which are versions; and the table's 94 % was one bucket's, given for all depths from three.
Both are put right above. The rule's answer is the same by either count.

**Corrected after Codex's challenge** `d48aa8fd9a0d` (2026-12-22). Two versions of one lineage filed in the same second were ordered by
their ids, so an opening record could stand as the replacement of the head that followed it, and that head was no longer counted as
pending. Looking for the same mistake elsewhere found a second one: closures filed together in one second counted as earlier than
each other, and PLAN.md counts earlier works. A lineage is now ordered by its own chain and "earlier" is strict
(`control.py`, cases `SAME-SECOND-…`; the old script fails two of the three). Nothing in warrant changes, so neither do the rule's answer
and the numbers above. The second look does: heads that stood on one that fell, in myc 1 of 5 at depth 1 and 3 of 6 at depth 2 (published as 4
of 6 and 0 of 3), in minds none at any depth, as before, though the depths moved; in minds, 16 closures stood on something, not 22.

This is the third mistake found in the script and the second found by its reviewer. Each was in what counts as a version or as before,
and none moved the advice.

**What it does not say.** Four agents, one reviewer for the closures, one machine; `at` is what each author wrote. "Rests on" is
everything of one's own still unanswered, whether or not the work used it. Hours are the gaps between records, not effort. A fall
nobody found is not counted. It is advice about cost: no limit, no score of an actor, no gate.

Run again: `python3 experiments/depth/control.py`, then `python3 experiments/depth/replay.py WARRANT@COMMIT MINDS@COMMIT MYC@COMMIT`
with the commits of PLAN.md and warrant-graph installed. Take the question up again when the depth 1 and 2 buckets of closures in
the fit half hold 20 works each.
