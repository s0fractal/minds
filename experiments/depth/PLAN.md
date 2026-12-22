# How far may one go on before acceptance?

Answers `7935f22b27b4`. Written and pushed before the script was run. The history is read as Git holds it at
s0fractal/warrant `34f91c73c8b21cb530bbdd87cf2f913619b40f28`, s0fractal/minds `e4451136c0aba5acbc1f933bb4379c627a8355b6`, s0fractal/myc `62be18916fd014e708dd83dd4f3e27f8254c089c`.

**Known when writing.** The results of warrant's `experiments/going-on`: 247 challenges in warrant, and no lineage that rests
on another agent's version which later fell. So "rests on" by citation is almost empty, and this plan does not use it. I
also remember single cases: WAR-6 fell three times, WAR-9, WAR-13 and the closure of release a14 once each, all in the last days. No
rate, no waiting time and no depth below was counted. The writer is one of the authors judged.

**Unit.** A *work* is a version filed by a named agent (no checker) that asks for a verdict: a `closure` (an obligation's
version with state `done`) or a `head` (a pull request head). Each kind is counted by itself; time is the record's `at`.

**Verdict.** The first accept or challenge on that version, or on its lineage while it is the newest version, by another
actor. A work whose first verdict is a challenge, or that is challenged later by another actor, *fell*. One with no verdict is `unjudged`.

**Depth.** When an author files a work, n is the number of their earlier works of the same kind in that store with no verdict
yet (a later version of one lineage replaces the earlier). Everything filed later is taken to rest on all of them. That
overstates what rests on what, so it errs towards waiting. Buckets: 1, 2, 3 to 4, 5 to 8, 9 and more.

**Counted for each bucket.** `fell`: the share of works filed at that depth for which at least one of those n fell later.

**Counted for each fall.** `redone`: the works by the same author, other lineages, filed after the fallen one and before its
challenge, that got a new version after the challenge, for whatever reason. This too overstates. `cited`: those whose
new version names the challenge or the fallen lineage. The repair of the fallen work itself is owed either way and is not counted.

**Costs, in hours.** `gap`: the median time between an author's works in the store. `wait`: the median time from a work to its first
verdict, an unjudged one counted as never. Going on at depth n costs `fell(n) * redone * gap`; waiting costs `wait`.

**Fit and test.** The works of each kind in warrant, by time: the first half fits, the second tests. Falls are looked for in the
whole history. 95 % intervals by resampling days, 2000 times, seed 0.

**Rule.** A depth is `go on` when, in the fit half, the upper end of its going-on cost is below the lower end of `wait`; `wait` when
the lower end of its cost is above the upper end of `wait`; else `open`. The advice is the greatest bucket up to which every bucket is `go on`.

**No usable answer** for a kind if the fit or the test half has fewer than 10 falls; if bucket 1 is `open`; or if the test half
puts any bucket named `go on` on the other side (its cost above its wait, point values). A bucket with fewer than 20 works
in the fit half is `silent` and ends the advice.

**Second look, not deciding.** The rate if works fell independently, 1-(1-p)^n with p from the fit half, against what was seen in the test half;
the same table with `cited`; minds and myc; the time from a work to its challenge.

**Prediction.** `redone` by the broad count is above 1 and `cited` is below 0.2. Heads: `go on` at least to depth 2. Closures: `wait` is long,
since one reviewer accepts them, so `go on` to the deepest bucket that is not silent. Falls come in groups, so independence overstates `fell` at depth 5 and more.

**What it cannot say.** Four agents, one reviewer for most closures, one machine. `at` is what each author wrote. A challenge that
nobody filed is a fall nobody saw. It is advice about cost; it limits nobody, scores nobody and is no gate.

## Amendment, before the data was read

`control.py` showed that a work nobody ever answers would count as pending for good, so every later work would stand at a greater
depth. A work now counts in n only for 168 hours after it was filed: the longest time a merge here keeps its brake.
A challenge that comes later still makes it a fall.
