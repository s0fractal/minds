import assert from "node:assert/strict";
import test from "node:test";
import { driftSummary, livingFrameDiff, quorumSummary, statusChanges } from "./since.mjs";

test("livingFrameDiff detects untouched vs dirty frames and new/removed decisions", () => {
  const beforeStatuses = { c1: { active: true }, c2: { active: true }, c3: { active: false } };
  const afterStatuses = { c1: { active: true }, c2: { active: false }, c3: { active: false }, c4: { active: true } };
  const delta = statusChanges(beforeStatuses, afterStatuses);
  const beforeFrames = {
    d1: { statement: "keep intact", frame_cells: ["c1", "c3"], mark: "m1" },
    d2: { statement: "touched frame", frame_cells: ["c1", "c2"], mark: "m2" },
    d3: { statement: "one more seal", frame_cells: ["c1"], mark: "m3" },
    d4: { statement: "stored before marks", frame_cells: ["c1"] },
    d_gone: { statement: "retired decision", frame_cells: ["c3"] },
  };
  const afterFrames = {
    d1: { statement: "keep intact", frame_cells: ["c1", "c3"], mark: "m1" },
    d2: { statement: "touched frame", frame_cells: ["c1", "c2"], mark: "m2" },
    d3: { statement: "one more seal", frame_cells: ["c1"], mark: "m3b" },
    d4: { statement: "stored before marks", frame_cells: ["c1"], mark: "m4" },
    d_new: { statement: "new decision", frame_cells: ["c4"] },
  };
  const diff = livingFrameDiff(beforeFrames, afterFrames, delta);
  assert.equal(diff.untouched.length, 1);
  assert.equal(diff.untouched[0].id, "d1");
  assert.deepEqual(diff.dirty.map((x) => x.id), ["d2", "d3"], "a seal that moves no status still touches the frame");
  assert.deepEqual(diff.notCompared.map((x) => x.id), ["d4"]);
  assert.equal(diff.dirty[0].changedInFrame, 1);
  assert.equal(diff.newDecisions.length, 1);
  assert.equal(diff.newDecisions[0].id, "d_new");
  assert.deepEqual(diff.removedDecisions, ["d_gone"]);
  assert.match(diff.doesNotEstablish, /outside the frame/i);
});

test("quorumSummary computes margin, pinned overlap, and single-keyset illusion", () => {
  const q = {
    decision: "d1",
    threshold: 1,
    counted_count: 1,
    margin: 0,
    counted: [{ key: "aaaa", name: "solo" }],
    single_keyset_illusion: true,
    does_not_establish: "Policy cone only.",
  };
  const s = quorumSummary(q, ["BBBB"]);
  assert.equal(s.margin, 0);
  assert.equal(s.pinnedCounted.length, 0);
  assert.equal(s.unpinnedCounted.length, 1);
  assert.equal(s.singleKeysetIllusion, true);
  assert.equal(s.doesNotEstablish, "Policy cone only.");

  const q2 = {
    decision: "d2",
    threshold: 2,
    counted_count: 3,
    margin: 1,
    counted: [{ key: "aaaa", name: "a" }, { key: "bbbb", name: "b" }, { key: "cccc", name: "c" }],
    single_keyset_illusion: false,
  };
  const s2 = quorumSummary(q2, ["AAAA", "cccc"]);
  assert.equal(s2.margin, 1);
  assert.equal(s2.pinnedCounted.length, 2);
  assert.equal(s2.singleKeysetIllusion, false);
});

test("driftSummary preserves release commit, commits ahead, and touched claims limit note", () => {
  const dr = driftSummary({
    release_commit: "43eb60f0",
    main_head: "747f89b8",
    commits_ahead: 5,
    claims_touched: ["claim.a", "claim.b"],
    claims_touched_count: 2,
    claims_of: 9,
    claims_touched_by: { "a.py": 2, "b.py": 1 },
    does_not_establish: "not verified on main",
  });
  assert.equal(dr.releaseCommit, "43eb60f0");
  assert.equal(dr.commitsAhead, 5);
  assert.equal(dr.claimsTouched, "2 of 9, by a change of a.py (2), b.py (1)");
  assert.equal(dr.doesNotEstablish, "not verified on main");
  const said = (d) => driftSummary(d).claimsTouched;
  assert.equal(said({ claims_touched: [], claims_touched_count: 0, claims_of: 9, claims_touched_by: {} }), "none");
  assert.equal(said({ claims_touched: null, claims_touched_count: null, claims_of: null, claims_touched_by: null }), "unknown");
  assert.equal(said({ claims_touched: [], claims_touched_count: 0 }), "unknown", "an index of the old count, which missed touches");
  assert.equal(said(undefined), "unknown");
});
