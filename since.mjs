// What each cell reads now against what it read at the last projection this browser accepted: the kernel's bits as the
// witnessed projection states them (its output, not rerun here), cell by cell. A change named here is the projection's
// word, as the page's verdict is; nothing here says why a cell changed, nor that a cell left out could not have.
export function statusChanges(before, after) {
  const changed = [], added = [];
  let same = 0;
  for (const [cid, bits] of Object.entries(after)) {
    const was = before[cid];
    if (!was) { added.push(cid); continue; }
    const diff = Object.keys(bits).filter((k) => Boolean(bits[k]) !== Boolean(was[k]));
    if (diff.length) changed.push({ cid, gained: diff.filter((k) => bits[k]), lost: diff.filter((k) => !bits[k]) });
    else same += 1;
  }
  return { same, changed, added, gone: Object.keys(before).filter((cid) => !(cid in after)) };
}

// Which decisions' frames no object of the commits between two visits touched. A frame's `mark` (experiments/witness/
// frame.py) names everything such an object is compared with, the seals on the cells it watches among them, so statuses
// that read the same are not enough: an equal mark is. A frame without one on either side is not compared. Only for two
// projections of one history, which the caller has checked.
export function livingFrameDiff(beforeFrames, afterFrames, statusDelta) {
  const dirty = new Set();
  for (const item of statusDelta?.changed ?? []) dirty.add(item.cid);
  for (const cid of statusDelta?.added ?? []) dirty.add(cid);
  for (const cid of statusDelta?.gone ?? []) dirty.add(cid);
  const untouched = [];
  const changedFrames = [];
  const notCompared = [];
  const newDecisions = [];
  const removedDecisions = [];
  const before = beforeFrames ?? {};
  const after = afterFrames ?? {};
  for (const [did, cur] of Object.entries(after)) {
    const prev = before[did];
    if (!prev) {
      newDecisions.push({ id: did, statement: cur.statement ?? "", frameSize: (cur.frame_cells ?? []).length });
      continue;
    }
    const prevSet = new Set(prev.frame_cells ?? []);
    const curCells = cur.frame_cells ?? [];
    const curSet = new Set(curCells);
    const touchedInFrame = curCells.filter((c) => dirty.has(c));
    const frameChanged = prevSet.size !== curSet.size || curCells.some((c) => !prevSet.has(c));
    if (!prev.mark || !cur.mark) {
      notCompared.push({ id: did, statement: cur.statement ?? "" });
    } else if (prev.mark === cur.mark && !frameChanged && touchedInFrame.length === 0) {
      untouched.push({ id: did, statement: cur.statement ?? "", frameSize: curCells.length });
    } else {
      changedFrames.push({ id: did, statement: cur.statement ?? "", changedInFrame: touchedInFrame.length, frameChanged });
    }
  }
  for (const did of Object.keys(before)) {
    if (!after[did]) removedDecisions.push(did);
  }
  return {
    untouched,
    dirty: changedFrames,
    notCompared,
    newDecisions,
    removedDecisions,
    doesNotEstablish:
      "Untouched: by the publisher's frames, no edge, verdict, seal or scope change since your last visit touched what that decision's status reads. This page does not recompute the frames; silence outside the frame stays unknown.",
  };
}

export function quorumSummary(quorum, pinnedKeys) {
  const pinned = new Set((pinnedKeys ?? []).map((k) => String(k).toLowerCase()));
  const counted = quorum?.counted ?? [];
  const threshold = Number(quorum?.threshold ?? 0);
  const countedCount = Number(quorum?.counted_count ?? counted.length);
  const margin = Number(quorum?.margin ?? countedCount - threshold);
  const pinnedCounted = counted.filter((x) => pinned.has(String(x.key).toLowerCase()));
  return {
    decision: quorum?.decision ?? null,
    threshold,
    countedCount,
    margin,
    counted,
    pinnedCounted,
    unpinnedCounted: counted.filter((x) => !pinned.has(String(x.key).toLowerCase())),
    singleKeysetIllusion: Boolean(quorum?.single_keyset_illusion ?? countedCount <= 1),
    doesNotEstablish:
      quorum?.does_not_establish ??
      "Quorum margin measures signatures under this bundle's chosen policy cone only; shared operators and outside keys are not ruled out.",
  };
}

// "none" only where the publisher read the commits and counted no claim; an index that does not say reads "unknown".
function touchedLine(drift) {
  const n = drift?.claims_touched_count, by = Object.entries(drift?.claims_touched_by ?? {});
  if (!Number.isInteger(n) || !drift.claims_touched_by) return "unknown";
  if (n === 0) return "none";
  const named = by.slice(0, 6).map(([what, k]) => `${what} (${k})`).join(", ");
  return `${n} of ${drift.claims_of}, by a change of ${named}${by.length > 6 ? ` and ${by.length - 6} more` : ""}`;
}

export function driftSummary(drift) {
  return {
    releaseCommit: drift?.release_commit ?? null,
    mainHead: drift?.main_head ?? null,
    commitsAhead: drift?.commits_ahead ?? null,
    claimsTouched: touchedLine(drift),
    doesNotEstablish:
      drift?.does_not_establish ??
      "This index does not say how touched claims were counted.",
  };
}
