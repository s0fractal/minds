import Vars1.Delta

/-!
# Executable Frame & Delta oracle (`frame.py` and `delta.py`)

Pure functional Lean 4 implementation of witness frames (`frame.py:frame`, `touches`) and
the reverse delta walk (`delta.py:Up`, `dirty`), over arrays built in one pass, for execution
over the live `refs/vars/heads/minds` chain while keeping clean relational equivalences in
`Vars1/ExecFrameProof.lean`.

Two representation choices match Python byte-for-byte:
* A verdict's `named_slot` can hash to bytes that are not present as a cell in `T.cells`.
  Verdicts sharing that `named_slot` still link through `namedKey : Option Nat` (`on_named`),
  while `namedCell : Option Nat` records `some m` only when that checkpoint cell exists in `T.cells`.
* Every output list is returned in strictly ascending index order (`0 … F.n - 1`) without
  duplicates, matching sorted cell/target sets.
-/

namespace Vars1.Exec

/-- Per-cell metadata needed to compute Settled/Grounded frames and delta reachability. -/
structure FrameCell where
  isLocal : Bool := false
  isEval : Bool := false
  isVerdict : Bool := false
  isLatching : Bool := false
  hasOwnPol : Bool := false
  attests : List Nat := []
  payload : Option Nat := none
  namedKey : Option Nat := none
  namedCell : Option Nat := none
  relies : List Nat := []
  evict : List Nat := []
  supersedes : List Nat := []
  deriving Repr, Inhabited

/-- Whole-tip input matching `experiments/witness/frame.Tip`. -/
structure FrameFacts where
  n : Nat
  kCnt : Nat
  cell : Nat → FrameCell
  rules : Nat
  waiting : Bool
  rulesWaiting : Bool

/-- Delta objects from a later tip extending `T.tip` (`experiments/witness/frame.touches`, `delta.dirty`). -/
structure DeltaFacts where
  newScopeRulesChange : Bool := false
  newScopeFallback : Bool := false
  newEvicts : List Nat := []
  newAttests : List Nat := []
  newVerdictPayloads : List Nat := []
  newVerdictNamedCells : List Nat := []
  newSeals : List Nat := []
  deriving Repr, Inhabited

/-- Decidable membership arrays returned by `execFrame`. -/
structure FrameResult where
  read : Array Bool
  guard : Array Bool
  judges : Array Bool
  named : Array Bool
  sources : Array Bool
  evaluated : Array Bool
  watch : Array Bool
  fallback : Array Bool
  covered : Bool

/-- Well-formedness of indices in `FrameFacts`. -/
structure FrameFacts.Valid (F : FrameFacts) : Prop where
  attests : ∀ w t, w < F.n → t ∈ (F.cell w).attests → t < F.n
  payload : ∀ w t, w < F.n → (F.cell w).payload = some t → t < F.n
  namedKey : ∀ w k, w < F.n → (F.cell w).isVerdict = true → (F.cell w).namedKey = some k → k < F.kCnt
  namedCell : ∀ w m, w < F.n → (F.cell w).namedCell = some m → m < F.n
  relies : ∀ w r, w < F.n → r ∈ (F.cell w).relies → r < F.n
  evict : ∀ w t, w < F.n → t ∈ (F.cell w).evict → t < F.n
  supersedes : ∀ w y, w < F.n → y ∈ (F.cell w).supersedes → y < F.n

/-! ## Generic array closure and adjacency builders

The builders read each edge once. `clos` passes over every cell and edge until nothing changes, at most `n` times, so a
chain of `n` cells costs `n²`; `frame.py` walks a worklist and reads each edge once. -/

/-- Push `(x, y)` pairs so `acc[y]` collects every `x` pointing to `y`. -/
def addEdgesGo : List (Nat × Nat) → Array (List Nat) → Array (List Nat)
  | [], acc => acc
  | (x, y) :: rest, acc =>
      let acc' := if h : y < acc.size then acc.set y (x :: acc[y]) h else acc
      addEdgesGo rest acc'

/-- Build reverse adjacency array `revAdj[y] = [x | (x, y) ∈ edges]` of size `size`. -/
def buildRevAdj (size : Nat) (edges : List (Nat × Nat)) : Array (List Nat) :=
  addEdgesGo edges (Array.replicate size [])

/-- Collect directed pairs `(x, y)` across `0 … n - 1` using per-node neighbor list `fwd x`. -/
def collectPairs (n : Nat) (fwd : Nat → List Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun x => (fwd x).map (x, ·)

/-- Build reverse adjacency directly from forward neighbor lists `fwd : Nat → List Nat`. -/
def mkRevAdj (n : Nat) (fwd : Nat → List Nat) : Array (List Nat) :=
  buildRevAdj n (collectPairs n fwd)

/-- Build forward adjacency array `fwdArr[x] = fwd x` of size `n` for O(1) lookup. -/
def mkFwdArr (n : Nat) (fwd : Nat → List Nat) : Array (List Nat) :=
  Array.ofFn (n := n) fun x => fwd x.val

/-- Convert a `Nat → Bool` predicate into an `Array Bool` of size `n`. -/
def mkBoolArr (n : Nat) (p : Nat → Bool) : Array Bool :=
  Array.ofFn (n := n) fun i => p i.val

/-- Mark every index in `xs` (`< a.size`) as `true` in `a`. -/
def markListGo : List Nat → Array Bool → Array Bool
  | [], a => a
  | i :: rest, a =>
      let a' := if h : i < a.size then a.set i true h else a
      markListGo rest a'

/-- Build a boolean array of size `n` marking all valid indices in `xs`. -/
def markArr (n : Nat) (xs : List Nat) : Array Bool :=
  markListGo xs (Array.replicate n false)

/-- Convert an `Array Bool` into ascending indices `< a.size`. -/
def boolArrToList (a : Array Bool) : List Nat :=
  (List.range a.size).filter fun i => a.getD i false

/-- Pointwise OR of two boolean arrays of size `n`. -/
def orArr (n : Nat) (a b : Array Bool) : Array Bool :=
  Array.ofFn (n := n) fun i => a.getD i.val false || b.getD i.val false

/-- One BFS-like relaxation round over reverse adjacency `revAdj`. -/
def closStep (n : Nat) (revAdj : Array (List Nat)) (cur : Array Bool) : Array Bool :=
  Array.ofFn (n := n) fun y =>
    cur.getD y.val false || (revAdj.getD y.val []).any (fun x => cur.getD x false)

/-- Iterate `closStep` until fixed point, bounded by `n` rounds. -/
def closLoop (n : Nat) (revAdj : Array (List Nat)) : Nat → Array Bool → Array Bool
  | 0, cur => cur
  | k + 1, cur =>
      let nxt := closStep n revAdj cur
      if nxt == cur then cur else closLoop n revAdj k nxt

/-- Least closed predicate `≥ init` under `revAdj` on indices `0 … n - 1`. -/
def clos (n : Nat) (revAdj : Array (List Nat)) (init : Array Bool) : Array Bool :=
  closLoop n revAdj n init

/-! ## Spec-exact relational graphs for `FrameFacts` -/

/-- Direct targets judged by cell `w`: `attests` plus verdict `payload`. -/
def directTargets (c : FrameCell) : List Nat :=
  if c.isVerdict then
    match c.payload with
    | some p => p :: c.attests
    | none => c.attests
  else c.attests

/-- `DirectJudgeRel F v w`: `w < F.n` directly attests `v` or is a verdict with payload `v`. -/
def DirectJudgeRel (F : FrameFacts) (v w : Nat) : Prop :=
  w < F.n ∧ v ∈ directTargets (F.cell w)

/-- `JudgeRel F v j`: `j` is in `judges_of(v)` (direct or via shared `namedKey`). -/
def JudgeRel (F : FrameFacts) (v j : Nat) : Prop :=
  j < F.n ∧ (DirectJudgeRel F v j ∨
    ∃ k w, DirectJudgeRel F v w ∧
      (F.cell w).isVerdict = true ∧ (F.cell w).namedKey = some k ∧
      (F.cell j).isVerdict = true ∧ (F.cell j).namedKey = some k)

/-- `NamedCellRel F v m`: `m < F.n` is the `namedCell` of a direct judge `w` of `v`. -/
def NamedCellRel (F : FrameFacts) (v m : Nat) : Prop :=
  m < F.n ∧ ∃ w, DirectJudgeRel F v w ∧ (F.cell w).isVerdict = true ∧ (F.cell w).namedCell = some m

/-- `JRel F v x`: one step from `v` to a judge `x` or named checkpoint cell `x`. -/
def JRel (F : FrameFacts) (v x : Nat) : Prop :=
  JudgeRel F v x ∨ NamedCellRel F v x

/-- `RelRel F x r`: `x` relies directly on `r` (`r < F.n`). -/
def RelRel (F : FrameFacts) (x r : Nat) : Prop :=
  x < F.n ∧ r < F.n ∧ r ∈ (F.cell x).relies

/-- `BRel F x y`: `x` reaches `y` by an incoming eviction edge into `x` or `x` superseding `y`. -/
def BRel (F : FrameFacts) (x y : Nat) : Prop :=
  x < F.n ∧ y < F.n ∧ (y ∈ (F.cell x).supersedes ∨ x ∈ (F.cell y).evict)

/-- `EvalRel F u v`: `u` is an evaluated cell whose Settled `read` reaches evaluated cell `v`. -/
def EvalRel (F : FrameFacts) (u v : Nat) : Prop :=
  u < F.n ∧ v < F.n ∧ (F.cell u).isEval = true ∧ (F.cell v).isEval = true ∧
    ∃ a, Opt (JRel F) u a ∧ RTC (RelRel F) a v

/-- `RawEvalRel F u v`: one evaluated-reachability step from root `u` (`frame.py` allows any root `d`). -/
def RawEvalRel (F : FrameFacts) (u v : Nat) : Prop :=
  u < F.n ∧ v < F.n ∧ (F.cell v).isEval = true ∧
    ∃ a, Opt (JRel F) u a ∧ RTC (RelRel F) a v

/-! ## Index arrays, built once per tip -/

/-- Forward & reverse index arrays built once per `FrameFacts`. -/
structure FrameIndex where
  onNamed : Array (List Nat)         -- size kCnt: verdict cells sharing namedKey k
  onNamedCell : Array (List Nat)     -- size n: verdict cells whose namedCell = some m
  directJudgesOf : Array (List Nat)  -- size n: {w | DirectJudgeRel F v w}
  relRev : Array (List Nat)          -- size n: parents in RelRel (r -> x for forward clos of RelRel)
  relFwd : Array (List Nat)          -- size n: children in RelRel (for backward clos of inv RelRel)
  bRev : Array (List Nat)            -- size n: parents in BRel (for forward guard clos)
  bFwd : Array (List Nat)            -- size n: children in BRel (for backward guard clos)

/-- Collect `(namedKey, w)` pairs for verdict cells in `0 … F.n - 1`. -/
def namedKeyPairs (F : FrameFacts) : List (Nat × Nat) :=
  (List.range F.n).filterMap fun w =>
    let c := F.cell w
    if c.isVerdict then c.namedKey.map (·, w) else none

/-- Collect `(namedCell, w)` pairs for verdict cells in `0 … F.n - 1`. -/
def namedCellPairs (F : FrameFacts) : List (Nat × Nat) :=
  (List.range F.n).filterMap fun w =>
    let c := F.cell w
    if c.isVerdict then c.namedCell.map (·, w) else none

/-- Construct `FrameIndex` for `F` in one pass over `0 … F.n - 1`. -/
def buildFrameIndex (F : FrameFacts) : FrameIndex :=
  let onNamed := addEdgesGo ((namedKeyPairs F).map fun (k, w) => (w, k)) (Array.replicate F.kCnt [])
  let onNamedCell := addEdgesGo ((namedCellPairs F).map fun (m, w) => (w, m)) (Array.replicate F.n [])
  let directJudgesOf := mkRevAdj F.n (fun w => directTargets (F.cell w))
  let relRev := mkRevAdj F.n (fun x => (F.cell x).relies)
  let relFwd := mkFwdArr F.n (fun x => (F.cell x).relies)
  let bFwdFn := fun x : Nat => (F.cell x).supersedes
  let bEvictFn := fun y : Nat => (F.cell y).evict
  let evictSourcesOf := mkRevAdj F.n bEvictFn
  let supRev := mkRevAdj F.n bFwdFn
  let bRev := Array.ofFn (n := F.n) fun y => supRev.getD y.val [] ++ (F.cell y.val).evict
  let bFwd := Array.ofFn (n := F.n) fun x => (F.cell x.val).supersedes ++ evictSourcesOf.getD x.val []
  { onNamed, onNamedCell, directJudgesOf, relRev, relFwd, bRev, bFwd }

/-! ## Executable `frame` and `touches` (`experiments/witness/frame.py`) -/

/-- `judges_of(v)` using `FrameIndex`. -/
def judgesOfList (F : FrameFacts) (ix : FrameIndex) (v : Nat) : List Nat :=
  let direct := ix.directJudgesOf.getD v []
  let viaNamed := direct.flatMap fun w =>
    let c := F.cell w
    if c.isVerdict then
      match c.namedKey with
      | some k => ix.onNamed.getD k []
      | none => []
    else []
  direct ++ viaNamed

/-- `{m | NamedCellRel F v m}` using `FrameIndex`. -/
def namedCellsOfList (F : FrameFacts) (ix : FrameIndex) (v : Nat) : List Nat :=
  (ix.directJudgesOf.getD v []).filterMap fun w =>
    let c := F.cell w
    if c.isVerdict then c.namedCell else none

/-- Mark `{v} ∪ judgesOfList v ∪ namedCellsOfList v` in `arr`. -/
def markRootOptJ (F : FrameFacts) (ix : FrameIndex) (v : Nat) (arr : Array Bool) : Array Bool :=
  let a1 := markListGo [v] arr
  let a2 := markListGo (judgesOfList F ix v) a1
  markListGo (namedCellsOfList F ix v) a2

/-- Mark `readSeed` for a list of newly added `ev` cells. -/
def markBatchOptJ (F : FrameFacts) (ix : FrameIndex) : List Nat → Array Bool → Array Bool
  | [], arr => arr
  | v :: vs, arr => markBatchOptJ F ix vs (markRootOptJ F ix v arr)

/-- Grounded evaluation closure step helper for `execFrameWith`. -/
def execFrameGo (F : FrameFacts) (ix : FrameIndex) : Nat → Array Bool → Array Bool → Array Bool × Array Bool
  | 0, curEv, curRead => (curEv, curRead)
  | m + 1, curEv, curRead =>
      let nxtEv := Array.ofFn (n := F.n) fun x =>
        curEv.getD x.val false || (curRead.getD x.val false && (F.cell x.val).isEval)
      let added := (List.range F.n).filter fun v => nxtEv.getD v false && !curEv.getD v false
      if added.isEmpty then (curEv, curRead)
      else
        let newSeed := markBatchOptJ F ix added curRead
        execFrameGo F ix m nxtEv (clos F.n ix.relRev newSeed)

/-- Pair `(ev, read)` computed by `execFrameWith`. -/
def execFrameEvRead (F : FrameFacts) (ix : FrameIndex) (d : Nat) (grounded : Bool) : Array Bool × Array Bool :=
  let evInit := markArr F.n (if d < F.n then [d] else [])
  let seed0 := markBatchOptJ F ix (if d < F.n then [d] else []) (Array.replicate F.n false)
  let rd0 := clos F.n ix.relRev seed0
  if grounded then execFrameGo F ix F.n evInit rd0 else (evInit, rd0)

/-- Executable `frame.py:frame` using prebuilt `FrameIndex`. -/
def execFrameWith (F : FrameFacts) (ix : FrameIndex) (d : Nat) (grounded : Bool) : FrameResult :=
  let p := execFrameEvRead F ix d grounded
  let ev := p.1
  let read := p.2
  let evList := boolArrToList ev
  let guard := clos F.n ix.bRev read
  let judges := evList.foldl (fun acc v => markListGo (judgesOfList F ix v) acc) (Array.replicate F.n false)
  let named := evList.foldl (fun acc v => markListGo (namedCellsOfList F ix v) acc) (Array.replicate F.n false)
  let guardList := boolArrToList guard
  let sources := mkBoolArr F.n fun w => ((F.cell w).evict).any fun x => guard.getD x false
  let watch := Array.ofFn (n := F.n) fun x =>
    judges.getD x.val false || sources.getD x.val false ||
      (guard.getD x.val false && (F.cell x.val).isLatching)
  let fallback := Array.ofFn (n := F.n) fun v =>
    ev.getD v.val false && !(F.cell v.val).hasOwnPol
  let covered := guardList.all fun x => (F.cell x).isLocal
  { read, guard, judges, named, sources, evaluated := ev, watch, fallback, covered }

/-- Compute the full Witness Frame for decision `d` at `F`. -/
def execFrame (F : FrameFacts) (d : Nat) (grounded : Bool) : FrameResult :=
  execFrameWith F (buildFrameIndex F) d grounded

/-- Executable `frame.py:touches`: true iff `D` touches `d`'s frame. -/
def execTouchesWith (F : FrameFacts) (ix : FrameIndex) (d : Nat) (grounded : Bool) (D : DeltaFacts) : Bool :=
  let fr := execFrameWith F ix d grounded
  if !fr.covered then true
  else if F.rulesWaiting || D.newScopeRulesChange then true
  else
    let hasFallback := (List.range F.n).any fun v => fr.fallback.getD v false
    if hasFallback && (F.waiting || D.newScopeFallback) then true
    else
      D.newEvicts.any (fun t => fr.guard.getD t false) ||
      D.newAttests.any (fun v => fr.evaluated.getD v false) ||
      D.newVerdictPayloads.any (fun v => fr.evaluated.getD v false) ||
      D.newVerdictNamedCells.any (fun m => fr.named.getD m false) ||
      D.newSeals.any (fun x => fr.watch.getD x false)

def execTouches (F : FrameFacts) (d : Nat) (grounded : Bool) (D : DeltaFacts) : Bool :=
  execTouchesWith F (buildFrameIndex F) d grounded D

/-! ## Executable `Up` and `dirty` (`experiments/witness/delta.py`) -/

/-- `up.judged(j)`: `{v | JudgeRel F v j}`. -/
def judgedBy (F : FrameFacts) (ix : FrameIndex) (j : Nat) : List Nat :=
  if j < F.n then
    let c := F.cell j
    let base := directTargets c
    let shared :=
      if c.isVerdict then
        match c.namedKey with
        | some k => (ix.onNamed.getD k []).flatMap fun w => directTargets (F.cell w)
        | none => []
      else []
    base ++ shared
  else []

/-- `up.named_for(m)`: `{v | NamedCellRel F v m}`. -/
def namedFor (F : FrameFacts) (ix : FrameIndex) (m : Nat) : List Nat :=
  if m < F.n then
    (ix.onNamedCell.getD m []).flatMap fun w => directTargets (F.cell w)
  else []

/-- Mark `{v | isEval v ∧ Opt (JRel F) v y}` for a single cell `y`. -/
def markEvalOptJOne (F : FrameFacts) (ix : FrameIndex) (a : Array Bool) (y : Nat) : Array Bool :=
  let a1 := if (F.cell y).isEval then markListGo [y] a else a
  let a2 := markListGo ((judgedBy F ix y).filter fun v => (F.cell v).isEval) a1
  markListGo ((namedFor F ix y).filter fun v => (F.cell v).isEval) a2

/-- Given an array of targets reached in `RelRel` ancestor closure `anc`, mark all `{v | isEval v}`
whose `Opt (JRel F) v y` lands in `anc`. -/
def markEvalOptJPre (F : FrameFacts) (ix : FrameIndex) (anc : Array Bool) (acc : Array Bool) : Array Bool :=
  (boolArrToList anc).foldl (markEvalOptJOne F ix) acc

/-- One reverse step of `EvalRel`: `u` is added to `curEv` when `u` is `isEval` and reaches some cell in `curEv`
via `Opt JRel` then `RTC RelRel`. -/
def upEvalStep (F : FrameFacts) (ix : FrameIndex) (curEv : Array Bool) : Array Bool :=
  let anc := clos F.n ix.relFwd curEv
  markEvalOptJPre F ix anc curEv

/-- Close `initEv ∩ isEval` upwards along inverse `EvalRel` (if `grounded = true`). -/
def upEvalCloseLoop (F : FrameFacts) (ix : FrameIndex) : Nat → Array Bool → Array Bool
  | 0, cur => cur
  | k + 1, cur =>
      let nxt := upEvalStep F ix cur
      if nxt == cur then cur else upEvalCloseLoop F ix k nxt

def execUpLiftArr (F : FrameFacts) (ix : FrameIndex) (grounded : Bool) (seedMask : Array Bool) : Array Bool :=
  let evalSeed := mkBoolArr F.n fun v => seedMask.getD v false && (F.cell v).isEval
  if grounded then upEvalCloseLoop F ix F.n evalSeed else evalSeed

/-- Compute `dirty` with one batched reverse closure per step (and, for Grounded, up to the fixed point of `EvalRel`),
not one per new object. -/
def execDirtyWith (F : FrameFacts) (ix : FrameIndex) (grounded : Bool) (D : DeltaFacts) : Array Bool :=
  if F.rulesWaiting || D.newScopeRulesChange then
    mkBoolArr F.n fun v => (F.cell v).isEval
  else
    -- 1. Collect all cells whose `up.guard` is needed: uncovered cells, newEvicts, and seal targets/latching.
    let guardSeed0 := mkBoolArr F.n fun x => !(F.cell x).isLocal
    let guardSeed1 := markListGo D.newEvicts guardSeed0
    let guardSeed2 := D.newSeals.foldl (fun acc x =>
      if x < F.n then
        let acc1 := markListGo (F.cell x).evict acc
        if (F.cell x).isLatching then markListGo [x] acc1 else acc1
      else acc) guardSeed1
    let rs := clos F.n ix.bFwd guardSeed2
    -- 2. Single RelRel-inverse closure over `rs`, then `Opt JRel` inverse to evaluated roots.
    let anc := clos F.n ix.relFwd rs
    let evFromGuard := markEvalOptJPre F ix anc (Array.replicate F.n false)
    -- 3. Add fallback, attests, payloads, namedCells, and judgedBy(newSeals).
    let ev1 :=
      if F.waiting || D.newScopeFallback then
        Array.ofFn (n := F.n) fun v =>
          evFromGuard.getD v.val false || ((F.cell v.val).isEval && !(F.cell v.val).hasOwnPol)
      else evFromGuard
    let ev2 := markListGo D.newAttests ev1
    let ev3 := markListGo D.newVerdictPayloads ev2
    let ev4 := D.newVerdictNamedCells.foldl (fun acc m => markListGo (namedFor F ix m) acc) ev3
    let ev5 := D.newSeals.foldl (fun acc x => markListGo (judgedBy F ix x) acc) ev4
    -- 4. Lift all collected evaluated seeds upwards under `EvalRel` if grounded = true.
    execUpLiftArr F ix grounded ev5

def execDirty (F : FrameFacts) (grounded : Bool) (D : DeltaFacts) : Array Bool :=
  execDirtyWith F (buildFrameIndex F) grounded D

end Vars1.Exec
