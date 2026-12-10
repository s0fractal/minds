import Vars1.Exec
import Vars1.Pass3
import Vars1.Grounded

/-!
# Executable Pass 3 & Grounded (`vars1exec`)

Computes §4.2 Pass 3 (`Settled`, `Provisional`, `ProjMet`) and `Grounded` from `Facts3`
(the base `Facts` plus policy tables, seals, replay pairs and Pass 3 cell metadata), using
`tab`, `tabFill` (`@[csimp] tabFill_eq_fast`), `sealsOnFast` (`@[csimp] sealsOn_eq_fast`), and
`groundedOfFast` (`@[csimp] groundedOf_eq_fast`) so the compiled code runs in fast rounds over arrays
while keeping clean logical definitions for `Vars1/ExecPass3Proof.lean`.
-/

namespace Vars1.Exec

structure PolF where
  thr : Nat
  keys : List Nat
  deriving Repr, Inhabited

structure SealF where
  target : Nat
  ctx : Nat
  key : Nat
  deriving Repr, Inhabited, DecidableEq

structure CellP3 where
  schema : Schema := .other
  attests : List Nat := []
  customPol : Option Nat := none
  pol0 : Nat := 0
  accScope : Option Nat := none
  req : Bool := false
  expectedSchema : Schema := .other
  attested : Bool := false
  replayed : Bool := false
  witness : Option Nat := none
  verifier : Nat := 0
  deriving Repr, Inhabited

structure Facts3 where
  base : Facts
  cell3 : Nat → CellP3
  pols : Array PolF
  seals : List SealF
  scopeTip : Nat
  replayOK : List (Nat × Nat) := []

/-- Number of distinct member keys of `keys` present in `E`. -/
def countIn (keys : List Nat) (E : List Nat) : Nat :=
  (keys.eraseDups.filter fun k => E.contains k).length

/-- Does endorser list `E` meet policy `p` in `pols`? -/
def quorumP3 (pols : Array PolF) (E : List Nat) (p : Nat) : Bool :=
  match pols[p]? with
  | some pol => decide (pol.thr ≤ countIn pol.keys E)
  | none => false

/-- Evaluation policy index for `v` (`Pass3.evalPol`). -/
def evalPol3 (F3 : Facts3) (v : Nat) : Nat :=
  match (F3.cell3 v).schema with
  | .contract | .decision | .question =>
      (F3.cell3 v).customPol.getD (F3.cell3 F3.scopeTip).pol0
  | _ => (F3.cell3 F3.scopeTip).pol0

/-- `Live(v) := Active(v) ∧ ¬Stale(v)`, tabulated from Pass 1 and Pass 2. -/
def liveArr (F : Facts) (P : Array S1) (st : Array Bool) : Array Bool :=
  tab F.n fun v => (geta P v).act && !(geta st v)

/-- Live accepted foreign scopes of cell `x`, newest first (recursive step for `tabFill`). -/
def stepLiveScopes (F3 : Facts3) (lv : Array Bool) (g0 : Nat → List Nat) (x : Nat) : List Nat :=
  let c := F3.base.cell x
  if c.isLocal then []
  else
    let g := fun w => if x < w then g0 w else []
    let src := above F3.base.n x
    let direct := src.filterMap fun a =>
      let ca := F3.base.cell a
      if geta lv a && ca.isAcc && ca.isLocal && ca.authorized && ca.payload == some x then
        (F3.cell3 a).accScope
      else none
    let hered := src.flatMap fun y =>
      let cy := F3.base.cell y
      if cy.refs.contains x && cy.origin == c.origin then g y else []
    (direct ++ hered).eraseDups

/-- Live accepted foreign scopes for every cell `0 … F3.base.n - 1`. -/
def liveScopesArr (F3 : Facts3) (lv : Array Bool) : Array (List Nat) :=
  tabFill (stepLiveScopes F3 lv) F3.base.n fun _ => []

/-- Logical seal bucketing by `target` index. -/
def sealsOn (n : Nat) (seals : List SealF) : Array (List SealF) :=
  tab n fun w => seals.filter fun s => s.target == w

def sealsOnFastGo (a : Array (List SealF)) : List SealF → Array (List SealF)
  | [] => a
  | s :: ss =>
      let a' := if s.target < a.size then a.set! s.target (s :: a.getD s.target []) else a
      sealsOnFastGo a' ss

/-- Fast O(n + |seals|) seal bucketing, compiled in place of `sealsOn`. -/
def sealsOnFast (n : Nat) (seals : List SealF) : Array (List SealF) :=
  let a := sealsOnFastGo (Array.replicate n []) seals.reverse
  Array.ofFn (n := n) fun i => a.getD i.val []

theorem getD_replicate {α : Type} (n : Nat) (x : α) (w : Nat) :
    (Array.replicate n x).getD w x = x := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  by_cases hw : w < n <;> simp [hw]

theorem size_sealsOnFastGo (a : Array (List SealF)) (xs : List SealF) :
    (sealsOnFastGo a xs).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons s ss ih =>
      simp only [sealsOnFastGo]
      split
      · rw [ih, size_set!]
      · exact ih a

theorem sealsOnFastGo_getD (n : Nat) :
    ∀ (xs : List SealF) (a : Array (List SealF)) (hsz : a.size = n) (w : Nat) (hw : w < n),
      (sealsOnFastGo a xs).getD w [] = (xs.reverse.filter fun s => s.target == w) ++ a.getD w []
  | [], a, _, w, _ => by simp [sealsOnFastGo]
  | s :: ss, a, hsz, w, hw => by
      simp only [sealsOnFastGo, List.reverse_cons, List.filter_append, List.filter_cons, List.filter_nil,
        List.append_assoc]
      split
      · next hs =>
        have hgt : a.getInternal s.target hs = a.getD s.target [] := by simp [Array.getD, hs]
        rw [hgt]
        have hsz' : (a.set! s.target (s :: a.getD s.target [])).size = n := by rw [size_set!, hsz]
        rw [sealsOnFastGo_getD n ss _ hsz' w hw, getD_set! a s.target w [] _ hs]
        by_cases hst : s.target = w
        · simp [hst]
        · have hb : (s.target == w) = false := beq_false_of_ne hst
          simp [Ne.symm hst, hb]
      · next hs =>
        have hne : s.target ≠ w := fun he => hs (he ▸ hsz.symm ▸ hw)
        have hb : (s.target == w) = false := beq_false_of_ne hne
        rw [sealsOnFastGo_getD n ss a hsz w hw]
        simp [hb]

@[csimp] theorem sealsOn_eq_fast : @sealsOn = @sealsOnFast := by
  funext n seals
  simp only [sealsOn, sealsOnFast, tab]
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    have hlt : i < n := by simpa using hi1
    have h := sealsOnFastGo_getD n seals.reverse (Array.replicate n []) (by simp) i hlt
    rw [List.reverse_reverse, getD_replicate, List.append_nil] at h
    exact h.symm

/-- Cumulative seal keys on local cell `w`. -/
def cumulativeKeys (sealsByTarget : Array (List SealF)) (w : Nat) : List Nat :=
  ((geta sealsByTarget w).map (·.key)).eraseDups

/-- Foreign seal keys on cell `w` under foreign scope cell `sf` matching `sf`'s admission policy `pol0`. -/
def foreignEndKeys (F3 : Facts3) (sealsByTarget : Array (List SealF)) (w sf : Nat) : List Nat :=
  let csf := F3.cell3 sf
  if csf.schema == .scope && (F3.base.cell sf).origin == (F3.base.cell w).origin then
    match F3.pols[csf.pol0]? with
    | some pol =>
        (((geta sealsByTarget w).filter fun s => s.ctx == sf && pol.keys.contains s.key).map (·.key)).eraseDups
    | none => []
  else []

/-- Endorser keys counted on cell `w` (§4.2 `WitnessEndorsers`). -/
def witnessEndorsers3 (F3 : Facts3) (sealsByTarget : Array (List SealF)) (ls : Array (List Nat)) (w : Nat) : List Nat :=
  if (F3.base.cell w).isLocal then cumulativeKeys sealsByTarget w
  else ((geta ls w).flatMap (foreignEndKeys F3 sealsByTarget w)).eraseDups

/-- Pre-tabulated endorser key lists for every cell `0 … F3.base.n - 1`. -/
def endorsersArr (F3 : Facts3) (ls : Array (List Nat)) : Array (List Nat) :=
  let sb := sealsOn F3.base.n F3.seals
  tab F3.base.n fun w => witnessEndorsers3 F3 sb ls w

/-- Live INVALID verdicts across the store (pre-filtered once per tip). -/
def invalidVerdicts (F3 : Facts3) (lv : Array Bool) : List Nat :=
  (List.range F3.base.n).filter fun b =>
    geta lv b && (F3.cell3 b).schema == .verdict && (F3.base.cell b).verdictInvalid

/-- Candidate witness membership `InWmax` on indices `v, w < F3.base.n`. -/
def inWmaxB (F3 : Facts3) (lv : Array Bool) (v w : Nat) : Bool :=
  geta lv w && (F3.cell3 w).attests.contains v &&
    match (F3.cell3 v).schema with
    | .contract | .decision =>
        let cw := F3.cell3 w
        cw.schema == .verdict && (F3.base.cell w).payload == some v &&
          if !(F3.cell3 v).req then cw.witness.isNone && cw.attested
          else cw.replayed &&
            match cw.witness with
            | some c => decide (c < F3.base.n) && geta lv c && F3.replayOK.contains (c, v)
            | none => false
    | .question => (F3.cell3 w).schema == (F3.cell3 v).expectedSchema
    | _ => false

/-- `W_max` list for every cell `0 … F3.base.n - 1`. -/
def wmaxArr (F3 : Facts3) (lv : Array Bool) : Array (List Nat) :=
  tab F3.base.n fun v =>
    match (F3.cell3 v).schema with
    | .contract | .decision | .question => (List.range F3.base.n).filter (inWmaxB F3 lv v)
    | _ => []

/-- Whether key `k` on witness `w` for cell `v` is withdrawn by a live INVALID verdict. -/
def withdrawnB (F3 : Facts3) (invV : List Nat) (endArr : Array (List Nat)) (v w k : Nat) : Bool :=
  invV.any fun b =>
    let cb := F3.base.cell b
    let c3b := F3.cell3 b
    let c3w := F3.cell3 w
    (cb.payload == some v || (c3w.witness.isSome && c3b.witness == c3w.witness)) &&
      c3b.verifier == c3w.verifier && (geta endArr b).contains k

/-- Keys that count through witness `w` for cell `v`. -/
def cntList (F3 : Facts3) (invV : List Nat) (endArr : Array (List Nat)) (v w : Nat) : List Nat :=
  let ks := geta endArr w
  match (F3.cell3 v).schema with
  | .contract | .decision => ks.filter fun k => !withdrawnB F3 invV endArr v w k
  | _ => ks

/-- Precomputed `(w, cntList v w)` pairs for every cell `0 … F3.base.n - 1`. -/
def wmaxCntArr (F3 : Facts3) (invV : List Nat) (endArr : Array (List Nat)) (wm : Array (List Nat)) :
    Array (List (Nat × List Nat)) :=
  tab F3.base.n fun v => (geta wm v).map fun w => (w, cntList F3 invV endArr v w)

/-- Does `ProjMet` hold for cell `v`? -/
def projMetB (F3 : Facts3) (endArr : Array (List Nat)) (v : Nat) : Bool :=
  match (F3.cell3 v).customPol with
  | some p => quorumP3 F3.pols (geta endArr v) p
  | none => false

/-- `Settled(v)` decision procedure matching `Pass3.Settled`. -/
def settledB (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat)))
    (v : Nat) : Bool :=
  geta lv v &&
    match (F3.cell3 v).schema with
    | .metaSchema | .scope => (F3.base.cell v).authorized
    | .projection => projMetB F3 endArr v
    | .contract | .decision | .question =>
        let keys := (geta wmc v).flatMap Prod.snd
        quorumP3 F3.pols keys (evalPol3 F3 v)
    | _ => true

def settledArr (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat))) :
    Array Bool :=
  tab F3.base.n (settledB F3 lv endArr wmc)

def provisionalArr (F3 : Facts3) (lv setArr : Array Bool) : Array Bool :=
  tab F3.base.n fun v => geta lv v && !(geta setArr v)

/-- One cell step of `GΦ` over current Grounded candidate array `G`. -/
def gStep (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat)))
    (G : Array Bool) (v : Nat) : Bool :=
  geta lv v && (F3.base.cell v).relies.all (fun d => geta G d) &&
    match (F3.cell3 v).schema with
    | .metaSchema | .scope => (F3.base.cell v).authorized
    | .projection => projMetB F3 endArr v
    | .contract | .decision | .question =>
        let keys := ((geta wmc v).filter fun p => geta G p.1).flatMap Prod.snd
        quorumP3 F3.pols keys (evalPol3 F3 v)
    | _ => true

def gRound (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat)))
    (G : Array Bool) : Array Bool :=
  tab F3.base.n (gStep F3 lv endArr wmc G)

/-- Logical `Grounded` (`N` rounds from empty set, matching `grounded_iter`). -/
def groundedOf (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat))) :
    Array Bool :=
  Nat.repeat (gRound F3 lv endArr wmc) F3.base.n (tab F3.base.n fun _ => false)

/-- Compiled `Grounded` stopping at fixed point (`repeatFix_eq`). -/
def groundedOfFast (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat))) :
    Array Bool :=
  repeatFix (gRound F3 lv endArr wmc) F3.base.n (tab F3.base.n fun _ => false)

@[csimp] theorem groundedOf_eq_fast : @groundedOf = @groundedOfFast := by
  funext F3 lv endArr wmc
  simp [groundedOf, groundedOfFast, repeatFix_eq]

/-- Standalone `Settled`, `Provisional`, and `Grounded` arrays for `ExecPass3Proof`. -/
def settledExec (F3 : Facts3) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  settledArr F3 lv endArr wmc

def provisionalExec (F3 : Facts3) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  provisionalArr F3 lv (settledExec F3)

def groundedExec (F3 : Facts3) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  groundedOf F3 lv endArr wmc

/-- Combined status word per cell (`0..6`: Passes 1–2 `statusByte`, `7`: Settled, `8`: Provisional, `9`: Grounded). -/
def statuses3 (F3 : Facts3) : List Nat :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  let setArr := settledArr F3 lv endArr wmc
  let provArr := provisionalArr F3 lv setArr
  let grdArr := groundedOf F3 lv endArr wmc
  (List.range F3.base.n).map fun v =>
    statusByte P st v +
      (if geta setArr v then 128 else 0) +
      (if geta provArr v then 256 else 0) +
      (if geta grdArr v then 512 else 0)

end Vars1.Exec
