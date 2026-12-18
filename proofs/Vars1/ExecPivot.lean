import Vars1.ExecPass3
import Vars1.Pivot

/-!
# Executable Pivot / Next-Act oracle (`vars1exec` `"PV"` mode)

Computes the Pass 3 (`Settled`) and `Grounded` status flips caused by a single roster act (`attest`,
`withdraw`, `witness`, `cosign`, `other`) over `Facts3` without calling the gate, matching
`tools/minds_chain.py:NextTip.predict`.

`ExecPivotProof.lean` connects `pivotSettledExec` and `pivotGroundedExec` to `Vars1/Pivot.lean`
(`decisive_endorser_iff`, `decisive_withdrawal_iff`, `grounded_mono`, `decisive_cascade_grounded`).
-/

namespace Vars1.Exec

open Vars1

/-- Single non-edge-latching roster act evaluated by `NextTip.predict`. -/
inductive PivotAct where
  | attest (key : Nat) (target : Nat)
  | withdraw (key : Nat) (target : Nat) (vid : Nat)
  | witness (key : Nat) (target : Nat)
  | cosign (key : Nat) (target : Nat)
  | other (key : Nat) (target : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- Whether `act` requires committing a new verdict under §3 check 3 and `key` is not in the tip admission roster. -/
def pivotRefused (F3 : Facts3) (act : PivotAct) : Bool :=
  let admKeys := (F3.pols[(F3.cell3 F3.scopeTip).pol0]?.map (·.keys)).getD []
  match act with
  | .attest k _ | .withdraw k _ _ => !(admKeys.contains k)
  | .witness _ _ | .cosign _ _ | .other _ _ => false

/-- Does INVALID verdict `b` withdraw endorsements on `d` through witness `w` (`§4.2 Pass 3`, `NextTip.withdraws`)? -/
def withdrawsEdge (F3 : Facts3) (b d w : Nat) : Bool :=
  let cb := F3.base.cell b
  let c3b := F3.cell3 b
  let c3w := F3.cell3 w
  let c3d := F3.cell3 d
  (c3d.schema == .contract || c3d.schema == .decision) &&
    c3b.verifier == c3w.verifier &&
    (cb.payload == some d || (c3w.witness.isSome && c3b.witness == c3w.witness))

/-- Updated endorser table after `act` (only `.witness` on a projection adds `k`). -/
def endAfter (F3 : Facts3) (endArr : Array (List Nat)) (act : PivotAct) : Array (List Nat) :=
  match act with
  | .witness k target =>
      tab F3.base.n fun v =>
        if v == target && (F3.cell3 target).schema == .projection then k :: geta endArr v
        else geta endArr v
  | _ => endArr

/-- Hypothetical ATTESTED verdict key contributed directly on `v` by `.attest k target`. -/
def extraAttestKey (F3 : Facts3) (act : PivotAct) (v : Nat) : List Nat :=
  match act with
  | .attest k target =>
      if v == target && ((F3.cell3 target).schema == .contract || (F3.cell3 target).schema == .decision) then
        [k]
      else []
  | _ => []

/-- Updated `(witness, countedKeys)` table after `act` (`withdraw` removes `k` for `vid`; `cosign` adds `k` on counted
witnesses where not withdrawn and removes `k` where an INVALID verdict withdraws it). -/
def wmcAfter (F3 : Facts3) (lv : Array Bool) (invV : List Nat) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (act : PivotAct) : Array (List (Nat × List Nat)) :=
  match act with
  | .withdraw k target vid =>
      tab F3.base.n fun v =>
        if v == target then
          (geta wmc v).map fun p =>
            (p.1, if (F3.cell3 p.1).verifier == vid then p.2.filter (· != k) else p.2)
        else geta wmc v
  | .cosign k target =>
      tab F3.base.n fun d =>
        let cur := geta wmc d
        let step1 :=
          if cur.any (fun p => p.1 == target) &&
              ((F3.cell3 d).schema == .question || !withdrawnB F3 invV endArr d target k) then
            cur.map fun p => (p.1, if p.1 == target then k :: p.2 else p.2)
          else cur
        if (F3.cell3 target).schema == .verdict && (F3.base.cell target).verdictInvalid && geta lv target then
          step1.map fun p =>
            (p.1, if withdrawsEdge F3 target d p.1 then p.2.filter (· != k) else p.2)
        else step1
  | _ => wmc

/-- Post-act `Settled` predicate for cell `v`. -/
def pivotSettledB (F3 : Facts3) (lv : Array Bool) (endArr' : Array (List Nat))
    (wmc' : Array (List (Nat × List Nat))) (extra : Nat → List Nat) (v : Nat) : Bool :=
  geta lv v &&
    match (F3.cell3 v).schema with
    | .metaSchema | .scope => (F3.base.cell v).authorized
    | .projection => projMetB F3 endArr' v
    | .contract | .decision | .question =>
        let keys := extra v ++ (geta wmc' v).flatMap Prod.snd
        quorumP3 F3.pols keys (evalPol3 F3 v)
    | _ => true

def pivotSettledArr (F3 : Facts3) (lv : Array Bool) (endArr' : Array (List Nat))
    (wmc' : Array (List (Nat × List Nat))) (extra : Nat → List Nat) : Array Bool :=
  tab F3.base.n (pivotSettledB F3 lv endArr' wmc' extra)

/-- One round step of post-act `Grounded` over candidate array `G`. -/
def pivotGStep (F3 : Facts3) (lv : Array Bool) (endArr' : Array (List Nat))
    (wmc' : Array (List (Nat × List Nat))) (extra : Nat → List Nat) (G : Array Bool) (v : Nat) : Bool :=
  geta lv v && (F3.base.cell v).relies.all (fun d => geta G d) &&
    match (F3.cell3 v).schema with
    | .metaSchema | .scope => (F3.base.cell v).authorized
    | .projection => projMetB F3 endArr' v
    | .contract | .decision | .question =>
        let keys := extra v ++ ((geta wmc' v).filter fun p => geta G p.1).flatMap Prod.snd
        quorumP3 F3.pols keys (evalPol3 F3 v)
    | _ => true

def pivotGRound (F3 : Facts3) (lv : Array Bool) (endArr' : Array (List Nat))
    (wmc' : Array (List (Nat × List Nat))) (extra : Nat → List Nat) (G : Array Bool) : Array Bool :=
  tab F3.base.n (pivotGStep F3 lv endArr' wmc' extra G)

/-- Logical post-act `Grounded` (`N` rounds from empty set). -/
def pivotGroundedOf (F3 : Facts3) (lv : Array Bool) (endArr' : Array (List Nat))
    (wmc' : Array (List (Nat × List Nat))) (extra : Nat → List Nat) : Array Bool :=
  Nat.repeat (pivotGRound F3 lv endArr' wmc' extra) F3.base.n (tab F3.base.n fun _ => false)

/-- Compiled post-act `Grounded` stopping early at the first unchanged round (`repeatFix_eq`). -/
def pivotGroundedOfFast (F3 : Facts3) (lv : Array Bool) (endArr' : Array (List Nat))
    (wmc' : Array (List (Nat × List Nat))) (extra : Nat → List Nat) : Array Bool :=
  repeatFix (pivotGRound F3 lv endArr' wmc' extra) F3.base.n (tab F3.base.n fun _ => false)

@[csimp] theorem pivotGroundedOf_eq_fast : @pivotGroundedOf = @pivotGroundedOfFast := by
  funext F3 lv endArr' wmc' extra
  simp [pivotGroundedOf, pivotGroundedOfFast, repeatFix_eq]

/-- Standalone post-act `Settled` array for `ExecPivotProof`. -/
def pivotSettledExec (F3 : Facts3) (act : PivotAct) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  pivotSettledArr F3 lv (endAfter F3 endArr act) (wmcAfter F3 lv invV endArr wmc act) (extraAttestKey F3 act)

/-- Standalone post-act `Grounded` array for `ExecPivotProof`. -/
def pivotGroundedExec (F3 : Facts3) (act : PivotAct) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  pivotGroundedOf F3 lv (endAfter F3 endArr act) (wmcAfter F3 lv invV endArr wmc act) (extraAttestKey F3 act)

/-- Batch oracle (`vars1exec` `"PV"`): compute base tables once, then return `(refused, flips)` per act. -/
def execPivotBatch (F3 : Facts3) (acts : List PivotAct) :
    List (Bool × List (Nat × Bool × Bool × Bool × Bool)) :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  let setBefore := settledArr F3 lv endArr wmc
  let grdBefore := groundedOf F3 lv endArr wmc
  let idxs := List.range F3.base.n
  acts.map fun act =>
    if pivotRefused F3 act then (true, [])
    else
      let extra := extraAttestKey F3 act
      let endArr' := endAfter F3 endArr act
      let wmc' := wmcAfter F3 lv invV endArr wmc act
      let setAfter := pivotSettledArr F3 lv endArr' wmc' extra
      let grdAfter := pivotGroundedOf F3 lv endArr' wmc' extra
      let flips := idxs.filterMap fun v =>
        let s0 := geta setBefore v
        let s1 := geta setAfter v
        let g0 := geta grdBefore v
        let g1 := geta grdAfter v
        if s0 != s1 || g0 != g1 then some (v, s0, s1, g0, g1) else none
      (false, flips)

end Vars1.Exec
