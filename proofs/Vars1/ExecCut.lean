import Vars1.ExecPass3
import Vars1.Cut

/-!
# Executable Cut/Gain Power oracle (`vars1exec` `"CT"` mode)

Computes §4.2 coalition attacks (§4.1 latch 3, fresh commits and waiting unlatched edges) and the
strongest blow (`GroundedCut`) / strongest gain (`GroundedGain`) least fixed points over `Facts3` +
`CutMeta`, plus minimal effective coalition enumeration (`minCoalitions`), matching
`GitVarsRepo.power`'s `grounded` row (`vars1.py`).

`ExecCutProof.lean` proves `groundedCutExec` and `groundedGainExec` equal to `Cut.lean`'s
`GroundedCut` and `GroundedGain`, composes them with `grounded_keeps_of_no_cut` and
`grounded_needs_gain`, and proves `minCoalitions` sound, minimal, and complete.
-/

namespace Vars1.Exec

open Vars1

/-- Per-target metadata beyond `Facts3` needed for coalition reachability and enumeration. -/
structure CutMeta where
  target : Nat
  admPol : Nat
  accPol : Nat
  roster : List Nat
  ownerPol : Nat → Bool
  initEnd : Nat → List Nat

/-- Keys listed in policy `p` (empty if `p` is out of bounds). -/
def polKeys (pols : Array PolF) (p : Nat) : List Nat :=
  match pols[p]? with
  | some pol => pol.keys
  | none => []

/-- The policy governing edges into cell `u` (§4.1 `Pol_i(u)`). -/
def cellPolIdx (F3 : Facts3) (M : CutMeta) (u : Nat) : Nat :=
  match (F3.cell3 u).schema with
  | .scope => M.admPol
  | .acceptance => M.accPol
  | .contract | .decision =>
      if M.ownerPol u then M.admPol else (F3.cell3 u).customPol.getD M.admPol
  | .question => (F3.cell3 u).customPol.getD M.admPol
  | _ => M.admPol

/-- Whether `AuthorCanEvict(u)` holds for cell `u` (§4.1). -/
def authorCanEvict (F3 : Facts3) (M : CutMeta) (u : Nat) : Bool :=
  match (F3.cell3 u).schema with
  | .scope | .acceptance => false
  | .contract | .decision => !(M.ownerPol u)
  | _ => true

/-- Does `cKeys` latch edge `(?, u, kind)` under the governing roster? (§4.1 latch 3). -/
def latchesB (F3 : Facts3) (M : CutMeta) (cKeys : List Nat) (u : Nat) (kind : Kind) : Bool :=
  let rosterKeys := polKeys F3.pols (if (F3.cell3 u).schema == .acceptance then M.accPol else M.admPol)
  let onRoster := cKeys.filter fun k => rosterKeys.contains k
  quorumP3 F3.pols onRoster (cellPolIdx F3 M u) ||
    (kind != .invalidates && authorCanEvict F3 M u && onRoster.any (M.initEnd u).contains)

/-- Keys that currently seal cell `w` under the governing tip scope (`F3.scopeTip`). -/
def backersOn (F3 : Facts3) (sealsByTarget : Array (List SealF)) (w : Nat) : List Nat :=
  ((geta sealsByTarget w).filter fun s => s.ctx == F3.scopeTip).map (·.key)

/-- Record an unlatched edge `w -> e.dst` if `w`'s target lies within `[0, n)`. -/
def addWaitEdge (a : Array (List (Nat × Kind))) (w : Nat) (kind : Kind) (e : Edge) :
    Array (List (Nat × Kind)) :=
  if !e.auth && e.dst < a.size then
    a.set! e.dst ((w, kind) :: a.getD e.dst [])
  else a

def waitEdgesOnGo (F3 : Facts3) (P : Array S1) :
    List Nat → Array (List (Nat × Kind)) → Array (List (Nat × Kind))
  | [], a => a
  | w :: ws, a =>
      let cw := F3.base.cell w
      let a' :=
        if !(geta P w).inv then
          let a1 := cw.sup.foldl (fun acc e => addWaitEdge acc w .supersedes e) a
          let a2 := cw.ret.foldl (fun acc e => addWaitEdge acc w .retires e) a1
          if !cw.isVerdict || cw.verdictInvalid then
            cw.inv.foldl (fun acc e => addWaitEdge acc w .invalidates e) a2
          else a2
        else a
      waitEdgesOnGo F3 P ws a'

/-- Bucket every waiting (unlatched, effective-source) kill edge by its target cell `u`. -/
def waitEdgesOn (F3 : Facts3) (P : Array S1) : Array (List (Nat × Kind)) :=
  waitEdgesOnGo F3 P (List.range F3.base.n) (Array.replicate F3.base.n [])

/-- Can coalition `co` attack cell `u` by a fresh cell (§3 check 3) or by sealing a waiting edge? A fresh cell needs a
seal of an admission key, except an acceptance cell, which the acceptance keys file: so on an acceptance cell they need
nobody else. -/
def canAttackB (F3 : Facts3) (M : CutMeta) (sealsByTarget : Array (List SealF))
    (waitArr : Array (List (Nat × Kind))) (co : List Nat) (u : Nat) : Bool :=
  if (F3.cell3 u).schema == .scope then false
  else
    let admKeys := polKeys F3.pols M.admPol
    let fresh := ((F3.cell3 u).schema == .acceptance || co.any (fun k => admKeys.contains k)) &&
      (latchesB F3 M co u .invalidates || latchesB F3 M co u .retires || latchesB F3 M co u .supersedes)
    let waiting := (geta waitArr u).any fun p =>
      latchesB F3 M (co ++ backersOn F3 sealsByTarget p.1) u p.2
    fresh || waiting

/-- One round step of `GroundedCut` over candidate array `G`. -/
def cutStep (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (stay : Array Bool) (co : List Nat)
    (G : Array Bool) (v : Nat) : Bool :=
  geta lv v && geta stay v && (F3.base.cell v).relies.all (fun d => geta G d) &&
    match (F3.cell3 v).schema with
    | .metaSchema | .scope => (F3.base.cell v).authorized && geta stay v
    | .projection => projMetB F3 endArr v
    | .contract | .decision | .question =>
        let keys := ((geta wmc v).filter fun p => geta stay p.1 && geta G p.1).flatMap
          (fun p => p.2.filter fun k => !(co.contains k))
        quorumP3 F3.pols keys (evalPol3 F3 v)
    | _ => true

def cutRound (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (stay : Array Bool) (co : List Nat)
    (G : Array Bool) : Array Bool :=
  tab F3.base.n (cutStep F3 lv endArr wmc stay co G)

/-- Logical `GroundedCut` (`N` rounds from empty set). -/
def groundedCutOf (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (stay : Array Bool) (co : List Nat) : Array Bool :=
  Nat.repeat (cutRound F3 lv endArr wmc stay co) F3.base.n (tab F3.base.n fun _ => false)

/-- Compiled `GroundedCut` stopping early at the first unchanged round (`repeatFix_eq`). -/
def groundedCutOfFast (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (stay : Array Bool) (co : List Nat) : Array Bool :=
  repeatFix (cutRound F3 lv endArr wmc stay co) F3.base.n (tab F3.base.n fun _ => false)

@[csimp] theorem groundedCutOf_eq_fast : @groundedCutOf = @groundedCutOfFast := by
  funext F3 lv endArr wmc stay co
  simp [groundedCutOf, groundedCutOfFast, repeatFix_eq]

/-- One round step of `GainΦ` (`GroundedGain`) over candidate array `G`. -/
def gainStep (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (co : List Nat)
    (G : Array Bool) (v : Nat) : Bool :=
  geta lv v && (F3.base.cell v).relies.all (fun d => geta G d) &&
    match (F3.cell3 v).schema with
    | .metaSchema | .scope => (F3.base.cell v).authorized
    | .projection => projMetB F3 endArr v
    | .contract | .decision | .question =>
        let witKeys := ((geta wmc v).filter fun p => geta G p.1).flatMap Prod.snd
        quorumP3 F3.pols (co ++ witKeys) (evalPol3 F3 v)
    | _ => true

def gainRound (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (co : List Nat) (G : Array Bool) : Array Bool :=
  tab F3.base.n (gainStep F3 lv endArr wmc co G)

/-- Logical `GroundedGain` (`N` rounds from empty set). -/
def groundedGainOf (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (co : List Nat) : Array Bool :=
  Nat.repeat (gainRound F3 lv endArr wmc co) F3.base.n (tab F3.base.n fun _ => false)

/-- Compiled `GroundedGain` stopping early at the first unchanged round (`repeatFix_eq`). -/
def groundedGainOfFast (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (co : List Nat) : Array Bool :=
  repeatFix (gainRound F3 lv endArr wmc co) F3.base.n (tab F3.base.n fun _ => false)

@[csimp] theorem groundedGainOf_eq_fast : @groundedGainOf = @groundedGainOfFast := by
  funext F3 lv endArr wmc co
  simp [groundedGainOf, groundedGainOfFast, repeatFix_eq]

/-- Standalone `GroundedCut` for `ExecCutProof`. -/
def groundedCutExec (F3 : Facts3) (stay : Array Bool) (co : List Nat) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  groundedCutOf F3 lv endArr wmc stay co

/-- Standalone `GroundedGain` for `ExecCutProof`. -/
def groundedGainExec (F3 : Facts3) (co : List Nat) : Array Bool :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  groundedGainOf F3 lv endArr wmc co

/-- All `k`-element combinations of `xs`, preserving relative order. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

/-- Inclusion test `a ⊆ b` on lists of key indices. -/
def subList (a b : List Nat) : Bool :=
  a.all fun x => b.contains x

/-- Enumerate minimal coalitions of sizes `1 … sz` satisfying `eff`. -/
def minCoalitionsUp (roster : List Nat) (eff : List Nat → Bool) : Nat → List (List Nat)
  | 0 => []
  | sz + 1 =>
      let prev := minCoalitionsUp roster eff sz
      let add := (choose (sz + 1) roster).filter fun co =>
        !(prev.any fun f => subList f co) && eff co
      prev ++ add

/-- All inclusion-minimal non-empty sublists of `roster` satisfying `eff`. -/
def minCoalitions (roster : List Nat) (eff : List Nat → Bool) : List (List Nat) :=
  minCoalitionsUp roster eff roster.length

/-- Full `grounded` row oracle (`(grounded_now, lose_minimal, gain_minimal)`). -/
def execPowerGrounded (F3 : Facts3) (M : CutMeta) : Bool × List (List Nat) × List (List Nat) :=
  let P := pass1 F3.base
  let st := staleOf F3.base P
  let lv := liveArr F3.base P st
  let ls := liveScopesArr F3 lv
  let sbt := sealsOn F3.base.n F3.seals
  let endArr := tab F3.base.n fun w => witnessEndorsers3 F3 sbt ls w
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  let grdNow := geta (groundedOf F3 lv endArr wmc) M.target
  let waitArr := waitEdgesOn F3 P
  let admKeys := polKeys F3.pols M.admPol
  let lose :=
    if grdNow then
      minCoalitions M.roster fun co =>
        let stay := tab F3.base.n fun u => !(canAttackB F3 M sbt waitArr co u)
        let ks := co.filter fun k => admKeys.contains k
        !(geta (groundedCutOf F3 lv endArr wmc stay ks) M.target)
    else []
  let gain :=
    if !grdNow then
      minCoalitions M.roster fun co =>
        let ks := co.filter fun k => admKeys.contains k
        geta (groundedGainOf F3 lv endArr wmc ks) M.target
    else []
  (grdNow, lose, gain)

end Vars1.Exec
