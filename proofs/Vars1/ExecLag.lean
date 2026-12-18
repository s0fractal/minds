import Vars1.ExecPass3
import Vars1.Morphism
import Vars1.Grounded

/-!
# Executable Cross-Scope Lag oracle (`vars1exec` `"LG"` mode)

Computes `vars1.py:lag` over two scopes (`here : Facts3` and `there : Facts3`):
which shared non-scope cells of `there`'s origin held by `here` differ in `stands`
(`Active ∧ ¬Stale`) or incoming latched edges, which local acceptances pin each cell
(`pinnedBy`), what local cells rest on it along `relies` (`restsHere`), and what `here`
can do (`dropAcceptance`, `invalidateSourceHere`, `accept`, `crossSeal`, `outOfReach`, or
`none`).

`ExecLagProof.lean` proves `lag_empty_when_faithful`, `lag_follow_iff`,
`lag_outOfReach_no_latch` (`Morphism.edgeCond_out_of_reach`), `lag_restsHere_iff_rests`,
`lag_restsHere_not_grounded` (`Grounded.grounded_rests`), and `lag_pinnedBy_iff_foreignRtc`.
-/

namespace Vars1.Exec

open Vars1

/-- Follow-up action recommended by `vars1.lag`. -/
inductive FollowKind where
  | dropAcceptance
  | invalidateSourceHere
  | accept
  | crossSeal
  | outOfReach
  deriving Repr, Inhabited, DecidableEq

def FollowKind.toCode : FollowKind → Nat
  | .dropAcceptance => 1
  | .invalidateSourceHere => 2
  | .accept => 3
  | .crossSeal => 4
  | .outOfReach => 5

/-- Facts bundle for cross-scope `lag` across `(here, there)`. -/
structure LagFacts where
  here : Facts3
  there : Facts3
  hereThereOrigin : Array Bool
  hereOwnerPol : Array Bool
  hereUid : Array Nat
  thereUid : Array Nat
  uidInHere : Array Bool
  shared : List (Nat × Nat)

/-- One output row of `execLag` matching one element of `vars1.lag["lag"]`. -/
structure LagRow where
  hIdx : Nat
  standsHere : Bool
  standsThere : Bool
  edgesThereOnly : List (Nat × Nat × Bool)
  edgesHereOnly : List (Nat × Nat × Bool)
  pinnedBy : List Nat
  restsHere : List Nat
  follow : Option FollowKind
  deriving Repr, Inhabited, DecidableEq

/-- Target policy index in `here.pols` for reachability under `here`'s admission roster
(`vars1.lag:reachable`, falling back to `adm` when `ownerPol` is set or no own policy applies). -/
def lagTargetPol (L : LagFacts) (v : Nat) : Nat :=
  let admPol := (L.here.cell3 L.here.scopeTip).pol0
  match (L.here.cell3 v).schema with
  | .contract | .decision =>
      if geta L.hereOwnerPol v then admPol else (L.here.cell3 v).customPol.getD admPol
  | .question => (L.here.cell3 v).customPol.getD admPol
  | _ => admPol

/-- Can `here`'s admission roster meet `lagTargetPol L v`? -/
def lagReachable (L : LagFacts) (v : Nat) : Bool :=
  let admPol := (L.here.cell3 L.here.scopeTip).pol0
  let admKeys := (L.here.pols[admPol]?.map (·.keys)).getD []
  quorumP3 L.here.pols admKeys (lagTargetPol L v)

/-- Initial foreign-origin payload singleton for live acceptance `acc`. -/
def pinInit (L : LagFacts) (acc : Nat) : Array Bool :=
  tab L.here.base.n fun u =>
    geta L.hereThereOrigin u && (L.here.base.cell acc).payload == some u

/-- One backward step along `refs` (`parents_of`) restricted to `hereThereOrigin` cells. -/
def pinStep (L : LagFacts) (cur : Array Bool) : Array Bool :=
  let ns := List.range L.here.base.n
  tab L.here.base.n fun v =>
    geta cur v ||
      (geta L.hereThereOrigin v && ns.any fun u =>
        geta cur u && (L.here.base.cell u).refs.contains v)

/-- Logical reachability from acceptance `acc`'s payload within `scope_there`-origin cells in `here`. -/
def pinReach (L : LagFacts) (acc : Nat) : Array Bool :=
  Nat.repeat (pinStep L) L.here.base.n (pinInit L acc)

/-- Compiled reachability stopping at the first unchanged round (`repeatFix_eq`). -/
def pinReachFast (L : LagFacts) (acc : Nat) : Array Bool :=
  repeatFix (pinStep L) L.here.base.n (pinInit L acc)

@[csimp] theorem pinReach_eq_fast : @pinReach = @pinReachFast := by
  funext L acc
  simp [pinReach, pinReachFast, repeatFix_eq]

/-- Live acceptances in `here` that pin `c` (`here` indices, sorted by `hereUid`). -/
def pinnedByList (L : LagFacts) (pins : List (Nat × Array Bool)) (c : Nat) : List Nat :=
  (pins.filterMap fun (acc, arr) => if geta arr c then some acc else none).mergeSort
    (fun a b => geta L.hereUid a ≤ geta L.hereUid b)

/-- Initial direct dependants on `c` along `relies`. -/
def restInit (F : Facts) (c : Nat) : Array Bool :=
  tab F.n fun u => (F.cell u).relies.contains c

/-- One upward step along reversed `relies`. -/
def restStep (F : Facts) (cur : Array Bool) : Array Bool :=
  tab F.n fun u =>
    geta cur u || (F.cell u).relies.any fun d => geta cur d

/-- Strict reverse transitive closure of `relies` from `c` (`vars1.lag`'s `rest`). -/
def restsArr (F : Facts) (c : Nat) : Array Bool :=
  Nat.repeat (restStep F) F.n (restInit F c)

/-- Compiled `restsArr` stopping at the first unchanged round. -/
def restsArrFast (F : Facts) (c : Nat) : Array Bool :=
  repeatFix (restStep F) F.n (restInit F c)

@[csimp] theorem restsArr_eq_fast : @restsArr = @restsArrFast := by
  funext F c
  simp [restsArr, restsArrFast, repeatFix_eq]

/-- Cells of `here` resting on `c` along `relies` (`here` indices). -/
def restsHereList (L : LagFacts) (c : Nat) : List Nat :=
  let arr := restsArr L.here.base c
  ((List.range L.here.base.n).filter fun u => geta arr u).mergeSort
    (fun a b => geta L.hereUid a ≤ geta L.hereUid b)

/-- Incoming latched edges `(uid, kind)` into `target` (`0=invalidates, 1=retires, 2=supersedes`),
sorted by `(uid, kind)` and deduplicated. -/
def edgesInto (F : Facts) (uids : Array Nat) (target : Nat) : List (Nat × Nat) :=
  let raw := (List.range F.n).flatMap fun w =>
    let c := F.cell w
    let u := geta uids w
    let inv := if authIn c.inv target then [(u, 0)] else []
    let ret := if authIn c.ret target then [(u, 1)] else []
    let sup := if authIn c.sup target then [(u, 2)] else []
    inv ++ ret ++ sup
  (raw.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))).eraseDups

/-- Target indices of unlatched `supersedes` edges outgoing from `hIdx` in `here`. -/
def lagWaiting (L : LagFacts) (hIdx : Nat) : List Nat :=
  ((L.here.base.cell hIdx).sup.filter fun e => !e.auth).map (·.dst)

/-- Follow-up action recommended by `vars1.lag` when `(here, there)` disagree on `hIdx`. -/
def lagFollow (L : LagFacts) (accH : Array Bool) (hIdx : Nat)
    (standsH standsT : Bool) (onlyA : List (Nat × Nat)) : Option FollowKind :=
  if standsH && !standsT then
    some .dropAcceptance
  else if standsT && !standsH then
    let waiting := lagWaiting L hIdx
    if !onlyA.isEmpty then some .invalidateSourceHere
    else if !(geta accH hIdx) then some .accept
    else if !waiting.isEmpty then
      some (if waiting.all (lagReachable L) then .crossSeal else .outOfReach)
    else none
  else none

/-- Full executable `vars1.lag` diff computation across `L.shared`. -/
def execLag (L : LagFacts) : List LagRow :=
  let p1H := pass1 L.here.base
  let lvH := liveArr L.here.base p1H (staleOf L.here.base p1H)
  let accH := tab L.here.base.n fun v => (geta p1H v).acc
  let p1T := pass1 L.there.base
  let lvT := liveArr L.there.base p1T (staleOf L.there.base p1T)
  let liveAccs := (List.range L.here.base.n).filter fun a =>
    (L.here.cell3 a).schema == .acceptance && geta lvH a
  let pins := liveAccs.map fun a => (a, pinReach L a)
  L.shared.filterMap fun (hIdx, tIdx) =>
    let standsH := geta lvH hIdx
    let standsT := geta lvT tIdx
    let edgesA := edgesInto L.here.base L.hereUid hIdx
    let edgesB := edgesInto L.there.base L.thereUid tIdx
    let onlyB := edgesB.filter fun e => !edgesA.contains e
    let onlyA := edgesA.filter fun e => !edgesB.contains e
    if standsH == standsT && onlyA.isEmpty && onlyB.isEmpty then none
    else
      some {
        hIdx
        standsHere := standsH
        standsThere := standsT
        edgesThereOnly := onlyB.map fun e => (e.1, e.2, geta L.uidInHere e.1)
        edgesHereOnly := onlyA.map fun e => (e.1, e.2, geta L.uidInHere e.1)
        pinnedBy := pinnedByList L pins hIdx
        restsHere := restsHereList L hIdx
        follow := lagFollow L accH hIdx standsH standsT onlyA
      }

end Vars1.Exec
