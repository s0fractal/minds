import Vars1.ExecLag
import Vars1.ExecPass3Proof
import Vars1.MorphismPass3

/-!
# Soundness and cross-scope theorems for `ExecLag` (`vars1exec` `"LG"` mode)

Connects `execLag` (`Vars1/ExecLag.lean`) to `Vars1/Morphism.lean` and `Vars1/Grounded.lean`:

* `lag_empty_when_faithful` — when `stands` and incoming latched edges agree across `L.shared`,
  `execLag L = []`.
* `lag_follow_iff` — exact classification of all five `FollowKind` recommendations and `none`.
* `lag_outOfReach_no_latch` — when `lagReachable L u = false`, no commit sealed by `here`'s
  admission roster can latch any edge into `u` (`Morphism.edgeCond_out_of_reach`).
* `lag_restsHere_iff_rests` — `restsArr` computes the exact strict reverse `relies` closure
  (`StrictRests`), linking to `Grounded.Rests`.
* `lag_restsHere_not_grounded` — if shared cell `c` is not live in `here`, every cell in
  `restsArr` of `c` is not `Grounded` in `here` (`Grounded.grounded_rests`).
* `lag_pinnedBy_iff_foreignRtc` — `pinReach L acc` computes exact reachability from `acc`'s
  payload along `refs` within `hereThereOrigin` cells (`ForeignReach`).
-/

set_option linter.unusedSectionVars false

namespace Vars1.Exec

open Vars1

/-! ## Empty diff & follow classification -/

theorem filter_not_self_eq_nil {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    (xs.filter fun e => !xs.contains e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp [hx]

/-- When `here` and `there` agree on `stands` and incoming latched edges for every cell in
`L.shared`, `execLag L = []`. -/
theorem lag_empty_when_faithful (L : LagFacts)
    (hFaith : ∀ p ∈ L.shared,
      let p1H := pass1 L.here.base
      let lvH := liveArr L.here.base p1H (staleOf L.here.base p1H)
      let p1T := pass1 L.there.base
      let lvT := liveArr L.there.base p1T (staleOf L.there.base p1T)
      geta lvH p.1 = geta lvT p.2 ∧
      edgesInto L.here.base L.hereUid p.1 = edgesInto L.there.base L.thereUid p.2) :
    execLag L = [] := by
  unfold execLag
  rw [List.filterMap_eq_nil_iff]
  intro ⟨hIdx, tIdx⟩ hp
  obtain ⟨hst, hed⟩ := hFaith (hIdx, tIdx) hp
  simp only [hst, beq_self_eq_true, hed, filter_not_self_eq_nil,
    List.isEmpty_nil, Bool.and_self, ↓reduceIte]

/-- Exact characterization of each `FollowKind` recommendation in `lagFollow`. -/
theorem lag_follow_iff (L : LagFacts) (accH : Array Bool) (hIdx : Nat)
    (standsH standsT : Bool) (onlyA : List (Nat × Nat)) :
    (lagFollow L accH hIdx standsH standsT onlyA = some .dropAcceptance ↔
      standsH = true ∧ standsT = false) ∧
    (lagFollow L accH hIdx standsH standsT onlyA = some .invalidateSourceHere ↔
      standsT = true ∧ standsH = false ∧ onlyA ≠ []) ∧
    (lagFollow L accH hIdx standsH standsT onlyA = some .accept ↔
      standsT = true ∧ standsH = false ∧ onlyA = [] ∧ geta accH hIdx = false) ∧
    (lagFollow L accH hIdx standsH standsT onlyA = some .crossSeal ↔
      standsT = true ∧ standsH = false ∧ onlyA = [] ∧ geta accH hIdx = true ∧
      lagWaiting L hIdx ≠ [] ∧ (lagWaiting L hIdx).all (lagReachable L) = true) ∧
    (lagFollow L accH hIdx standsH standsT onlyA = some .outOfReach ↔
      standsT = true ∧ standsH = false ∧ onlyA = [] ∧ geta accH hIdx = true ∧
      lagWaiting L hIdx ≠ [] ∧ (lagWaiting L hIdx).all (lagReachable L) = false) := by
  cases standsH <;> cases standsT <;> cases onlyA <;> cases ha : geta accH hIdx <;>
    cases hw : lagWaiting L hIdx with
  | nil => all_goals simp [lagFollow, ha, hw]
  | cons w ws => all_goals cases hr : ((w :: ws).all (lagReachable L)) <;> simp [lagFollow, ha, hw, hr]

/-! ## Out-of-reach connection to `Morphism.edgeCond_out_of_reach` -/

/-- When `lagReachable L u = false` on a foreign cell `u`, no commit sealed by `here`'s admission
roster can latch any edge into `u` (`Morphism.edgeCond_out_of_reach`). -/
theorem lag_outOfReach_no_latch (L : LagFacts) (W : World (Fin L.here.base.n) Nat Nat)
    (cm : Commit (Fin L.here.base.n) Nat) (S w u : Fin L.here.base.n)
    (k : Kind) (init : Fin L.here.base.n → List Nat)
    (hf : (W.info u).isLocal = false)
    (hreach : lagReachable L u.val = false)
    (hmem : ∀ e, W.member (roster W S u) e = true →
      e ∈ ((L.here.pols[(L.here.cell3 L.here.scopeTip).pol0]?.map (·.keys)).getD []))
    (hqeq : ∀ E, W.quorum E (pol W S u).1 = quorumP3 L.here.pols E (lagTargetPol L u.val)) :
    edgeCond W cm S w u k init = false := by
  refine edgeCond_out_of_reach W cm S w u k init hf ?_
  intro E hE
  rw [hqeq E]
  have hFalse : quorumP3 L.here.pols
      ((L.here.pols[(L.here.cell3 L.here.scopeTip).pol0]?.map (·.keys)).getD [])
      (lagTargetPol L u.val) = false := hreach
  cases hqt : quorumP3 L.here.pols E (lagTargetPol L u.val)
  · rfl
  · exfalso
    have hle : quorumP3 L.here.pols
        ((L.here.pols[(L.here.cell3 L.here.scopeTip).pol0]?.map (·.keys)).getD [])
        (lagTargetPol L u.val) = true := by
      unfold quorumP3 at hqt ⊢
      cases hp : L.here.pols[lagTargetPol L u.val]? with
      | none => simp [hp] at hqt
      | some pol =>
          simp only [hp, decide_eq_true_eq] at hqt ⊢
          have hfl := filter_length_le (fun x => E.contains x)
            (fun x => ((L.here.pols[(L.here.cell3 L.here.scopeTip).pol0]?.map (·.keys)).getD []).contains x)
            (fun x hx => by
              rw [List.contains_iff_mem] at hx ⊢
              exact hmem x (hE x hx))
            pol.keys.eraseDups
          exact Nat.le_trans hqt hfl
    rw [hle] at hFalse
    exact Bool.noConfusion hFalse

/-! ## Exact `restsHere` characterization & Grounded propagation -/

/-- Strict non-empty reverse `relies` reachability (`u` rests transitively on `c`). -/
inductive StrictRests (F : Facts) : Nat → Nat → Prop where
  | direct {u c : Nat} : u < F.n → c ∈ (F.cell u).relies → StrictRests F u c
  | step {u d c : Nat} : u < F.n → d ∈ (F.cell u).relies → StrictRests F d c → StrictRests F u c

theorem restStep_mono (F : Facts) {cur : Array Bool} {u : Nat} (hu : u < F.n)
    (h : geta cur u = true) : geta (restStep F cur) u = true := by
  simp [restStep, geta_tab _ _ hu, h]

theorem restRepeat_mono (F : Facts) {init : Array Bool} {u : Nat} (hu : u < F.n) :
    ∀ k, geta init u = true → geta (Nat.repeat (restStep F) k init) u = true
  | 0, h => h
  | k + 1, h => by
      simp only [Nat.repeat]
      exact restStep_mono F hu (restRepeat_mono F hu k h)

theorem strictRests_to_restRepeat (F : Facts) (hT : F.Topo) {u c : Nat}
    (hrs : StrictRests F u c) :
    ∀ k, u ≤ k → geta (Nat.repeat (restStep F) k (restInit F c)) u = true := by
  induction hrs with
  | @direct u c hu hc =>
      intro k _
      refine restRepeat_mono F hu k ?_
      simp [restInit, geta_tab _ _ hu, hc]
  | @step u d c hu hd hrs' ih =>
      intro k hk
      have hlt : d < u := hT.relies u d hd
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hprev := ih k' (by omega)
      simp only [Nat.repeat, restStep, geta_tab _ _ hu, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨d, hd, hprev⟩

theorem restRepeat_to_strictRests (F : Facts) (hT : F.Topo) {c : Nat} :
    ∀ k u, u < F.n → geta (Nat.repeat (restStep F) k (restInit F c)) u = true → StrictRests F u c
  | 0, u, hu, h => by
      simp [Nat.repeat, restInit, geta_tab _ _ hu] at h
      exact StrictRests.direct hu h
  | k + 1, u, hu, h => by
      simp only [Nat.repeat, restStep, geta_tab _ _ hu, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with h1 | ⟨d, hd, hgd⟩
      · exact restRepeat_to_strictRests F hT k u hu h1
      · have hdn : d < F.n := Nat.lt_trans (hT.relies u d hd) hu
        exact StrictRests.step hu hd (restRepeat_to_strictRests F hT k d hdn hgd)

/-- Under `Topo`, `restsArr F c` holds `u` iff `StrictRests F u c` holds. -/
theorem lag_restsHere_iff_rests (F : Facts) (hT : F.Topo) (c u : Nat) (hu : u < F.n) :
    geta (restsArr F c) u = true ↔ StrictRests F u c :=
  ⟨fun h => restRepeat_to_strictRests F hT F.n u hu h,
   fun h => strictRests_to_restRepeat F hT h F.n (Nat.le_of_lt hu)⟩

theorem strictRests_to_grounded_rests (F3 : Facts3) (hT : F3.base.Topo) :
    ∀ {u c : Nat}, StrictRests F3.base u c → ∀ (hu : u < F3.base.n) (hc : c < F3.base.n),
      Rests (world3 F3) ⟨u, hu⟩ ⟨c, hc⟩
  | _, _, .direct _ hmem, _, _ =>
      Rests.step ((mem_finList F3.base).2 hmem) (Rests.refl _)
  | u, _, @StrictRests.step _ _ d _ _ hdu hrs', hu, hc =>
      have hdn : d < F3.base.n := Nat.lt_trans (hT.relies u d hdu) hu
      Rests.step ((mem_finList F3.base).2 hdu) (strictRests_to_grounded_rests F3 hT hrs' hdn hc)

/-- If shared cell `c` is not live in `here`, then every cell `u` reported in `restsArr L.here.base c`
is not `Grounded` in `here` (`Grounded.grounded_rests` + `grounded_correct`). -/
theorem lag_restsHere_not_grounded (L : LagFacts)
    (hT : L.here.base.Topo) (hX : L.here.base.Excl) (hV : L.here.Valid)
    (c u : Fin L.here.base.n)
    (hnLive : geta (liveArr L.here.base (pass1 L.here.base) (stale L.here.base)) c.val = false)
    (hrest : geta (restsArr L.here.base c.val) u.val = true) :
    geta (groundedExec L.here) u.val = false := by
  have hrs : StrictRests L.here.base u.val c.val :=
    (lag_restsHere_iff_rests L.here.base hT c.val u.val u.isLt).1 hrest
  have hr : Rests (world3 L.here) u c :=
    strictRests_to_grounded_rests L.here hT hrs u.isLt c.isLt
  cases hg : geta (groundedExec L.here) u.val
  · rfl
  · exfalso
    have hgu := (grounded_correct hT hX hV u).1 hg
    have hsc := grounded_rests (world3 L.here) (pass3In L.here hV.scopeTip) _ _ (quorumP3_mono L.here) hr hgu
    have hlc := ((grounded_fixed (world3 L.here) (pass3In L.here hV.scopeTip) _ _ c).mpr hsc.1).1
    have hlt := (liveArr_iff hT hX hV c).2 hlc
    rw [hnLive] at hlt
    exact Bool.noConfusion hlt

/-! ## Exact `pinnedBy` foreign reference reachability -/

/-- Reachability from live acceptance `acc`'s payload along `refs` within `hereThereOrigin` cells. -/
inductive ForeignReach (L : LagFacts) (acc : Nat) : Nat → Prop where
  | base {v : Nat} :
      v < L.here.base.n → geta L.hereThereOrigin v = true →
      (L.here.base.cell acc).payload = some v → ForeignReach L acc v
  | step {u v : Nat} :
      v < L.here.base.n → geta L.hereThereOrigin v = true →
      v ∈ (L.here.base.cell u).refs → ForeignReach L acc u → ForeignReach L acc v

theorem ForeignReach.lt {L : LagFacts} {acc v : Nat} :
    ForeignReach L acc v → v < L.here.base.n
  | .base hv _ _ => hv
  | .step hv _ _ _ => hv

theorem pinStep_mono (L : LagFacts) {cur : Array Bool} {v : Nat} (hv : v < L.here.base.n)
    (h : geta cur v = true) : geta (pinStep L cur) v = true := by
  simp [pinStep, geta_tab _ _ hv, h]

theorem pinRepeat_mono (L : LagFacts) {init : Array Bool} {v : Nat} (hv : v < L.here.base.n) :
    ∀ k, geta init v = true → geta (Nat.repeat (pinStep L) k init) v = true
  | 0, h => h
  | k + 1, h => by
      simp only [Nat.repeat]
      exact pinStep_mono L hv (pinRepeat_mono L hv k h)

theorem foreignReach_to_pinRepeat (L : LagFacts) (hT : L.here.base.Topo) {acc v : Nat}
    (hfr : ForeignReach L acc v) :
    ∀ k, L.here.base.n - 1 - v ≤ k → geta (Nat.repeat (pinStep L) k (pinInit L acc)) v = true := by
  induction hfr with
  | @base v hv horg hpay =>
      intro k _
      refine pinRepeat_mono L hv k ?_
      simp [pinInit, geta_tab _ _ hv, horg, hpay]
  | @step u v hv horg hrefs hfru ih =>
      intro k hk
      have hun := hfru.lt
      have hvu : v < u := hT.refs u v hrefs
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hprev := ih k' (by omega)
      simp only [Nat.repeat, pinStep, geta_tab _ _ hv, horg, Bool.true_and, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_range]
      exact Or.inr ⟨u, hun, hprev, hrefs⟩

theorem pinRepeat_to_foreignReach (L : LagFacts) {acc : Nat} :
    ∀ k v, v < L.here.base.n →
      geta (Nat.repeat (pinStep L) k (pinInit L acc)) v = true → ForeignReach L acc v
  | 0, v, hv, h => by
      simp only [Nat.repeat, pinInit, geta_tab _ _ hv, Bool.and_eq_true, beq_iff_eq] at h
      exact ForeignReach.base hv h.1 h.2
  | k + 1, v, hv, h => by
      simp only [Nat.repeat, pinStep, geta_tab _ _ hv, Bool.or_eq_true, Bool.and_eq_true,
        List.any_eq_true, List.contains_iff_mem, List.mem_range] at h
      rcases h with h1 | ⟨horg, u, hun, hgu, hrefs⟩
      · exact pinRepeat_to_foreignReach L k v hv h1
      · exact ForeignReach.step hv horg hrefs (pinRepeat_to_foreignReach L k u hun hgu)

/-- Under `Topo`, `pinReach L acc` holds `v` iff `ForeignReach L acc v` holds. -/
theorem lag_pinnedBy_iff_foreignRtc (L : LagFacts) (hT : L.here.base.Topo) (acc v : Nat)
    (hv : v < L.here.base.n) :
    geta (pinReach L acc) v = true ↔ ForeignReach L acc v :=
  ⟨fun h => pinRepeat_to_foreignReach L L.here.base.n v hv h,
   fun h => foreignReach_to_pinRepeat L hT h L.here.base.n (by omega)⟩

end Vars1.Exec
