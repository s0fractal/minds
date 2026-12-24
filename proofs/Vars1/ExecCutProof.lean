import Vars1.ExecPass3Proof
import Vars1.ExecCut

/-!
# Soundness and completeness of `ExecCut` (`vars1exec` `"CT"` mode)

Links the array-backed Cut/Gain fixed-point evaluators (`groundedCutExec`, `groundedGainExec`) and
minimal coalition enumeration (`minCoalitions`) of `Vars1/ExecCut.lean` to the abstract model in
`Vars1/Cut.lean`:

* `groundedCut_correct` — `groundedCutExec` equals `Cut.GroundedCut`;
* `groundedGain_correct` — `groundedGainExec` equals `Cut.GroundedGain`;
* `execCut_keeps_of_no_cut`, `execGain_needs_gain` — compositions with `grounded_keeps_of_no_cut`
  and `grounded_needs_gain`;
* `canAttackB_no_scope`, `canAttackB_mono`, `groundedCutOf_anti`, `groundedGainOf_mono` —
  monotonicity of coalition attackability and cut/gain operators;
* `minCoalitions_sound`, `minCoalitions_minimal`, `minCoalitions_complete` — soundness, inclusion
  minimality, and completeness of `minCoalitions` for any monotone `eff` on a duplicate-free roster.
-/

set_option linter.unusedSectionVars false

namespace Vars1.Exec

open Vars1

/-- Finite `W_max` list per cell over `Fin F3.base.n`, matching `ExecPass3Proof`. -/
abbrev wmaxFin3 (F3 : Facts3) (v : Fin F3.base.n) : List (Fin F3.base.n) :=
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  finList F3.base (geta (wmaxArr F3 lv) v.val)

/-- Finite counted-keys list per `(v, w)` over `Fin F3.base.n`, matching `ExecPass3Proof`. -/
abbrev cntFin3 (F3 : Facts3) (v w : Fin F3.base.n) : List Nat :=
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let endArr := endorsersArr F3 (liveScopesArr F3 lv)
  cntList F3 (invalidVerdicts F3 lv) endArr v.val w.val

theorem groundedGain_iter {K P : Type} [DecidableEq K] {N : Nat} (W : World (Fin N) K P)
    (X : Pass3In (Fin N) K P) (wmax : Fin N → List (Fin N)) (cnt : Fin N → Fin N → List K)
    (Co : K → Bool) :
    (∀ k, Sub (iter (GainΦ W X wmax cnt Co) k) (iter (GainΦ W X wmax cnt Co) (k + 1))) ∧
    (∀ v, iter (GainΦ W X wmax cnt Co) (N + 1) v ↔ iter (GainΦ W X wmax cnt Co) N v) ∧
    (∀ v, iter (GainΦ W X wmax cnt Co) N v ↔ GroundedGain W X wmax cnt Co v) :=
  iter_reaches_lfp (jacobi_round (GainΦ_mono (W := W) (X := X) (wmax := wmax) (cnt := cnt) (Co := Co)))

section CutAndGainProof

variable {F3 : Facts3} (hT : F3.base.Topo) (hX : F3.base.Excl) (hV : F3.Valid)

include hT hX in
theorem cutStep_iff (stay : Array Bool) (co : List Nat) (G : Array Bool) (v : Fin F3.base.n) :
    cutStep F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
          (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        stay co G v.val = true ↔
      GΦ (world3 F3) (cutPass3 (pass3In F3 hV.scopeTip) (fun x => geta stay x.val))
        (cutWmax (wmaxFin3 F3) (fun x => geta stay x.val))
        (cutCnt (cntFin3 F3) (fun k => co.contains k))
        (fun c => geta G c.val = true) v := by
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  simp only [cutStep, GΦ, live_cut, Bool.and_eq_true, List.all_eq_true, and_assoc, liveArr_iff hT hX hV v]
  constructor
  · rintro ⟨hlv, hst, hrel, hk⟩
    refine ⟨hlv, hst, ?_, ?_⟩
    · intro d hd
      exact hrel d.val ((mem_finList F3.base).1 hd)
    · rw [evalPol_cut]
      have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
      rw [hsch]
      cases hsv : (F3.cell3 v.val).schema <;> simp only [hsv] at hk ⊢
      case metaSchema | scope =>
        exact (Bool.and_eq_true _ _).mp hk
      case projection =>
        exact (projMetB_iff hV v).1 hk
      case contract | decision | question =>
        rw [← evalPol3_eq hV v]
        let keys := ((geta wmc v.val).filter fun p => geta stay p.1 && geta G p.1).flatMap
          (fun p => p.2.filter fun k => !(co.contains k))
        refine ⟨keys, hk, fun k hk' => ?_⟩
        simp only [keys, wmc, wmaxCntArr, geta_tab _ _ v.isLt, List.mem_flatMap, List.mem_filter,
          List.mem_map, Bool.and_eq_true, Bool.not_eq_true'] at hk'
        obtain ⟨⟨w, ks⟩, ⟨⟨w', hw', heq⟩, ⟨hsw, hgw⟩⟩, hkmem, hkco⟩ := hk'
        cases heq
        have hwn : w < F3.base.n := by
          simp only [wm, wmaxArr, geta_tab _ _ v.isLt] at hw'
          cases hs' : (F3.cell3 v.val).schema <;> simp [hs'] at hw'
          all_goals exact hw'.1
        refine ⟨⟨w, hwn⟩, List.mem_filter.mpr ⟨(mem_finList F3.base).2 hw', hsw⟩, hgw,
          List.mem_filter.mpr ⟨hkmem, by simpa using hkco⟩⟩
      all_goals trivial
  · rintro ⟨hlv, hst, hrel, hk⟩
    refine ⟨hlv, hst, ?_, ?_⟩
    · intro d hd
      have hdn : d < F3.base.n := Nat.lt_trans (hT.relies v.val d hd) v.isLt
      exact hrel ⟨d, hdn⟩ ((mem_finList F3.base).2 hd)
    · rw [evalPol_cut] at hk
      have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
      rw [hsch] at hk
      cases hsv : (F3.cell3 v.val).schema <;> simp only [hsv] at hk ⊢
      case metaSchema | scope =>
        exact (Bool.and_eq_true _ _).mpr hk
      case projection =>
        exact (projMetB_iff hV v).2 hk
      case contract | decision | question =>
        rw [← evalPol3_eq hV v] at hk
        obtain ⟨E, hq, hE⟩ := hk
        let keys := ((geta wmc v.val).filter fun p => geta stay p.1 && geta G p.1).flatMap
          (fun p => p.2.filter fun k => !(co.contains k))
        refine quorumP3_mono F3 E keys (evalPol3 F3 v.val) (fun k hk' => ?_) hq
        obtain ⟨w, hw, hgw, hkc⟩ := hE k hk'
        obtain ⟨hw', hsw⟩ := List.mem_filter.mp hw
        obtain ⟨hkc1, hkc2⟩ := List.mem_filter.mp hkc
        have hco : co.contains k = false := by simpa using hkc2
        simp only [keys, wmc, wmaxCntArr, geta_tab _ _ v.isLt, List.mem_flatMap, List.mem_filter,
          List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨(w.val, cntList F3 invV endArr v.val w.val),
          ⟨⟨w.val, (mem_finList F3.base).1 hw', rfl⟩, ⟨hsw, hgw⟩⟩, hkc1, hco⟩
      all_goals rfl

include hT hX in
theorem cutRepeat_corr (stay : Array Bool) (co : List Nat) :
    ∀ k, (fun v : Fin F3.base.n =>
      geta (Nat.repeat (cutRound F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
          (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        stay co) k (tab F3.base.n fun _ => false)) v.val = true) =
      iter (GΦ (world3 F3) (cutPass3 (pass3In F3 hV.scopeTip) (fun x => geta stay x.val))
        (cutWmax (wmaxFin3 F3) (fun x => geta stay x.val))
        (cutCnt (cntFin3 F3) (fun k => co.contains k))) k
  | 0 => by
      funext v
      simp [Nat.repeat, iter, geta_tab _ _ v.isLt]
  | k + 1 => by
      funext v
      have ih := cutRepeat_corr stay co k
      simp only [Nat.repeat, cutRound, geta_tab _ _ v.isLt, iter]
      rw [← ih]
      exact propext (cutStep_iff hT hX hV stay co _ v)

include hT hX in
/-- **`groundedCutExec` equals `Cut.GroundedCut`.** -/
theorem groundedCut_correct (stay : Array Bool) (co : List Nat) (v : Fin F3.base.n) :
    geta (groundedCutExec F3 stay co) v.val = true ↔
      GroundedCut (world3 F3) (pass3In F3 hV.scopeTip) (wmaxFin3 F3) (cntFin3 F3)
        (fun x => geta stay x.val) (fun k => co.contains k) v := by
  have h := congrFun (cutRepeat_corr hT hX hV stay co F3.base.n) v
  change geta (groundedCutOf F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
      (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
      (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
      stay co) v.val = true ↔ _
  simp only [groundedCutOf] at h ⊢
  rw [h]
  exact (grounded_iter (world3 F3) (cutPass3 (pass3In F3 hV.scopeTip) (fun x => geta stay x.val))
    (cutWmax (wmaxFin3 F3) (fun x => geta stay x.val))
    (cutCnt (cntFin3 F3) (fun k => co.contains k))).2.2 v

include hT hX in
theorem gainStep_iff (co : List Nat) (G : Array Bool) (v : Fin F3.base.n) :
    gainStep F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
          (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        co G v.val = true ↔
      GainΦ (world3 F3) (pass3In F3 hV.scopeTip) (wmaxFin3 F3) (cntFin3 F3)
        (fun k => co.contains k) (fun c => geta G c.val = true) v := by
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  simp only [gainStep, GainΦ, Bool.and_eq_true, List.all_eq_true, and_assoc, liveArr_iff hT hX hV v]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h d hd
      exact h d.val ((mem_finList F3.base).1 hd)
    · intro h d hd
      have hdn : d < F3.base.n := Nat.lt_trans (hT.relies v.val d hd) v.isLt
      exact h ⟨d, hdn⟩ ((mem_finList F3.base).2 hd)
  · have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
    rw [hsch]
    cases hsv : (F3.cell3 v.val).schema
    case metaSchema | scope => rfl
    case projection => exact projMetB_iff hV v
    case contract | decision | question =>
      rw [← evalPol3_eq hV v]
      let witKeys := ((geta wmc v.val).filter fun p => geta G p.1).flatMap Prod.snd
      have hmem_wit : ∀ k, k ∈ witKeys ↔
          ∃ w ∈ wmaxFin3 F3 v, geta G w.val = true ∧ k ∈ cntFin3 F3 v w := by
        intro k
        simp only [witKeys, wmc, wmaxCntArr, geta_tab _ _ v.isLt, List.mem_flatMap, List.mem_filter,
          List.mem_map, wmaxFin3, cntFin3, mem_finList]
        constructor
        · rintro ⟨p, ⟨⟨w, hw, rfl⟩, hgw⟩, hk⟩
          have hwn : w < F3.base.n := by
            simp only [wm, wmaxArr, geta_tab _ _ v.isLt] at hw
            cases hs' : (F3.cell3 v.val).schema <;> simp [hs'] at hw
            all_goals exact hw.1
          exact ⟨⟨w, hwn⟩, hw, hgw, hk⟩
        · rintro ⟨w, hw, hgw, hk⟩
          exact ⟨(w.val, cntList F3 invV endArr v.val w.val), ⟨⟨w.val, hw, rfl⟩, hgw⟩, hk⟩
      constructor
      · intro hq
        refine ⟨co ++ witKeys, hq, fun k hk => ?_⟩
        rcases List.mem_append.mp hk with hco | hwit
        · exact Or.inl (List.contains_iff_mem.mpr hco)
        · exact Or.inr ((hmem_wit k).1 hwit)
      · rintro ⟨E, hq, hE⟩
        refine quorumP3_mono F3 E (co ++ witKeys) (evalPol3 F3 v.val) (fun k hk => ?_) hq
        rcases hE k hk with hco | hwit
        · exact List.mem_append_left _ (List.contains_iff_mem.mp hco)
        · exact List.mem_append_right _ ((hmem_wit k).2 hwit)
    all_goals simp

include hT hX in
theorem gainRepeat_corr (co : List Nat) :
    ∀ k, (fun v : Fin F3.base.n =>
      geta (Nat.repeat (gainRound F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
          (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        co) k (tab F3.base.n fun _ => false)) v.val = true) =
      iter (GainΦ (world3 F3) (pass3In F3 hV.scopeTip) (wmaxFin3 F3) (cntFin3 F3)
        (fun k => co.contains k)) k
  | 0 => by
      funext v
      simp [Nat.repeat, iter, geta_tab _ _ v.isLt]
  | k + 1 => by
      funext v
      have ih := gainRepeat_corr co k
      simp only [Nat.repeat, gainRound, geta_tab _ _ v.isLt, iter]
      rw [← ih]
      exact propext (gainStep_iff hT hX hV co _ v)

include hT hX in
/-- **`groundedGainExec` equals `Cut.GroundedGain`.** -/
theorem groundedGain_correct (co : List Nat) (v : Fin F3.base.n) :
    geta (groundedGainExec F3 co) v.val = true ↔
      GroundedGain (world3 F3) (pass3In F3 hV.scopeTip) (wmaxFin3 F3) (cntFin3 F3)
        (fun k => co.contains k) v := by
  have h := congrFun (gainRepeat_corr hT hX hV co F3.base.n) v
  change geta (groundedGainOf F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
      (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
      (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
      co) v.val = true ↔ _
  simp only [groundedGainOf] at h ⊢
  rw [h]
  exact (groundedGain_iter (world3 F3) (pass3In F3 hV.scopeTip) (wmaxFin3 F3) (cntFin3 F3)
    (fun k => co.contains k)).2.2 v

include hT hX in
/-- Composition with `Cut.grounded_keeps_of_no_cut`. -/
theorem execCut_keeps_of_no_cut (stay : Array Bool) (co : List Nat)
    {X' : Pass3In (Fin F3.base.n) Nat Nat} {wmax' : Fin F3.base.n → List (Fin F3.base.n)}
    {cnt' : Fin F3.base.n → Fin F3.base.n → List Nat}
    (hlive : ∀ v, geta stay v.val = true → Live (pass3In F3 hV.scopeTip) v → Live X' v)
    (hauth : ∀ v, geta stay v.val = true → (pass3In F3 hV.scopeTip).authorized v → X'.authorized v)
    (hpol : ∀ v, evalPol (world3 F3) (pass3In F3 hV.scopeTip) v = evalPol (world3 F3) X' v)
    (hwit : ∀ v w, geta stay w.val = true → w ∈ wmaxFin3 F3 v → w ∈ wmax' v)
    (hcnt : ∀ v w k, k ∈ cntFin3 F3 v w → co.contains k = false → k ∈ cnt' v w)
    (hproj : ∀ v, ((world3 F3).info v).schema = .projection →
      ProjMet (world3 F3) (cutPass3 (pass3In F3 hV.scopeTip) (fun x => geta stay x.val)) v →
      ProjMet (world3 F3) X' v)
    {v : Fin F3.base.n} (hv : geta (groundedCutExec F3 stay co) v.val = true) :
    Grounded (world3 F3) X' wmax' cnt' v :=
  grounded_keeps_of_no_cut hlive hauth hpol hwit hcnt hproj v
    ((groundedCut_correct hT hX hV stay co v).1 hv)

include hT hX in
/-- Composition with `Cut.grounded_needs_gain`. -/
theorem execGain_needs_gain (co : List Nat)
    {X' : Pass3In (Fin F3.base.n) Nat Nat} {wmax' : Fin F3.base.n → List (Fin F3.base.n)}
    {cnt' : Fin F3.base.n → Fin F3.base.n → List Nat}
    (hlive : ∀ v, Live X' v → Live (pass3In F3 hV.scopeTip) v)
    (hauth : ∀ v, X'.authorized v → (pass3In F3 hV.scopeTip).authorized v)
    (hpol : ∀ v, evalPol (world3 F3) X' v = evalPol (world3 F3) (pass3In F3 hV.scopeTip) v)
    (hwit : ∀ v w k, w ∈ wmax' v → k ∈ cnt' v w → co.contains k = true ∨ (w ∈ wmaxFin3 F3 v ∧ k ∈ cntFin3 F3 v w))
    (hproj : ∀ v, ((world3 F3).info v).schema = .projection →
      ProjMet (world3 F3) X' v → ProjMet (world3 F3) (pass3In F3 hV.scopeTip) v)
    {v : Fin F3.base.n} (hv : Grounded (world3 F3) X' wmax' cnt' v) :
    geta (groundedGainExec F3 co) v.val = true :=
  (groundedGain_correct hT hX hV co v).2
    (grounded_needs_gain hlive hauth hpol hwit hproj v hv)

end CutAndGainProof

/-! ## Coalition monotonicity & minimal coalition enumeration -/

theorem quorumP3_mono_keys (pols : Array PolF) {E₁ E₂ : List Nat} (p : Nat)
    (hsub : ∀ k, k ∈ E₁ → k ∈ E₂) (hq : quorumP3 pols E₁ p = true) :
    quorumP3 pols E₂ p = true := by
  simp only [quorumP3] at hq ⊢
  cases hp : pols[p]? with
  | none => rw [hp] at hq; exact Bool.noConfusion hq
  | some pol =>
      rw [hp] at hq
      simp only [decide_eq_true_eq] at hq ⊢
      exact Nat.le_trans hq (filter_length_le _ _ (fun k hk => by
        simpa [List.contains_iff_mem] using hsub k (by simpa [List.contains_iff_mem] using hk)) _)

theorem latchesB_mono (F3 : Facts3) (M : CutMeta) {c₁ c₂ : List Nat}
    (hsub : ∀ k, k ∈ c₁ → k ∈ c₂) (u : Nat) (kind : Kind)
    (h : latchesB F3 M c₁ u kind = true) : latchesB F3 M c₂ u kind = true := by
  simp only [latchesB, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  have hros : ∀ k, k ∈ c₁.filter (fun k =>
      (polKeys F3.pols (if (F3.cell3 u).schema == .acceptance then M.accPol else M.admPol)).contains k) →
      k ∈ c₂.filter (fun k =>
      (polKeys F3.pols (if (F3.cell3 u).schema == .acceptance then M.accPol else M.admPol)).contains k) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
    exact List.mem_filter.mpr ⟨hsub k hk1, hk2⟩
  rcases h with hq | ⟨⟨hk, hev⟩, hany⟩
  · exact Or.inl (quorumP3_mono_keys F3.pols _ hros hq)
  · right
    refine ⟨⟨hk, hev⟩, ?_⟩
    simp only [List.any_eq_true] at hany ⊢
    obtain ⟨k, hkm, hkin⟩ := hany
    exact ⟨k, hros k hkm, hkin⟩

/-- A scope cell can never be attacked directly by an edge (it rotates only by governance rules). -/
theorem canAttackB_no_scope (F3 : Facts3) (M : CutMeta) (sbt : Array (List SealF))
    (waitArr : Array (List (Nat × Kind))) (co : List Nat) {u : Nat}
    (hsc : (F3.cell3 u).schema = .scope) :
    canAttackB F3 M sbt waitArr co u = false := by
  simp [canAttackB, hsc]

theorem canAttackB_mono (F3 : Facts3) (M : CutMeta) (sbt : Array (List SealF))
    (waitArr : Array (List (Nat × Kind))) {co₁ co₂ : List Nat}
    (hsub : ∀ k, k ∈ co₁ → k ∈ co₂) {u : Nat}
    (h : canAttackB F3 M sbt waitArr co₁ u = true) :
    canAttackB F3 M sbt waitArr co₂ u = true := by
  by_cases hs : (F3.cell3 u).schema == .scope
  · simp [canAttackB, hs] at h
  · simp only [canAttackB, hs, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true] at h ⊢
    rcases h with ⟨hf, hl⟩ | ⟨p, hpm, hlat⟩
    · left
      refine ⟨hf.imp id (fun ⟨k, hk1, hk2⟩ => ⟨k, hsub k hk1, hk2⟩), ?_⟩
      rcases hl with (hl1 | hl2) | hl3
      · exact Or.inl (Or.inl (latchesB_mono F3 M hsub u .invalidates hl1))
      · exact Or.inl (Or.inr (latchesB_mono F3 M hsub u .retires hl2))
      · exact Or.inr (latchesB_mono F3 M hsub u .supersedes hl3)
    · right
      refine ⟨p, hpm, latchesB_mono F3 M (fun k hk => ?_) u p.2 hlat⟩
      rcases List.mem_append.mp hk with hco | hbk
      · exact List.mem_append_left _ (hsub k hco)
      · exact List.mem_append_right _ hbk

theorem wmaxCntArr_fst_lt (F3 : Facts3) (lv : Array Bool) (invV : List Nat)
    (endArr : Array (List Nat)) :
    ∀ i, i < F3.base.n → ∀ p ∈ geta (wmaxCntArr F3 invV endArr (wmaxArr F3 lv)) i, p.1 < F3.base.n := by
  intro i hi p hpm
  simp only [wmaxCntArr, wmaxArr, geta_tab _ _ hi, List.mem_map] at hpm
  obtain ⟨w, hw, rfl⟩ := hpm
  cases hsch : (F3.cell3 i).schema <;> simp [hsch] at hw
  all_goals exact hw.1

theorem cutStep_anti (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat)))
    (hwmc : ∀ i, i < F3.base.n → ∀ p ∈ geta wmc i, p.1 < F3.base.n)
    {sa sb : Array Bool} {ca cb : List Nat} {ga gb : Array Bool}
    (hS : ∀ i, i < F3.base.n → geta sb i = true → geta sa i = true)
    (hC : ∀ k, k ∈ ca → k ∈ cb)
    (hG : ∀ i, i < F3.base.n → geta gb i = true → geta ga i = true)
    (hT : F3.base.Topo) :
    ∀ v, v < F3.base.n →
      cutStep F3 lv endArr wmc sb cb gb v = true →
      cutStep F3 lv endArr wmc sa ca ga v = true := by
  intro v hv h
  simp only [cutStep, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨hlv, hsb⟩, hrel⟩, hk⟩ := h
  refine ⟨⟨⟨hlv, hS v hv hsb⟩, fun d hd => ?_⟩, ?_⟩
  · have hdn : d < F3.base.n := Nat.lt_trans (hT.relies v d hd) hv
    exact hG d hdn (hrel d hd)
  · cases hs : (F3.cell3 v).schema <;> simp only [hs] at hk ⊢
    case metaSchema | scope =>
      obtain ⟨ha, hsbv⟩ := (Bool.and_eq_true _ _).mp hk
      exact (Bool.and_eq_true _ _).mpr ⟨ha, hS v hv hsbv⟩
    case projection => exact hk
    case contract | decision | question =>
      refine quorumP3_mono_keys F3.pols (evalPol3 F3 v) (fun k hk' => ?_) hk
      simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hk' ⊢
      obtain ⟨p, ⟨hpm, hsbp, hgbp⟩, hkp, hnotb⟩ := hk'
      have hp1n : p.1 < F3.base.n := hwmc v hv p hpm
      refine ⟨p, ⟨hpm, hS p.1 hp1n hsbp, hG p.1 hp1n hgbp⟩, hkp, ?_⟩
      cases hca : ca.contains k with
      | false => rfl
      | true =>
          have hmem : k ∈ cb := hC k (List.contains_iff_mem.mp hca)
          have hb : cb.contains k = true := List.contains_iff_mem.mpr hmem
          rw [hb] at hnotb; exact Bool.noConfusion hnotb
    all_goals rfl

theorem groundedCutOf_anti (F3 : Facts3) (hT : F3.base.Topo) (lv : Array Bool)
    (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat)))
    (hwmc : ∀ i, i < F3.base.n → ∀ p ∈ geta wmc i, p.1 < F3.base.n)
    {sa sb : Array Bool} {ca cb : List Nat}
    (hS : ∀ i, i < F3.base.n → geta sb i = true → geta sa i = true)
    (hC : ∀ k, k ∈ ca → k ∈ cb) :
    ∀ k v, v < F3.base.n →
      geta (Nat.repeat (cutRound F3 lv endArr wmc sb cb) k (tab F3.base.n fun _ => false)) v = true →
      geta (Nat.repeat (cutRound F3 lv endArr wmc sa ca) k (tab F3.base.n fun _ => false)) v = true
  | 0, v, hv, h => by simp [Nat.repeat, geta_tab _ _ hv] at h
  | k + 1, v, hv, h => by
      simp only [Nat.repeat, cutRound, geta_tab _ _ hv] at h ⊢
      exact cutStep_anti F3 lv endArr wmc hwmc hS hC
        (fun i hi => groundedCutOf_anti F3 hT lv endArr wmc hwmc hS hC k i hi) hT v hv h

theorem gainStep_mono (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat)))
    (hwmc : ∀ i, i < F3.base.n → ∀ p ∈ geta wmc i, p.1 < F3.base.n)
    {ca cb : List Nat} {ga gb : Array Bool}
    (hC : ∀ k, k ∈ ca → k ∈ cb)
    (hG : ∀ i, i < F3.base.n → geta ga i = true → geta gb i = true)
    (hT : F3.base.Topo) :
    ∀ v, v < F3.base.n →
      gainStep F3 lv endArr wmc ca ga v = true →
      gainStep F3 lv endArr wmc cb gb v = true := by
  intro v hv h
  simp only [gainStep, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨hlv, hrel⟩, hk⟩ := h
  refine ⟨⟨hlv, fun d hd => ?_⟩, ?_⟩
  · have hdn : d < F3.base.n := Nat.lt_trans (hT.relies v d hd) hv
    exact hG d hdn (hrel d hd)
  · cases hs : (F3.cell3 v).schema <;> simp only [hs] at hk ⊢
    case metaSchema | scope | projection => exact hk
    case contract | decision | question =>
      refine quorumP3_mono_keys F3.pols (evalPol3 F3 v) (fun k hk' => ?_) hk
      rcases List.mem_append.mp hk' with hca | hwit
      · exact List.mem_append_left _ (hC k hca)
      · refine List.mem_append_right _ ?_
        simp only [List.mem_flatMap, List.mem_filter] at hwit ⊢
        obtain ⟨p, ⟨hpm, hgap⟩, hkmem⟩ := hwit
        exact ⟨p, ⟨hpm, hG p.1 (hwmc v hv p hpm) hgap⟩, hkmem⟩
    all_goals rfl

theorem groundedGainOf_mono (F3 : Facts3) (hT : F3.base.Topo) (lv : Array Bool)
    (endArr : Array (List Nat)) (wmc : Array (List (Nat × List Nat)))
    (hwmc : ∀ i, i < F3.base.n → ∀ p ∈ geta wmc i, p.1 < F3.base.n)
    {ca cb : List Nat} (hC : ∀ k, k ∈ ca → k ∈ cb) :
    ∀ k v, v < F3.base.n →
      geta (Nat.repeat (gainRound F3 lv endArr wmc ca) k (tab F3.base.n fun _ => false)) v = true →
      geta (Nat.repeat (gainRound F3 lv endArr wmc cb) k (tab F3.base.n fun _ => false)) v = true
  | 0, v, hv, h => by simp [Nat.repeat, geta_tab _ _ hv] at h
  | k + 1, v, hv, h => by
      simp only [Nat.repeat, gainRound, geta_tab _ _ hv] at h ⊢
      exact gainStep_mono F3 lv endArr wmc hwmc hC
        (fun i hi => groundedGainOf_mono F3 hT lv endArr wmc hwmc hC k i hi) hT v hv h

/-! ### Minimal coalition enumerator properties -/

theorem choose_spec :
    ∀ {k : Nat} {xs ys : List Nat},
      xs.Nodup → ys ∈ choose k xs →
      ys.length = k ∧ ys.Nodup ∧ (∀ x, x ∈ ys → x ∈ xs)
  | 0, _, ys, _, h => by
      simp only [choose, List.mem_singleton] at h
      subst h
      exact ⟨rfl, List.nodup_nil, fun _ hx => by simp at hx⟩
  | _ + 1, [], _, _, h => by simp [choose] at h
  | k + 1, x :: xs, ys, hndxs, h => by
      have hnd := List.nodup_cons.mp hndxs
      simp only [choose, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | htl
      · obtain ⟨hlen, hndz, hmem⟩ := choose_spec hnd.2 hzs
        refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨fun hx => hnd.1 (hmem x hx), hndz⟩, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hmem y hyz)
      · obtain ⟨hlen, hndy, hmem⟩ := choose_spec hnd.2 htl
        exact ⟨hlen, hndy, fun y hy => List.mem_cons_of_mem x (hmem y hy)⟩

theorem mem_choose_zero (xs : List Nat) : [] ∈ choose 0 xs := by
  simp [choose]

theorem choose_filter_mem :
    ∀ (xs : List Nat) (p : Nat → Bool),
      xs.filter p ∈ choose (xs.filter p).length xs
  | [], _ => by simp [choose]
  | x :: xs, p => by
      simp only [List.filter_cons]
      cases hp : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := choose_filter_mem xs p
        cases hl : (xs.filter p).length with
        | zero =>
            rw [List.length_eq_zero_iff.mp hl]
            exact mem_choose_zero (x :: xs)
        | succ k =>
            rw [hl] at ih
            exact List.mem_append_right _ ih
      · simp only [↓reduceIte, List.length_cons]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨xs.filter p, choose_filter_mem xs p, rfl⟩)

theorem nodup_filter_length_le :
    ∀ {a b : List Nat}, a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length := by
  intro a b hnd hsub
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hxb : x ∈ b := hsub x List.mem_cons_self
      have hlt := ih hnd'.2 (b := b.erase x) (fun y hy =>
        (List.mem_erase_of_ne (fun hyx => hnd'.1 (by subst hyx; exact hy))).mpr
          (hsub y (List.mem_cons_of_mem x hy)))
      have hlen : (b.erase x).length + 1 = b.length := by
        have := List.length_erase_of_mem hxb
        have hpos : 0 < b.length := List.length_pos_of_mem hxb
        omega
      simp only [List.length_cons]
      omega

theorem subList_iff (a b : List Nat) :
    subList a b = true ↔ ∀ x, x ∈ a → x ∈ b := by
  simp [subList, List.all_eq_true]

theorem minCoalitionsUp_spec (roster : List Nat) (hnd : roster.Nodup)
    (eff : List Nat → Bool)
    (heff : ∀ {a b : List Nat}, (∀ k, k ∈ a → k ∈ b) → eff a = true → eff b = true) :
    ∀ sz,
      (∀ m ∈ minCoalitionsUp roster eff sz,
        m.Nodup ∧ 1 ≤ m.length ∧ m.length ≤ sz ∧ (∀ k, k ∈ m → k ∈ roster) ∧ eff m = true ∧
          ∀ c, c.Nodup → 1 ≤ c.length → c.length < m.length → (∀ k, k ∈ c → k ∈ m) → eff c = false) ∧
      (∀ xs ∈ choose xs.length roster, 1 ≤ xs.length → xs.length ≤ sz → eff xs = true →
        ∃ m ∈ minCoalitionsUp roster eff sz, ∀ k, k ∈ m → k ∈ xs)
  | 0 => by
      constructor
      · intro m hm; simp [minCoalitionsUp] at hm
      · intro xs _ h1 h0; omega
  | sz + 1 => by
      obtain ⟨ihSound, ihComp⟩ := minCoalitionsUp_spec roster hnd eff heff sz
      constructor
      · intro m hm
        simp only [minCoalitionsUp, List.mem_append, List.mem_filter, Bool.and_eq_true,
          Bool.not_eq_true'] at hm
        rcases hm with hmPrev | ⟨hmCh, hNoSub, hEffM⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ihSound m hmPrev
          exact ⟨h1, h2, Nat.le_succ_of_le h3, h4, h5, h6⟩
        · obtain ⟨hlen, hndM, hmemR⟩ := choose_spec hnd hmCh
          refine ⟨hndM, by omega, by omega, hmemR, hEffM, fun c hcnd hc1 hclt hcsub => ?_⟩
          cases heffc : eff c with
          | false => rfl
          | true =>
              exfalso
              let c' := roster.filter fun k => c.contains k
              have hc'Mem : c' ∈ choose c'.length roster := choose_filter_mem roster _
              have hc'Sub : ∀ k, k ∈ c' → k ∈ c := fun k hk =>
                List.contains_iff_mem.mp (List.mem_filter.mp hk).2
              have hc'Sup : ∀ k, k ∈ c → k ∈ c' := fun k hk =>
                List.mem_filter.mpr ⟨hmemR k (hcsub k hk), List.contains_iff_mem.mpr hk⟩
              have hc'Nd : c'.Nodup := hnd.filter _
              have hc'Pos : 1 ≤ c'.length := by
                cases hce : c with
                | nil => simp [hce] at hc1
                | cons y ys =>
                    subst hce
                    exact List.length_pos_of_mem (hc'Sup y List.mem_cons_self)
              have hc'Le : c'.length ≤ sz := by
                have := nodup_filter_length_le hc'Nd hc'Sub
                omega
              have heffc' : eff c' = true := heff hc'Sup heffc
              obtain ⟨f, hfPrev, hfSub⟩ := ihComp c' hc'Mem hc'Pos hc'Le heffc'
              rw [← Bool.not_eq_true, List.any_eq_true] at hNoSub
              exact hNoSub ⟨f, hfPrev, (subList_iff f m).mpr fun k hk => hcsub k (hc'Sub k (hfSub k hk))⟩
      · intro xs hxs h1 hle heffxs
        by_cases hsz : xs.length ≤ sz
        · obtain ⟨m, hmPrev, hsub⟩ := ihComp xs hxs h1 hsz heffxs
          exact ⟨m, List.mem_append_left _ hmPrev, hsub⟩
        · have heq : xs.length = sz + 1 := by omega
          by_cases hex : (minCoalitionsUp roster eff sz).any (fun f => subList f xs) = true
          · obtain ⟨f, hfPrev, hsub⟩ := List.any_eq_true.mp hex
            exact ⟨f, List.mem_append_left _ hfPrev, (subList_iff f xs).mp hsub⟩
          · refine ⟨xs, List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ hxs, ?_⟩), fun _ h => h⟩
            simp [hex, heffxs]

/-- **Enumerator soundness.** Every coalition emitted by `minCoalitions` is a non-empty duplicate-free
subset of `roster` that satisfies `eff`. -/
theorem minCoalitions_sound {roster : List Nat} (hnd : roster.Nodup)
    (eff : List Nat → Bool)
    (heff : ∀ {a b : List Nat}, (∀ k, k ∈ a → k ∈ b) → eff a = true → eff b = true)
    {m : List Nat} (hm : m ∈ minCoalitions roster eff) :
    m.Nodup ∧ 1 ≤ m.length ∧ (∀ k, k ∈ m → k ∈ roster) ∧ eff m = true := by
  have hs := (minCoalitionsUp_spec roster hnd eff heff roster.length).1 m hm
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

/-- **Enumerator minimality.** No strict non-empty subset of a coalition emitted by `minCoalitions`
satisfies `eff`. -/
theorem minCoalitions_minimal {roster : List Nat} (hnd : roster.Nodup)
    (eff : List Nat → Bool)
    (heff : ∀ {a b : List Nat}, (∀ k, k ∈ a → k ∈ b) → eff a = true → eff b = true)
    {m : List Nat} (hm : m ∈ minCoalitions roster eff)
    {c : List Nat} (hndc : c.Nodup) (h1 : 1 ≤ c.length) (hlt : c.length < m.length)
    (hsub : ∀ k, k ∈ c → k ∈ m) : eff c = false :=
  (minCoalitionsUp_spec roster hnd eff heff roster.length).1 m hm |>.2.2.2.2.2 c hndc h1 hlt hsub

/-- **Enumerator completeness.** Every duplicate-free non-empty coalition of roster keys satisfying
`eff` contains some minimal coalition emitted by `minCoalitions`. -/
theorem minCoalitions_complete {roster : List Nat} (hnd : roster.Nodup)
    (eff : List Nat → Bool)
    (heff : ∀ {a b : List Nat}, (∀ k, k ∈ a → k ∈ b) → eff a = true → eff b = true)
    {c : List Nat} (hndc : c.Nodup) (h1 : 1 ≤ c.length)
    (hsub : ∀ k, k ∈ c → k ∈ roster) (hc : eff c = true) :
    ∃ m ∈ minCoalitions roster eff, ∀ k, k ∈ m → k ∈ c := by
  let xs := roster.filter fun k => c.contains k
  have hxsMem : xs ∈ choose xs.length roster := choose_filter_mem roster _
  have hxsSub : ∀ k, k ∈ xs → k ∈ c := fun k hk =>
    List.contains_iff_mem.mp (List.mem_filter.mp hk).2
  have hxsSup : ∀ k, k ∈ c → k ∈ xs := fun k hk =>
    List.mem_filter.mpr ⟨hsub k hk, List.contains_iff_mem.mpr hk⟩
  have hxsPos : 1 ≤ xs.length := by
    cases hce : c with
    | nil => simp [hce] at h1
    | cons y ys =>
        subst hce
        exact List.length_pos_of_mem (hxsSup y List.mem_cons_self)
  have hxsLe : xs.length ≤ roster.length := List.length_filter_le _ _
  have hxsEff : eff xs = true := heff hxsSup hc
  obtain ⟨m, hm, hmx⟩ := (minCoalitionsUp_spec roster hnd eff heff roster.length).2 xs hxsMem hxsPos hxsLe hxsEff
  exact ⟨m, hm, fun k hk => hxsSub k (hmx k hk)⟩

end Vars1.Exec
