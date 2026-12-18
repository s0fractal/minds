import Vars1.ExecPass3Proof
import Vars1.ExecCutProof
import Vars1.ExecPivot

/-!
# Soundness, margin equivalences, and monotonicity of `ExecPivot` (`vars1exec` `"PV"` mode)

Links `pivotSettledExec` and `pivotGroundedExec` (`Vars1/ExecPivot.lean`) to `Vars1/Pivot.lean`:

* `pivotAttest_settled_flip_iff`, `pivotWithdraw_unsettled_flip_iff` — exact margin conditions for
  `.attest` and `.withdraw` on `Settled`, via `Pivot.decisive_endorser_iff` and
  `Pivot.decisive_withdrawal_iff`;
* `pivotOther_eq`, `pivotAttest_grounded_mono`, `pivotWitness_grounded_mono`,
  `pivotWithdraw_grounded_anti` — no-op on `.other`, monotonicity on `.attest` and `.witness`, and
  anti-monotonicity on `.withdraw`;
* `pivotGrounded_correct`, `pivotAttest_cascade_grounded` — exact post-act `Grounded` fixed-point
  equivalence and immediate cascading under a single endorsement.
-/

set_option linter.unusedSectionVars false

namespace Vars1.Exec

open Vars1

/-! ## Bridge between `Exec.countIn` and `Pivot.countIn` -/

theorem countIn_filter_eq :
    ∀ (M E : List Nat), (M.filter fun k => E.contains k).length = Vars1.countIn M E
  | [], _ => rfl
  | m :: M, E => by
      simp only [List.filter_cons, Vars1.countIn]
      cases hm : E.contains m
      · have hnm : m ∉ E := by simpa [List.contains_iff_mem] using hm
        simp only [Bool.false_eq_true, ↓reduceIte, hnm, Nat.zero_add]
        exact countIn_filter_eq M E
      · have hmem : m ∈ E := List.contains_iff_mem.mp hm
        simp only [↓reduceIte, hmem, List.length_cons]
        rw [countIn_filter_eq M E]
        omega

theorem exec_countIn_eq (keys E : List Nat) :
    Vars1.Exec.countIn keys E = Vars1.countIn keys.eraseDups E :=
  countIn_filter_eq keys.eraseDups E

theorem countIn_ext (M : List Nat) {E₁ E₂ : List Nat} (h : ∀ k, k ∈ E₁ ↔ k ∈ E₂) :
    Vars1.countIn M E₁ = Vars1.countIn M E₂ := by
  induction M with
  | nil => rfl
  | cons m M ih => simp only [Vars1.countIn, ih, h m]

theorem nodup_eraseDups_aux :
    ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: as, hlen => by
      rw [List.eraseDups_cons, List.nodup_cons]
      have hlen' : (as.filter fun b => !(b == a)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simpa using hlen)
      refine ⟨fun hmem => ?_, nodup_eraseDups_aux n _ hlen'⟩
      have h1 : a ∈ as.filter fun b => !(b == a) := List.mem_eraseDups.mp hmem
      simp at h1

theorem nodup_eraseDups_list (l : List Nat) : l.eraseDups.Nodup :=
  nodup_eraseDups_aux l.length l (Nat.le_refl _)

/-! ## Exact margin equivalences on `Settled` -/

section MarginProof

variable {F3 : Facts3} (hT : F3.base.Topo) (hX : F3.base.Excl) (hV : F3.Valid)

include hT hX in
/-- An `.attest k d` settles `d` (from unsettled) iff `d` is live, `k` is an uncounted member of `d`'s
evaluator policy, and the pre-act counted key count is `pol.thr - 1` (`Pivot.decisive_endorser_iff`). -/
theorem pivotAttest_settled_flip_iff (d : Fin F3.base.n) (k : Nat) (pol : PolF)
    (hsch : (F3.cell3 d.val).schema = .contract ∨ (F3.cell3 d.val).schema = .decision)
    (hpol : F3.pols[evalPol3 F3 d.val]? = some pol) :
    let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
    let wmc := wmaxCntArr F3 (invalidVerdicts F3 lv) (endorsersArr F3 (liveScopesArr F3 lv)) (wmaxArr F3 lv)
    let preKeys := (geta wmc d.val).flatMap Prod.snd
    (geta (settledExec F3) d.val = false ∧ geta (pivotSettledExec F3 (.attest k d.val)) d.val = true) ↔
      (Live (pass3In F3 hV.scopeTip) d ∧ k ∈ pol.keys.eraseDups ∧ k ∉ preKeys ∧
        Vars1.countIn pol.keys.eraseDups preKeys + 1 = pol.thr) := by
  intro lv wmc preKeys
  have hlt := d.isLt
  have hlv := liveArr_iff hT hX hV d
  have hlv' : geta (liveArr F3.base (pass1 F3.base) (staleOf F3.base (pass1 F3.base))) d.val = true ↔
      Live (pass3In F3 hV.scopeTip) d := hlv
  have h0 : geta (settledExec F3) d.val = true ↔
      Live (pass3In F3 hV.scopeTip) d ∧ pol.thr ≤ Vars1.countIn pol.keys.eraseDups preKeys := by
    simp only [settledExec, settledArr, settledB, geta_tab _ _ hlt, Bool.and_eq_true, hlv']
    refine and_congr Iff.rfl ?_
    rcases hsch with hs | hs <;> simp only [hs, quorumP3, hpol, decide_eq_true_eq, exec_countIn_eq] <;> rfl
  have h1 : geta (pivotSettledExec F3 (.attest k d.val)) d.val = true ↔
      Live (pass3In F3 hV.scopeTip) d ∧ pol.thr ≤ Vars1.countIn pol.keys.eraseDups (k :: preKeys) := by
    simp only [pivotSettledExec, pivotSettledArr, pivotSettledB, endAfter, wmcAfter, extraAttestKey,
      geta_tab _ _ hlt, Bool.and_eq_true, hlv', beq_self_eq_true, Bool.true_and]
    refine and_congr Iff.rfl ?_
    rcases hsch with hs | hs <;>
      simp only [hs, quorumP3, hpol, decide_eq_true_eq, exec_countIn_eq] <;> rfl
  have hdec := decisive_endorser_iff (nodup_eraseDups_list pol.keys) pol.thr k preKeys
  rw [show geta (settledExec F3) d.val = false ↔ ¬ geta (settledExec F3) d.val = true from Bool.eq_false_iff]
  rw [h0, h1]
  constructor
  · rintro ⟨hnot, hl, hge⟩
    have hnotge : ¬ pol.thr ≤ Vars1.countIn pol.keys.eraseDups preKeys := fun h => hnot ⟨hl, h⟩
    exact ⟨hl, hdec.mp ⟨hnotge, hge⟩⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨hnotge, hge⟩ := hdec.mpr hr
    exact ⟨fun ⟨_, h⟩ => hnotge h, hl, hge⟩

include hT hX in
/-- A `.withdraw k d vid` unsettles `d` (where every counted witness of `d` carrying `k` has verifier
`vid`) iff `d` is live, `k` is a counted member of `d`'s policy, and the pre-act key count equals `pol.thr`
(`Pivot.decisive_withdrawal_iff`). -/
theorem pivotWithdraw_unsettled_flip_iff (d : Fin F3.base.n) (k vid : Nat) (pol : PolF)
    (hsch : (F3.cell3 d.val).schema = .contract ∨ (F3.cell3 d.val).schema = .decision)
    (hpol : F3.pols[evalPol3 F3 d.val]? = some pol)
    (hvid : ∀ p ∈ geta (wmaxCntArr F3
        (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) d.val,
        k ∈ p.2 → (F3.cell3 p.1).verifier = vid) :
    let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
    let wmc := wmaxCntArr F3 (invalidVerdicts F3 lv) (endorsersArr F3 (liveScopesArr F3 lv)) (wmaxArr F3 lv)
    let preKeys := (geta wmc d.val).flatMap Prod.snd
    (geta (settledExec F3) d.val = true ∧ geta (pivotSettledExec F3 (.withdraw k d.val vid)) d.val = false) ↔
      (Live (pass3In F3 hV.scopeTip) d ∧ k ∈ pol.keys.eraseDups ∧ k ∈ preKeys ∧
        Vars1.countIn pol.keys.eraseDups preKeys = pol.thr) := by
  intro lv wmc preKeys
  have hlt := d.isLt
  have hlv := liveArr_iff hT hX hV d
  have hlv' : geta (liveArr F3.base (pass1 F3.base) (staleOf F3.base (pass1 F3.base))) d.val = true ↔
      Live (pass3In F3 hV.scopeTip) d := hlv
  have hpostEq :
      ∀ x, x ∈ ((geta wmc d.val).map fun p =>
          (p.1, if (F3.cell3 p.1).verifier == vid then p.2.filter (· != k) else p.2)).flatMap Prod.snd ↔
        x ∈ preKeys.filter (fun y => y ≠ k) := by
    intro x
    simp only [preKeys, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨q, ⟨p, hpm, rfl⟩, hx⟩
      split at hx
      · obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        exact ⟨⟨p, hpm, hx1⟩, by simpa using hx2⟩
      · exact ⟨⟨p, hpm, hx⟩, fun heq => by
          subst heq
          rename_i hne
          exact hne (beq_iff_eq.mpr (hvid p hpm hx))⟩
    · rintro ⟨⟨p, hpm, hxp⟩, hxne⟩
      refine ⟨(p.1, if (F3.cell3 p.1).verifier == vid then p.2.filter (· != k) else p.2), ⟨p, hpm, rfl⟩, ?_⟩
      split
      · exact List.mem_filter.mpr ⟨hxp, by simpa using hxne⟩
      · exact hxp
  have hcEq := countIn_ext pol.keys.eraseDups hpostEq
  have h0 : geta (settledExec F3) d.val = true ↔
      Live (pass3In F3 hV.scopeTip) d ∧ pol.thr ≤ Vars1.countIn pol.keys.eraseDups preKeys := by
    simp only [settledExec, settledArr, settledB, geta_tab _ _ hlt, Bool.and_eq_true, hlv']
    refine and_congr Iff.rfl ?_
    rcases hsch with hs | hs <;> simp only [hs, quorumP3, hpol, decide_eq_true_eq, exec_countIn_eq] <;> rfl
  have h1 : geta (pivotSettledExec F3 (.withdraw k d.val vid)) d.val = true ↔
      Live (pass3In F3 hV.scopeTip) d ∧ pol.thr ≤ Vars1.countIn pol.keys.eraseDups (preKeys.filter fun y => y ≠ k) := by
    simp only [pivotSettledExec, pivotSettledArr, pivotSettledB, endAfter, wmcAfter, extraAttestKey,
      geta_tab _ _ hlt, Bool.and_eq_true, hlv', List.nil_append, beq_self_eq_true, ↓reduceIte]
    refine and_congr Iff.rfl ?_
    rcases hsch with hs | hs <;>
      simp only [hs, quorumP3, hpol, decide_eq_true_eq, exec_countIn_eq] <;> erw [hcEq]
  have hdec := decisive_withdrawal_iff (nodup_eraseDups_list pol.keys) pol.thr k preKeys
  rw [show geta (pivotSettledExec F3 (.withdraw k d.val vid)) d.val = false ↔
      ¬ geta (pivotSettledExec F3 (.withdraw k d.val vid)) d.val = true from Bool.eq_false_iff]
  rw [h0, h1]
  constructor
  · rintro ⟨⟨hl, hge⟩, hnot⟩
    have hnotge : ¬ pol.thr ≤ Vars1.countIn pol.keys.eraseDups (preKeys.filter fun y => y ≠ k) :=
      fun h => hnot ⟨hl, h⟩
    exact ⟨hl, hdec.mp ⟨hge, hnotge⟩⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨hge, hnotge⟩ := hdec.mpr hr
    exact ⟨⟨hl, hge⟩, fun ⟨_, h⟩ => hnotge h⟩

end MarginProof

/-! ## Monotonicity, no-op, exact `Grounded` LFP, and cascade -/

theorem gStep_eq_pivotGStep (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (G : Array Bool) (v : Nat) :
    gStep F3 lv endArr wmc G v = pivotGStep F3 lv endArr wmc (fun _ => []) G v := by
  unfold gStep pivotGStep
  cases (F3.cell3 v).schema <;> simp

theorem gRound_eq_pivotGRound (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) (G : Array Bool) :
    gRound F3 lv endArr wmc G = pivotGRound F3 lv endArr wmc (fun _ => []) G := by
  simp only [gRound, pivotGRound]
  congr 1

theorem groundedOf_eq_pivotGroundedOf (F3 : Facts3) (lv : Array Bool) (endArr : Array (List Nat))
    (wmc : Array (List (Nat × List Nat))) :
    groundedOf F3 lv endArr wmc = pivotGroundedOf F3 lv endArr wmc (fun _ => []) := by
  simp only [groundedOf, pivotGroundedOf]
  congr 1

/-- `.other` changes neither `Settled` nor `Grounded`. -/
theorem pivotOther_eq (F3 : Facts3) (k target : Nat) :
    pivotSettledExec F3 (.other k target) = settledExec F3 ∧
    pivotGroundedExec F3 (.other k target) = groundedExec F3 := by
  constructor
  · simp only [pivotSettledExec, pivotSettledArr, endAfter, wmcAfter, settledExec, settledArr]
    congr 1
  · simp only [pivotGroundedExec, endAfter, wmcAfter, groundedExec]
    have hfun : extraAttestKey F3 (.other k target) = (fun _ => []) := rfl
    rw [hfun]
    exact (groundedOf_eq_pivotGroundedOf F3 _ _ _).symm

theorem pivotGStep_mono (F3 : Facts3) (hT : F3.base.Topo) (lv : Array Bool)
    {end₁ end₂ : Array (List Nat)}
    {wmc₁ wmc₂ : Array (List (Nat × List Nat))}
    {extra₁ extra₂ : Nat → List Nat}
    {g₁ g₂ : Array Bool}
    (hEnd : ∀ v k, v < F3.base.n → k ∈ geta end₁ v → k ∈ geta end₂ v)
    (hWmc : ∀ v, v < F3.base.n → ∀ p ∈ geta wmc₁ v,
      p.1 < F3.base.n ∧ ∃ q ∈ geta wmc₂ v, q.1 = p.1 ∧ ∀ k, k ∈ p.2 → k ∈ q.2)
    (hExt : ∀ v k, v < F3.base.n → k ∈ extra₁ v → k ∈ extra₂ v)
    (hG : ∀ i, i < F3.base.n → geta g₁ i = true → geta g₂ i = true) :
    ∀ v, v < F3.base.n →
      pivotGStep F3 lv end₁ wmc₁ extra₁ g₁ v = true →
      pivotGStep F3 lv end₂ wmc₂ extra₂ g₂ v = true := by
  intro v hv h
  simp only [pivotGStep, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨hlv, hrel⟩, hk⟩ := h
  refine ⟨⟨hlv, fun d hd => hG d (Nat.lt_trans (hT.relies v d hd) hv) (hrel d hd)⟩, ?_⟩
  cases hsch : (F3.cell3 v).schema <;> simp only [hsch] at hk ⊢
  case metaSchema | scope => exact hk
  case projection =>
    unfold projMetB at hk ⊢
    cases hcp : (F3.cell3 v).customPol <;> simp only [hcp] at hk ⊢
    · contradiction
    · exact quorumP3_mono_keys F3.pols _ (fun x => hEnd v x hv) hk
  case contract | decision | question =>
    refine quorumP3_mono_keys F3.pols (evalPol3 F3 v) (fun k hk' => ?_) hk
    rcases List.mem_append.mp hk' with he | hw
    · exact List.mem_append_left _ (hExt v k hv he)
    · refine List.mem_append_right _ ?_
      simp only [List.mem_flatMap, List.mem_filter] at hw ⊢
      obtain ⟨p, ⟨hpm, hgp⟩, hkmem⟩ := hw
      obtain ⟨hp1n, q, hqm, hqp, hpk⟩ := hWmc v hv p hpm
      exact ⟨q, ⟨hqm, hqp ▸ hG p.1 hp1n hgp⟩, hpk k hkmem⟩
  all_goals exact hk

theorem pivotGroundedOf_mono (F3 : Facts3) (hT : F3.base.Topo) (lv : Array Bool)
    {end₁ end₂ : Array (List Nat)}
    {wmc₁ wmc₂ : Array (List (Nat × List Nat))}
    {extra₁ extra₂ : Nat → List Nat}
    (hEnd : ∀ v k, v < F3.base.n → k ∈ geta end₁ v → k ∈ geta end₂ v)
    (hWmc : ∀ v, v < F3.base.n → ∀ p ∈ geta wmc₁ v,
      p.1 < F3.base.n ∧ ∃ q ∈ geta wmc₂ v, q.1 = p.1 ∧ ∀ k, k ∈ p.2 → k ∈ q.2)
    (hExt : ∀ v k, v < F3.base.n → k ∈ extra₁ v → k ∈ extra₂ v) :
    ∀ k v, v < F3.base.n →
      geta (Nat.repeat (pivotGRound F3 lv end₁ wmc₁ extra₁) k (tab F3.base.n fun _ => false)) v = true →
      geta (Nat.repeat (pivotGRound F3 lv end₂ wmc₂ extra₂) k (tab F3.base.n fun _ => false)) v = true
  | 0, v, hv, h => by simp [Nat.repeat, geta_tab _ _ hv] at h
  | k + 1, v, hv, h => by
      simp only [Nat.repeat, pivotGRound, geta_tab _ _ hv] at h ⊢
      exact pivotGStep_mono F3 hT lv hEnd hWmc hExt
        (pivotGroundedOf_mono F3 hT lv hEnd hWmc hExt k) v hv h

/-- `.attest` only adds `Grounded` cells (`Pivot.grounded_mono`). -/
theorem pivotAttest_grounded_mono (F3 : Facts3) (hT : F3.base.Topo) (k target v : Nat)
    (hv : v < F3.base.n) (h : geta (groundedExec F3) v = true) :
    geta (pivotGroundedExec F3 (.attest k target)) v = true := by
  simp only [groundedExec, groundedOf_eq_pivotGroundedOf, pivotGroundedExec, endAfter, wmcAfter,
    pivotGroundedOf] at h ⊢
  refine pivotGroundedOf_mono F3 hT _ (fun _ _ _ hx => hx) (fun u hu p hpm => ?_)
    (fun _ _ _ hx => by simp at hx) F3.base.n v hv h
  · exact ⟨wmaxCntArr_fst_lt F3 _ _ _ u hu p hpm, p, hpm, rfl, fun _ hx => hx⟩

/-- `.witness` on a projection only adds `Grounded` cells (`Pivot.grounded_mono`). -/
theorem pivotWitness_grounded_mono (F3 : Facts3) (hT : F3.base.Topo) (k target v : Nat)
    (hv : v < F3.base.n) (h : geta (groundedExec F3) v = true) :
    geta (pivotGroundedExec F3 (.witness k target)) v = true := by
  simp only [groundedExec, groundedOf_eq_pivotGroundedOf, pivotGroundedExec, endAfter, wmcAfter,
    pivotGroundedOf] at h ⊢
  refine pivotGroundedOf_mono F3 hT _ (fun u k' hu hk' => ?_) (fun u hu p hpm => ?_)
    (fun _ _ _ hx => by simp at hx) F3.base.n v hv h
  · simp only [geta_tab _ _ hu]
    split
    · exact List.mem_cons_of_mem _ hk'
    · exact hk'
  · exact ⟨wmaxCntArr_fst_lt F3 _ _ _ u hu p hpm, p, hpm, rfl, fun _ hx => hx⟩

/-- `.withdraw` only removes `Grounded` cells (`Pivot.grounded_mono`, read the other way). -/
theorem pivotWithdraw_grounded_anti (F3 : Facts3) (hT : F3.base.Topo) (k target vid v : Nat)
    (hv : v < F3.base.n) (h : geta (pivotGroundedExec F3 (.withdraw k target vid)) v = true) :
    geta (groundedExec F3) v = true := by
  simp only [groundedExec, groundedOf_eq_pivotGroundedOf, pivotGroundedExec, endAfter, wmcAfter,
    pivotGroundedOf] at h ⊢
  refine pivotGroundedOf_mono F3 hT _ (fun _ _ _ hx => hx) (fun u hu p hpm => ?_)
    (fun _ _ _ hx => by simp [extraAttestKey] at hx) F3.base.n v hv h
  · simp only [geta_tab _ _ hu] at hpm
    by_cases hud : (u == target)
    · simp only [hud, ↓reduceIte, List.mem_map] at hpm
      obtain ⟨q, hqm, rfl⟩ := hpm
      refine ⟨wmaxCntArr_fst_lt F3 _ _ _ u hu q hqm, q, hqm, rfl, fun x hx => ?_⟩
      split at hx
      · exact (List.mem_filter.mp hx).1
      · exact hx
    · simp only [hud, Bool.false_eq_true, ↓reduceIte] at hpm
      exact ⟨wmaxCntArr_fst_lt F3 _ _ _ u hu p hpm, p, hpm, rfl, fun _ hx => hx⟩

/-! ## Exact post-act `Grounded` fixed-point characterization & cascade -/

/-- Post-act `GΦ` operator over `Fin F3.base.n` (`Vars1/Pivot.lean`). -/
def PivotΦ (F3 : Facts3) (hS : F3.scopeTip < F3.base.n) (act : PivotAct)
    (G : Fin F3.base.n → Prop) (v : Fin F3.base.n) : Prop :=
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  let endArr' := endAfter F3 endArr act
  let wmc' := wmcAfter F3 lv invV endArr wmc act
  let extra := extraAttestKey F3 act
  Live (pass3In F3 hS) v ∧
  (∀ d ∈ (world3 F3).info v |>.relies, G d) ∧
  match (F3.cell3 v.val).schema with
  | .metaSchema | .scope => (F3.base.cell v.val).authorized = true
  | .projection => projMetB F3 endArr' v.val = true
  | .contract | .decision | .question =>
      ∃ E : List Nat, (world3 F3).quorum E (evalPol (world3 F3) (pass3In F3 hS) v) = true ∧
        ∀ k ∈ E, k ∈ extra v.val ∨
          ∃ p ∈ geta wmc' v.val, ∃ hlt : p.1 < F3.base.n, G ⟨p.1, hlt⟩ ∧ k ∈ p.2
  | _ => True

theorem PivotΦ_mono (F3 : Facts3) (hS : F3.scopeTip < F3.base.n) (act : PivotAct) :
    Mono (PivotΦ F3 hS act) := by
  intro S T hST v ⟨hl, hr, hk⟩
  refine ⟨hl, fun d hd => hST d (hr d hd), ?_⟩
  cases hsch : (F3.cell3 v.val).schema <;> simp only [hsch] at hk ⊢
  case metaSchema | scope | projection => exact hk
  case contract | decision | question =>
    obtain ⟨E, hq, hE⟩ := hk
    refine ⟨E, hq, fun k hk' => ?_⟩
    rcases hE k hk' with h | ⟨p, hpm, hlt, hg, hkp⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hpm, hlt, hST ⟨p.1, hlt⟩ hg, hkp⟩
  all_goals trivial

theorem pivotGrounded_iter (F3 : Facts3) (hS : F3.scopeTip < F3.base.n) (act : PivotAct) :
    (∀ k, Sub (iter (PivotΦ F3 hS act) k) (iter (PivotΦ F3 hS act) (k + 1))) ∧
    (∀ v, iter (PivotΦ F3 hS act) (F3.base.n + 1) v ↔ iter (PivotΦ F3 hS act) F3.base.n v) ∧
    (∀ v, iter (PivotΦ F3 hS act) F3.base.n v ↔ lfp (PivotΦ F3 hS act) v) :=
  iter_reaches_lfp (jacobi_round (PivotΦ_mono F3 hS act))

theorem wmcAfter_fst_lt (F3 : Facts3) (lv : Array Bool) (invV : List Nat)
    (endArr : Array (List Nat)) (act : PivotAct) :
    let wmc := wmaxCntArr F3 invV endArr (wmaxArr F3 lv)
    ∀ v, v < F3.base.n → ∀ p ∈ geta (wmcAfter F3 lv invV endArr wmc act) v, p.1 < F3.base.n := by
  intro wmc v hv p hpm
  have hbase : ∀ q ∈ geta wmc v, q.1 < F3.base.n := wmaxCntArr_fst_lt F3 lv invV endArr v hv
  cases act with
  | attest _ _ | witness _ _ | other _ _ => exact hbase p hpm
  | withdraw k target vid =>
      simp only [wmcAfter, geta_tab _ _ hv] at hpm
      split at hpm
      · obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hpm
        exact hbase q hqm
      · exact hbase p hpm
  | cosign k target =>
      simp only [wmcAfter, geta_tab _ _ hv] at hpm
      split at hpm
      · obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hpm
        split at hqm
        · obtain ⟨r, hrm, rfl⟩ := List.mem_map.mp hqm
          exact hbase r hrm
        · exact hbase q hqm
      · split at hpm
        · obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hpm
          exact hbase q hqm
        · exact hbase p hpm

section PivotGroundedProof

variable {F3 : Facts3} (hT : F3.base.Topo) (hX : F3.base.Excl) (hV : F3.Valid)

include hT hX in
theorem pivotGStep_iff (act : PivotAct) (G : Array Bool) (v : Fin F3.base.n) :
    let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
    let ls := liveScopesArr F3 lv
    let endArr := endorsersArr F3 ls
    let invV := invalidVerdicts F3 lv
    let wm := wmaxArr F3 lv
    let wmc := wmaxCntArr F3 invV endArr wm
    pivotGStep F3 lv (endAfter F3 endArr act) (wmcAfter F3 lv invV endArr wmc act)
      (extraAttestKey F3 act) G v.val = true ↔
      PivotΦ F3 hV.scopeTip act (fun c => geta G c.val = true) v := by
  intro lv ls endArr invV wm wmc
  let endArr' := endAfter F3 endArr act
  let wmc' := wmcAfter F3 lv invV endArr wmc act
  let extra := extraAttestKey F3 act
  have hlv' : geta lv v.val = true ↔ Live (pass3In F3 hV.scopeTip) v := liveArr_iff hT hX hV v
  simp only [pivotGStep, PivotΦ, Bool.and_eq_true, List.all_eq_true, and_assoc]
  rw [hlv']
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h d hd
      exact h d.val ((mem_finList F3.base).1 hd)
    · intro h d hd
      have hdn : d < F3.base.n := Nat.lt_trans (hT.relies v.val d hd) v.isLt
      exact h ⟨d, hdn⟩ ((mem_finList F3.base).2 hd)
  · cases hsch : (F3.cell3 v.val).schema
    case metaSchema | scope | projection => rfl
    case contract | decision | question =>
      rw [← evalPol3_eq hV v]
      let keys := extra v.val ++ ((geta wmc' v.val).filter fun p => geta G p.1).flatMap Prod.snd
      have hmem : ∀ k, k ∈ keys ↔ k ∈ extra v.val ∨
          ∃ p ∈ geta wmc' v.val, ∃ hlt : p.1 < F3.base.n, geta G p.1 = true ∧ k ∈ p.2 := by
        intro k
        simp only [keys, List.mem_append, List.mem_flatMap, List.mem_filter]
        constructor
        · rintro (he | ⟨p, ⟨hpm, hgp⟩, hkp⟩)
          · exact Or.inl he
          · exact Or.inr ⟨p, hpm, wmcAfter_fst_lt F3 lv invV endArr act v.val v.isLt p hpm, hgp, hkp⟩
        · rintro (he | ⟨p, hpm, _, hgp, hkp⟩)
          · exact Or.inl he
          · exact Or.inr ⟨p, ⟨hpm, hgp⟩, hkp⟩
      constructor
      · intro hq
        exact ⟨keys, hq, fun k hk => (hmem k).1 hk⟩
      · rintro ⟨E, hq, hE⟩
        exact quorumP3_mono F3 E keys (evalPol3 F3 v.val) (fun k hk => (hmem k).2 (hE k hk)) hq
    all_goals simp

include hT hX in
theorem pivotGRepeat_corr (act : PivotAct) :
    let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
    let ls := liveScopesArr F3 lv
    let endArr := endorsersArr F3 ls
    let invV := invalidVerdicts F3 lv
    let wm := wmaxArr F3 lv
    let wmc := wmaxCntArr F3 invV endArr wm
    ∀ k, (fun v : Fin F3.base.n =>
      geta (Nat.repeat (pivotGRound F3 lv (endAfter F3 endArr act)
        (wmcAfter F3 lv invV endArr wmc act) (extraAttestKey F3 act)) k
        (tab F3.base.n fun _ => false)) v.val = true) =
      iter (PivotΦ F3 hV.scopeTip act) k
  | 0 => by
      funext v
      simp [Nat.repeat, iter, geta_tab _ _ v.isLt]
  | k + 1 => by
      funext v
      have ih := pivotGRepeat_corr act k
      simp only [Nat.repeat, pivotGRound, geta_tab _ _ v.isLt, iter]
      rw [← ih]
      exact propext (pivotGStep_iff hT hX hV act _ v)

include hT hX in
/-- **`pivotGroundedExec` equals the post-act least fixed point `lfp (PivotΦ ... act)`.** -/
theorem pivotGrounded_correct (act : PivotAct) (v : Fin F3.base.n) :
    geta (pivotGroundedExec F3 act) v.val = true ↔ lfp (PivotΦ F3 hV.scopeTip act) v := by
  have h := congrFun (pivotGRepeat_corr hT hX hV act F3.base.n) v
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  show geta (Nat.repeat (pivotGRound F3 lv (endAfter F3 endArr act)
    (wmcAfter F3 lv invV endArr wmc act) (extraAttestKey F3 act)) F3.base.n
    (tab F3.base.n fun _ => false)) v.val = true ↔ lfp (PivotΦ F3 hV.scopeTip act) v
  rw [h]
  exact (pivotGrounded_iter F3 hV.scopeTip act).2.2 v

include hT hX in
/-- **Single-act cascade (`Pivot.decisive_cascade_grounded`).** If `u` is Grounded after `.attest k t`
and each `d ∈ S` satisfies `PivotΦ` assuming `u` and previously-Grounded cells, then every `d ∈ S` is
Grounded after `.attest k t`. -/
theorem pivotAttest_cascade_grounded (k t : Nat) {u : Fin F3.base.n}
    (hu : geta (pivotGroundedExec F3 (.attest k t)) u.val = true)
    {S : List (Fin F3.base.n)}
    (hS : ∀ d ∈ S, PivotΦ F3 hV.scopeTip (.attest k t)
      (fun c => c = u ∨ geta (groundedExec F3) c.val = true) d) :
    ∀ d ∈ S, geta (pivotGroundedExec F3 (.attest k t)) d.val = true := by
  have hu' : lfp (PivotΦ F3 hV.scopeTip (.attest k t)) u :=
    (pivotGrounded_correct hT hX hV (.attest k t) u).1 hu
  have hsub : Sub (fun c => c = u ∨ geta (groundedExec F3) c.val = true)
      (lfp (PivotΦ F3 hV.scopeTip (.attest k t))) := by
    intro c hc
    rcases hc with rfl | hg
    · exact hu'
    · exact (pivotGrounded_correct hT hX hV (.attest k t) c).1
        (pivotAttest_grounded_mono F3 hT k t c.val c.isLt hg)
  intro d hd
  exact (pivotGrounded_correct hT hX hV (.attest k t) d).2
    ((lfp_fixed (PivotΦ_mono F3 hV.scopeTip (.attest k t)) d).mp
      (PivotΦ_mono F3 hV.scopeTip (.attest k t) _ _ hsub d (hS d hd)))

end PivotGroundedProof

end Vars1.Exec