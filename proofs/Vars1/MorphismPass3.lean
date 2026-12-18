import Vars1.Morphism
import Vars1.Reader

/-!
# Two scopes across Pass 3 and Grounded (`test_127`, `test_128`)

`Morphism.lean` ends at Pass 2 (`Active`, `Stale`). This module extends cross-scope correspondence
to Pass 3 (`Settled`) and hereditary validity (`Grounded`):

* A shared contract, decision, or question carrying its own evaluator policy (`customPol = some p`)
  reads the same policy in importing scope `A` as in source scope `B`, regardless of `A`'s admission
  policy (`cross_evalPol_own`).
* Because withdrawals (`Withdrawn`) and witness endorsers (`witnessEndorsers`) depend on verdicts
  carrying the target policy's keys rather than `A`'s own cross-seals (`test_128`), `InWmax`,
  `Withdrawn`, `Counts`, and `Settled` agree across scopes whenever both hold the judging verdicts
  and the frame is live alike (`cross_inWmax_iff`, `cross_withdrawn_iff`, `cross_counts_iff`,
  `cross_settled_faithful`), and likewise `Grounded` on a `relies` + `wmax`-closed frame
  (`cross_grounded_faithful`).
* A decision falling back to the governing scope's admission policy (`customPol = none`,
  `test_127`'s `fall`) breaks the premise and diverges (`cross_fallback_settled_diverges`).
-/

set_option linter.unusedSectionVars false

namespace Vars1

section CrossPass3

variable {C K P : Type} [DecidableEq C] [DecidableEq K]

/-- Two worlds sharing the byte-level content of cells and agreeing on quorum evaluation for shared
policy identifiers (`SameBytes` plus Pass 3 / `relies` fields). -/
structure SameBytes3 (W₁ W₂ : World C K P) extends SameBytes W₁ W₂ where
  relies : ∀ c, (W₁.info c).relies = (W₂.info c).relies
  attests : ∀ c, (W₁.info c).attests = (W₂.info c).attests
  payload : ∀ c, (W₁.info c).payload = (W₂.info c).payload
  customPol : ∀ c, (W₁.info c).customPol = (W₂.info c).customPol
  quorum : ∀ E p, W₁.quorum E p = W₂.quorum E p

theorem SameBytes3.symm {W₁ W₂ : World C K P} (h : SameBytes3 W₁ W₂) : SameBytes3 W₂ W₁ where
  invalidates := fun c => (h.invalidates c).symm
  retires := fun c => (h.retires c).symm
  supersedes := fun c => (h.supersedes c).symm
  schema := fun c => (h.schema c).symm
  verdictInvalid := fun c => (h.verdictInvalid c).symm
  relies := fun c => (h.relies c).symm
  attests := fun c => (h.attests c).symm
  payload := fun c => (h.payload c).symm
  customPol := fun c => (h.customPol c).symm
  quorum := fun E p => (h.quorum E p).symm

/-- Cross-scope Pass 3 frame hypothesis for an evaluated cell `d` carrying its own policy. -/
structure CrossPass3Reads (W₁ W₂ : World C K P) (X₁ X₂ : Pass3In C K P)
    (cells₁ cells₂ : List C) (Pr : C → Prop) (d : C) : Prop where
  self : Pr d
  ownPol : (W₁.info d).customPol ≠ none
  live : ∀ c, Pr c → (Live X₁ c ↔ Live X₂ c)
  verdict : X₂.verdict = X₁.verdict
  req : X₂.req = X₁.req
  expected : X₂.expectedSchema = X₁.expectedSchema
  replay : ∀ c v, Pr v → (X₁.replayOK c v ↔ X₂.replayOK c v)
  judges : ∀ c, Judges W₁ X₁ d c → (c ∈ cells₁ ↔ c ∈ cells₂) ∧
    (c ∈ cells₁ → Pr c ∧ ∀ k, k ∈ witnessEndorsers W₁ X₁ c ↔ k ∈ witnessEndorsers W₂ X₂ c)
  named : ∀ w c, d ∈ (W₁.info w).attests → w ∈ cells₁ → (X₁.verdict w).witness = some c → Pr c

theorem cross_judges_iff (sb : SameBytes3 W₁ W₂) (hv : X₂.verdict = X₁.verdict) {d c : C} :
    Judges W₁ X₁ d c ↔ Judges W₂ X₂ d c := by
  simp only [Judges, sb.attests, sb.schema c, sb.payload c, hv]

theorem CrossPass3Reads.symm {W₁ W₂ : World C K P} {X₁ X₂ : Pass3In C K P}
    {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (sb : SameBytes3 W₁ W₂) (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) :
    CrossPass3Reads W₂ W₁ X₂ X₁ cells₂ cells₁ Pr d where
  self := h.self
  ownPol := by rw [← sb.customPol d]; exact h.ownPol
  live := fun c hc => (h.live c hc).symm
  verdict := h.verdict.symm
  req := h.req.symm
  expected := h.expected.symm
  replay := fun c v hv => (h.replay c v hv).symm
  judges := fun c hj => by
    obtain ⟨hm, hr⟩ := h.judges c ((cross_judges_iff sb h.verdict).mpr hj)
    refine ⟨hm.symm, fun hc₂ => ?_⟩
    obtain ⟨hp, he⟩ := hr (hm.mpr hc₂)
    exact ⟨hp, fun k => (he k).symm⟩
  named := fun w c ha hw hwc => by
    have ha₁ : d ∈ (W₁.info w).attests := by rwa [sb.attests w]
    have hw₁ : w ∈ cells₁ := (h.judges w (Or.inl ha₁)).1.mpr hw
    rw [h.verdict] at hwc
    exact h.named w c ha₁ hw₁ hwc

theorem cross_evaluated_iff (sb : SameBytes3 W₁ W₂) {d : C} :
    Evaluated W₁ d ↔ Evaluated W₂ d := by
  simp only [Evaluated, sb.schema d]

/-- A shared contract, decision, or question with its own evaluator policy reads the exact same
policy in both scopes, independent of `scopeTip`. -/
theorem cross_evalPol_own (sb : SameBytes3 W₁ W₂) {X₁ X₂ : Pass3In C K P} {d : C}
    (hev : Evaluated W₁ d) (hown : (W₁.info d).customPol ≠ none) :
    evalPol W₁ X₁ d = evalPol W₂ X₂ d := by
  unfold evalPol
  cases hcp : (W₁.info d).customPol with
  | none => exact absurd hcp hown
  | some p =>
      have hcp₂ : (W₂.info d).customPol = some p := by rw [← sb.customPol d]; exact hcp
      have hsch : (W₂.info d).schema = (W₁.info d).schema := (sb.schema d).symm
      rcases hev with hs | hs | hs <;>
        simp [hs, hsch, hcp₂]

theorem cross_inWmax_sub (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) {w : C}
    (hin : InWmax W₁ X₁ cells₁ d w) : InWmax W₂ X₂ cells₂ d w := by
  obtain ⟨hc, hl, ha, hm⟩ := hin
  obtain ⟨hmem, hr⟩ := h.judges w (Or.inl ha)
  obtain ⟨hpw, -⟩ := hr hc
  have ha₂ : d ∈ (W₂.info w).attests := by rwa [← sb.attests w]
  refine ⟨hmem.mp hc, (h.live w hpw).mp hl, ha₂, ?_⟩
  rw [← sb.schema d, ← sb.schema w, ← sb.payload w, h.verdict, h.req, h.expected]
  cases hs : (W₁.info d).schema <;> simp only [hs] at hm ⊢ <;> try exact hm
  all_goals
    obtain ⟨h1, h2, h3⟩ := hm
    refine ⟨h1, h2, ?_⟩
    cases hq : X₁.req d <;> simp only [hq] at h3 ⊢
    · exact h3
    · obtain ⟨h4, c, hwc, hlc, hok⟩ := h3
      exact ⟨h4, c, hwc, (h.live c (h.named w c ha hc hwc)).mp hlc, (h.replay c d h.self).mp hok⟩

/-- Witness candidate sets `W_max(d)` agree across two scopes sharing `CrossPass3Reads`. -/
theorem cross_inWmax_iff (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) (w : C) :
    InWmax W₁ X₁ cells₁ d w ↔ InWmax W₂ X₂ cells₂ d w :=
  ⟨cross_inWmax_sub sb h, cross_inWmax_sub sb.symm (h.symm sb)⟩

theorem cross_withdrawn_sub (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) {w : C}
    (ha : d ∈ (W₁.info w).attests) {k : K}
    (hwd : Withdrawn W₁ X₁ cells₁ d w k) : Withdrawn W₂ X₂ cells₂ d w k := by
  obtain ⟨b, hb, hlb, hsb, hor, hinv, hver, hk⟩ := hwd
  have hj : Judges W₁ X₁ d b := Or.inr ⟨hsb, hinv, hor.imp id fun hh => ⟨w, ha, hh.1, hh.2⟩⟩
  obtain ⟨hmem, hr⟩ := h.judges b hj
  obtain ⟨hpb, he⟩ := hr hb
  refine ⟨b, hmem.mp hb, (h.live b hpb).mp hlb, ?_, ?_, ?_, ?_, (he k).mp hk⟩
  · rw [← sb.schema b]; exact hsb
  · rwa [← sb.payload b, h.verdict]
  · rwa [h.verdict]
  · rwa [h.verdict]

/-- Endorsement withdrawals agree across two scopes sharing `CrossPass3Reads`. -/
theorem cross_withdrawn_iff (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) {w : C}
    (ha : d ∈ (W₁.info w).attests) (k : K) :
    Withdrawn W₁ X₁ cells₁ d w k ↔ Withdrawn W₂ X₂ cells₂ d w k :=
  ⟨cross_withdrawn_sub sb h ha, cross_withdrawn_sub sb.symm (h.symm sb) (by rwa [← sb.attests w])⟩

/-- Counted endorsement keys through witness `w` agree across scopes. -/
theorem cross_counts_iff (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) {w : C}
    (ha : d ∈ (W₁.info w).attests) (hc : w ∈ cells₁) (k : K) :
    Counts W₁ X₁ cells₁ d w k ↔ Counts W₂ X₂ cells₂ d w k := by
  obtain ⟨-, hr⟩ := h.judges w (Or.inl ha)
  obtain ⟨-, he⟩ := hr hc
  have hwd := cross_withdrawn_iff sb h ha k
  unfold Counts
  rw [he k, ← sb.schema d]
  cases hs : (W₁.info d).schema <;> first | exact Iff.rfl | rw [hwd]

theorem cross_counted_iff (sb : SameBytes3 W₁ W₂)
    {wmax₁ wmax₂ : C → List C} {cnt₁ cnt₂ : C → C → List K}
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (hw₁ : WmaxFaithful W₁ X₁ cells₁ wmax₁) (hc₁ : CntFaithful W₁ X₁ cells₁ cnt₁)
    (hw₂ : WmaxFaithful W₂ X₂ cells₂ wmax₂) (hc₂ : CntFaithful W₂ X₂ cells₂ cnt₂)
    (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) (k : K) :
    k ∈ (wmax₁ d).flatMap (cnt₁ d) ↔ k ∈ (wmax₂ d).flatMap (cnt₂ d) := by
  constructor
  · intro hk
    obtain ⟨w, hin, hcw⟩ := List.mem_flatMap.mp hk
    have hI := (hw₁ d w).mp hin
    exact List.mem_flatMap.mpr ⟨w, (hw₂ d w).mpr ((cross_inWmax_iff sb h w).mp hI),
      (hc₂ d w k).mpr ((cross_counts_iff sb h hI.2.2.1 hI.1 k).mp ((hc₁ d w k).mp hcw))⟩
  · intro hk
    obtain ⟨w, hin, hcw⟩ := List.mem_flatMap.mp hk
    have hI₂ := (hw₂ d w).mp hin
    have hI₁ := (cross_inWmax_iff sb h w).mpr hI₂
    exact List.mem_flatMap.mpr ⟨w, (hw₁ d w).mpr hI₁,
      (hc₁ d w k).mpr ((cross_counts_iff sb h hI₁.2.2.1 hI₁.1 k).mpr ((hc₂ d w k).mp hcw))⟩

/-- **`Settled` is faithful across scopes for a cell carrying its own policy.**
No cross-seals are needed on verdicts or checkpoints for an own-policy evaluator (`test_128`). -/
theorem cross_settled_faithful (sb : SameBytes3 W₁ W₂) (hext : QuorumExt W₁)
    {wmax₁ wmax₂ : C → List C} {cnt₁ cnt₂ : C → C → List K}
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C} {Pr : C → Prop} {d : C}
    (hw₁ : WmaxFaithful W₁ X₁ cells₁ wmax₁) (hc₁ : CntFaithful W₁ X₁ cells₁ cnt₁)
    (hw₂ : WmaxFaithful W₂ X₂ cells₂ wmax₂) (hc₂ : CntFaithful W₂ X₂ cells₂ cnt₂)
    (hev : Evaluated W₁ d) (h : CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr d) :
    Settled W₁ X₁ wmax₁ cnt₁ d ↔ Settled W₂ X₂ wmax₂ cnt₂ d := by
  have hq := hext _ _ (evalPol W₁ X₁ d) (cross_counted_iff sb hw₁ hc₁ hw₂ hc₂ h)
  have hp : evalPol W₁ X₁ d = evalPol W₂ X₂ d := cross_evalPol_own sb hev h.ownPol
  have hl := h.live d h.self
  unfold Settled
  rw [← sb.schema d, ← sb.quorum _ (evalPol W₂ X₂ d), ← hp, ← hq, hl]
  rcases hev with hs | hs | hs <;> simp only [hs]

theorem cross_grounded_sub (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {wmax₁ wmax₂ : C → List C} {cnt₁ cnt₂ : C → C → List K} {Pr : C → Prop}
    (hlive : ∀ v, Pr v → Live X₁ v → Live X₂ v)
    (hrel : ∀ v, Pr v → ∀ u ∈ (W₁.info v).relies, Pr u)
    (hauth : ∀ v, Pr v → X₁.authorized v → X₂.authorized v)
    (hpol : ∀ v, Pr v → Evaluated W₁ v → evalPol W₁ X₁ v = evalPol W₂ X₂ v)
    (hwit : ∀ v, Pr v → ∀ w ∈ wmax₁ v, Pr w ∧ w ∈ wmax₂ v ∧ ∀ k ∈ cnt₁ v w, k ∈ cnt₂ v w)
    (hproj : ∀ v, Pr v → (W₁.info v).schema = .projection → ProjMet W₁ X₁ v → ProjMet W₂ X₂ v) :
    ∀ v, Pr v → Grounded W₁ X₁ wmax₁ cnt₁ v → Grounded W₂ X₂ wmax₂ cnt₂ v := by
  have hpre : Sub (GΦ W₁ X₁ wmax₁ cnt₁ (fun v => Pr v → Grounded W₂ X₂ wmax₂ cnt₂ v))
      (fun v => Pr v → Grounded W₂ X₂ wmax₂ cnt₂ v) := by
    rintro v ⟨hl, hr, hk⟩ hv
    refine (grounded_fixed W₂ X₂ wmax₂ cnt₂ v).mp
      ⟨hlive v hv hl, fun u hu => hr u (by rwa [sb.relies v]) (hrel v hv u (by rwa [sb.relies v])), ?_⟩
    have key : (∃ E : List K, W₁.quorum E (evalPol W₁ X₁ v) = true ∧
          ∀ k ∈ E, ∃ w ∈ wmax₁ v, (Pr w → Grounded W₂ X₂ wmax₂ cnt₂ w) ∧ k ∈ cnt₁ v w) →
        Evaluated W₁ v →
        ∃ E : List K, W₂.quorum E (evalPol W₂ X₂ v) = true ∧
          ∀ k ∈ E, ∃ w ∈ wmax₂ v, Grounded W₂ X₂ wmax₂ cnt₂ w ∧ k ∈ cnt₂ v w := by
      rintro ⟨E, hq, hE⟩ hev
      refine ⟨E, by rw [← sb.quorum E (evalPol W₂ X₂ v), ← hpol v hv hev]; exact hq, fun k hk' => ?_⟩
      obtain ⟨w, hw, hg, hcw⟩ := hE k hk'
      obtain ⟨hpw, hw₂, hcw₂⟩ := hwit v hv w hw
      exact ⟨w, hw₂, hg hpw, hcw₂ k hcw⟩
    rw [← sb.schema v]
    cases hs : (W₁.info v).schema <;> simp only [hs] at hk ⊢
    case metaSchema => exact hauth v hv hk
    case scope => exact hauth v hv hk
    case projection => exact hproj v hv hs hk
    case contract => exact key hk (Or.inl hs)
    case decision => exact key hk (Or.inr (Or.inl hs))
    case question => exact key hk (Or.inr (Or.inr hs))
    all_goals trivial
  intro v hv hg
  exact grounded_least W₁ X₁ wmax₁ cnt₁ _ hpre v hg hv

/-- **`Grounded` is faithful across scopes** on a `relies`- and `wmax`-closed frame `Pr` whose
cells are live and Authorized alike, whose projections meet `ProjMet` alike, and whose evaluated
members carry `CrossPass3Reads`. -/
theorem cross_grounded_faithful (sb : SameBytes3 W₁ W₂)
    {X₁ X₂ : Pass3In C K P} {cells₁ cells₂ : List C}
    {wmax₁ wmax₂ : C → List C} {cnt₁ cnt₂ : C → C → List K} {Pr : C → Prop}
    (hw₁ : WmaxFaithful W₁ X₁ cells₁ wmax₁) (hc₁ : CntFaithful W₁ X₁ cells₁ cnt₁)
    (hw₂ : WmaxFaithful W₂ X₂ cells₂ wmax₂) (hc₂ : CntFaithful W₂ X₂ cells₂ cnt₂)
    (hlive : ∀ v, Pr v → (Live X₁ v ↔ Live X₂ v))
    (hrel : ∀ v, Pr v → ∀ u ∈ (W₁.info v).relies, Pr u)
    (hauth : ∀ v, Pr v → (X₁.authorized v ↔ X₂.authorized v))
    (hup : ∀ v, Pr v → ∀ w, InWmax W₁ X₁ cells₁ v w → Pr w)
    (hreads : ∀ v, Pr v → Evaluated W₁ v → CrossPass3Reads W₁ W₂ X₁ X₂ cells₁ cells₂ Pr v)
    (hproj : ∀ v, Pr v → (W₁.info v).schema = .projection → (ProjMet W₁ X₁ v ↔ ProjMet W₂ X₂ v))
    {v : C} (hv : Pr v) :
    Grounded W₁ X₁ wmax₁ cnt₁ v ↔ Grounded W₂ X₂ wmax₂ cnt₂ v := by
  have hnone₁ : ∀ u w, ¬ Evaluated W₁ u → ¬ InWmax W₁ X₁ cells₁ u w := by
    rintro u w hne ⟨-, -, -, hm⟩
    cases hs : (W₁.info u).schema <;> simp only [hs] at hm
    case contract => exact hne (Or.inl hs)
    case decision => exact hne (Or.inr (Or.inl hs))
    case question => exact hne (Or.inr (Or.inr hs))
  have hnone₂ : ∀ u w, ¬ Evaluated W₂ u → ¬ InWmax W₂ X₂ cells₂ u w := by
    rintro u w hne ⟨-, -, -, hm⟩
    cases hs : (W₂.info u).schema <;> simp only [hs] at hm
    case contract => exact hne (Or.inl hs)
    case decision => exact hne (Or.inr (Or.inl hs))
    case question => exact hne (Or.inr (Or.inr hs))
  constructor
  · refine cross_grounded_sub sb (fun u hu => (hlive u hu).mp) hrel (fun u hu => (hauth u hu).mp)
      (fun u hu he => cross_evalPol_own sb he (hreads u hu he).ownPol) (fun u hu w hwm => ?_)
      (fun u hu hp => (hproj u hu hp).mp) v hv
    have hin₁ := (hw₁ u w).mp hwm
    by_cases he : Evaluated W₁ u
    · have hr := hreads u hu he
      exact ⟨hup u hu w hin₁, (hw₂ u w).mpr ((cross_inWmax_iff sb hr w).mp hin₁),
        fun k hck => (hc₂ u w k).mpr ((cross_counts_iff sb hr hin₁.2.2.1 hin₁.1 k).mp ((hc₁ u w k).mp hck))⟩
    · exact absurd hin₁ (hnone₁ u w he)
  · refine cross_grounded_sub sb.symm (fun u hu => (hlive u hu).mpr)
      (fun u hu x hx => hrel u hu x (by rwa [sb.relies u]))
      (fun u hu => (hauth u hu).mpr)
      (fun u hu he => (cross_evalPol_own sb ((cross_evaluated_iff sb).mpr he)
        (hreads u hu ((cross_evaluated_iff sb).mpr he)).ownPol).symm)
      (fun u hu w hwm => ?_)
      (fun u hu hp => (hproj u hu (by rw [sb.schema u]; exact hp)).mpr) v hv
    have hin₂ := (hw₂ u w).mp hwm
    by_cases he₂ : Evaluated W₂ u
    · have he₁ := (cross_evaluated_iff sb).mpr he₂
      have hr := hreads u hu he₁
      have hin₁ := (cross_inWmax_iff sb hr w).mpr hin₂
      exact ⟨hup u hu w hin₁, (hw₁ u w).mpr hin₁,
        fun k hck => (hc₁ u w k).mpr ((cross_counts_iff sb hr hin₁.2.2.1 hin₁.1 k).mpr ((hc₂ u w k).mp hck))⟩
    · exact absurd hin₂ (hnone₂ u w he₂)

end CrossPass3

/-! ## Constructive fallback separation (`test_127`'s `fall`) -/

section FallbackCounterexample

/-- A decision with `customPol = none` falls back to `scopeTip`'s admission policy: even when source
`B` and importer `A` share identical cell bytes, liveness, verdicts, and endorsers (`B`'s key), `d` is
`Settled` in `B` and not `Settled` in `A`. So `CrossPass3Reads.ownPol` cannot be dropped. -/
theorem cross_fallback_settled_diverges :
    ∃ (W_B W_A : World Nat Nat Nat) (X_B X_A : Pass3In Nat Nat Nat)
      (wmax : Nat → List Nat) (cnt : Nat → Nat → List Nat) (d : Nat),
      SameBytes3 W_B W_A ∧
      (∀ c, Live X_B c ↔ Live X_A c) ∧
      X_A.verdict = X_B.verdict ∧
      (∀ c k, k ∈ witnessEndorsers W_B X_B c ↔ k ∈ witnessEndorsers W_A X_A c) ∧
      Settled W_B X_B wmax cnt d ∧ ¬ Settled W_A X_A wmax cnt d := by
  let infoFn : Nat → Nat → CellInfo Nat Nat := fun polTip c =>
    if c == 0 then
      { schema := .scope, isLocal := true, origin := 0, slotName := 0, relies := [], attests := [],
        supersedes := [], retires := [], invalidates := [], refs := [], payload := none,
        ownerPol := false, customPol := none, verdictInvalid := false, pol0 := polTip, pol1 := polTip }
    else if c == 1 then
      { schema := .decision, isLocal := false, origin := 0, slotName := 1, relies := [], attests := [],
        supersedes := [], retires := [], invalidates := [], refs := [], payload := none,
        ownerPol := true, customPol := none, verdictInvalid := false, pol0 := 0, pol1 := 0 }
    else
      { schema := .verdict, isLocal := false, origin := 0, slotName := 2, relies := [], attests := [1],
        supersedes := [], retires := [], invalidates := [], refs := [1], payload := some 1,
        ownerPol := false, customPol := none, verdictInvalid := false, pol0 := 0, pol1 := 0 }
  let qm : List Nat → Nat → Bool := fun ks p => ks.contains p
  let mem : Nat → Nat → Bool := fun p k => k == p
  let W_B : World Nat Nat Nat := { info := infoFn 10, member := mem, quorum := qm }
  let W_A : World Nat Nat Nat := { info := infoFn 20, member := mem, quorum := qm }
  let vd : Nat → VerdictInfo Nat := fun c =>
    { attested := c == 2, replayed := false, invalid := false, witness := none, verifier := 0 }
  let mkX : Pass3In Nat Nat Nat := {
    active := fun c => c < 3, stale := fun _ => false, authorized := fun _ => true,
    cumulative := fun _ => [], foreignEnd := fun c _ => if c == 2 then [10] else [],
    liveScopes := fun _ => [0], verdict := vd, req := fun _ => none,
    expectedSchema := fun _ => .other, replayOK := fun _ _ => False, scopeTip := 0 }
  let wmax : Nat → List Nat := fun d => if d == 1 then [2] else []
  let cnt : Nat → Nat → List Nat := fun _ w => if w == 2 then [10] else []
  refine ⟨W_B, W_A, mkX, mkX, wmax, cnt, 1, ?_, fun _ => Iff.rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩,
      fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun _ _ => rfl⟩ <;>
      · simp only [W_B, W_A, infoFn]; by_cases h0 : (c == 0) <;> simp [h0]
  · intro c k
    by_cases h0 : c = 0
    · simp [witnessEndorsers, W_B, W_A, infoFn, h0]
    · by_cases h1 : c = 1 <;> simp [witnessEndorsers, W_B, W_A, infoFn, h0, h1]
  · refine ⟨⟨by decide, by simp [mkX]⟩, ?_⟩
    simp [evalPol, W_B, infoFn, wmax, cnt, qm, mkX]
  · intro ⟨_, hq⟩
    simp [evalPol, W_A, infoFn, wmax, cnt, qm, mkX] at hq

end FallbackCounterexample

end Vars1
