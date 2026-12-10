import Vars1.ExecProof
import Vars1.ExecPass3

/-!
# Executable Pass 3 & Grounded refine the model

`settledExec`, `provisionalExec` and `groundedExec` (`Vars1/ExecPass3.lean`, compiled into
`vars1exec`) compute `Pass3.Settled`, `Pass3.Provisional` and `Grounded.Grounded` on the world
`world3 F3` / `pass3In F3 hS` that `F3 : Facts3` describes, linked to Passes 1–2 (`Active`, `Stale`)
via `pass1_correct` and `stale_correct` (`Vars1/ExecProof.lean`):

* `settled_correct` — `geta (settledExec F3) v.val = true ↔ Settled (world3 F3) (pass3In F3 hS) (wmaxFin F3) (cntFin F3) v`;
* `provisional_correct` — `geta (provisionalExec F3) v.val = true ↔ Provisional (world3 F3) (pass3In F3 hS) (wmaxFin F3) (cntFin F3) v`;
* `grounded_correct` — `geta (groundedExec F3) v.val = true ↔ Grounded (world3 F3) (pass3In F3 hS) (wmaxFin F3) (cntFin F3) v`.
-/

namespace Vars1.Exec

/-- Index bounds that the kernel input guarantees on `F3 : Facts3`. -/
structure Facts3.Valid (F3 : Facts3) : Prop where
  scopeTip : F3.scopeTip < F3.base.n
  accScope : ∀ a sf, (F3.cell3 a).accScope = some sf → sf < F3.base.n
  witness : ∀ w c, (F3.cell3 w).witness = some c → c < F3.base.n

/-- Helper: `toFin` wrapped in `Option.bind`. -/
theorem bind_toFin_eq_some {F : Facts} {p : Option Nat} {v : Fin F.n} :
    p.bind (toFin F) = some v ↔ p = some v.val := by
  cases p with
  | none => simp
  | some m =>
      simp only [Option.bind_some, toFin, Option.some.injEq]
      constructor
      · intro h; split at h <;> simp_all [Fin.ext_iff]
      · rintro rfl; simp [v.isLt]

theorem bind_toFin_isNone {F : Facts} {p : Option Nat} (hp : ∀ c, p = some c → c < F.n) :
    (p.bind (toFin F) = none) ↔ p = none := by
  cases p with
  | none => simp
  | some c =>
      have hc := hp c rfl
      simp [toFin, hc]

theorem bind_toFin_eq_bind_toFin {F : Facts} {p q : Option Nat}
    (hp : ∀ c, p = some c → c < F.n) (hq : ∀ c, q = some c → c < F.n) :
    (p.bind (toFin F) = q.bind (toFin F)) ↔ p = q := by
  cases p with
  | none =>
      cases q with
      | none => simp
      | some b =>
          have hb := hq b rfl
          simp [toFin, hb]
  | some a =>
      have ha := hp a rfl
      cases q with
      | none => simp [toFin, ha]
      | some b =>
          have hb := hq b rfl
          simp [toFin, ha, hb, Fin.ext_iff]

/-- Filter monotonicity by predicate implication. -/
theorem filter_length_le {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := filter_length_le p q h xs
      simp only [List.filter_cons]
      cases hp : p x
      · cases q x <;> simp <;> omega
      · rw [h x hp]; simp; omega

/-- The world `F3 : Facts3` describes. -/
def world3 (F3 : Facts3) : World (Fin F3.base.n) Nat Nat where
  info v :=
    let cb := F3.base.cell v.val
    let c3 := F3.cell3 v.val
    { schema := c3.schema
      isLocal := cb.isLocal
      origin := cb.origin
      slotName := 0
      relies := finList F3.base cb.relies
      attests := finList F3.base c3.attests
      supersedes := finList F3.base (cb.sup.map (·.dst))
      retires := finList F3.base (cb.ret.map (·.dst))
      invalidates := finList F3.base (cb.inv.map (·.dst))
      refs := finList F3.base cb.refs
      payload := cb.payload.bind (toFin F3.base)
      ownerPol := false
      customPol := c3.customPol
      verdictInvalid := cb.verdictInvalid
      pol0 := c3.pol0
      pol1 := 0 }
  member p k := match F3.pols[p]? with | some pol => pol.keys.contains k | none => false
  quorum E p := quorumP3 F3.pols E p

theorem quorumP3_mono (F3 : Facts3) : QuorumMono (world3 F3) := by
  intro E E' p hsub hq
  simp only [world3, quorumP3] at hq ⊢
  cases hp : F3.pols[p]? with
  | none => simp [hp] at hq
  | some pol =>
      simp only [hp, decide_eq_true_eq] at hq ⊢
      have hle := filter_length_le (fun k => E.contains k) (fun k => E'.contains k) (fun k hk => by
        rw [List.contains_iff_mem] at hk ⊢
        exact hsub k hk) pol.keys.eraseDups
      exact Nat.le_trans hq hle

theorem quorumP3_ext (F3 : Facts3) (E E' : List Nat) (p : Nat) (hiff : ∀ k, k ∈ E ↔ k ∈ E') :
    (world3 F3).quorum E p = (world3 F3).quorum E' p := by
  simp only [world3, quorumP3]
  cases hp : F3.pols[p]? with
  | none => rfl
  | some pol =>
      have hc : countIn pol.keys E = countIn pol.keys E' := by
        unfold countIn
        congr 1
        apply List.filter_congr
        intro k _
        exact Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using hiff k)
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hc])

/-- Bounds on indices returned by `stepLiveScopes` and `fill`. -/
theorem mem_fill_liveScopes_lt (F3 : Facts3) (lv : Array Bool)
    (hacc : ∀ a sf, (F3.cell3 a).accScope = some sf → sf < F3.base.n) :
    ∀ k (g : Nat → List Nat), (∀ w sf, sf ∈ g w → sf < F3.base.n) →
      ∀ x sf, sf ∈ fill (stepLiveScopes F3 lv) k g x → sf < F3.base.n
  | 0, g, hg, x, sf, h => hg x sf h
  | k + 1, g, hg, x, sf, h => by
      apply mem_fill_liveScopes_lt F3 lv hacc k _ _ x sf h
      intro w sf' hw
      simp only [upd] at hw
      split at hw
      · unfold stepLiveScopes at hw
        by_cases hloc : (F3.base.cell k).isLocal = true
        · simp [hloc] at hw
        · simp only [hloc, Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_append] at hw
          rcases hw with hd | hh
          · simp only [List.mem_filterMap] at hd
            obtain ⟨a, -, ha⟩ := hd
            split at ha
            · exact hacc a sf' ha
            · cases ha
          · simp only [List.mem_flatMap] at hh
            obtain ⟨y, -, hy⟩ := hh
            change sf' ∈ (if ((F3.base.cell y).refs.contains k && ((F3.base.cell y).origin == (F3.base.cell k).origin)) = true then
                (if k < y then g y else []) else []) at hy
            split at hy
            · split at hy
              · exact hg y sf' hy
              · cases hy
            · cases hy
      · exact hg w sf' hw

theorem mem_liveScopesArr_lt (F3 : Facts3) (lv : Array Bool)
    (hacc : ∀ a sf, (F3.cell3 a).accScope = some sf → sf < F3.base.n) {w : Fin F3.base.n} {sf : Nat}
    (h : sf ∈ geta (liveScopesArr F3 lv) w.val) : sf < F3.base.n := by
  simp only [liveScopesArr, tabFill, geta_tab _ _ w.isLt] at h
  exact mem_fill_liveScopes_lt F3 lv hacc F3.base.n _ (fun _ _ hx => by simp at hx) w.val sf h

/-- The Pass 3 inputs over `F3 : Facts3`, wired to the model's `Active` and `Stale` (`ExecProof.lean`). -/
def pass3In (F3 : Facts3) (hS : F3.scopeTip < F3.base.n) : Pass3In (Fin F3.base.n) Nat Nat :=
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let sb := sealsOn F3.base.n F3.seals
  let ls := liveScopesArr F3 lv
  { active := fun v => Active (world F3.base) (ae F3.base) (@Eff F3.base) (@Acc F3.base) (@Ret F3.base) v
    stale := fun v => Stale (inst2 F3.base) v
    authorized := fun v => (F3.base.cell v.val).authorized = true
    cumulative := fun w => cumulativeKeys sb w.val
    foreignEnd := fun w sf => foreignEndKeys F3 sb w.val sf.val
    liveScopes := fun w => finList F3.base (geta ls w.val)
    verdict := fun w =>
      let cb := F3.base.cell w.val
      let c3 := F3.cell3 w.val
      { attested := c3.attested
        replayed := c3.replayed
        invalid := cb.verdictInvalid
        witness := c3.witness.bind (toFin F3.base)
        verifier := c3.verifier }
    req := fun v => if (F3.cell3 v.val).req then some 0 else none
    expectedSchema := fun v => (F3.cell3 v.val).expectedSchema
    replayOK := fun c v => (c.val, v.val) ∈ F3.replayOK
    scopeTip := ⟨F3.scopeTip, hS⟩ }

section Proof

variable {F3 : Facts3} (hT : F3.base.Topo) (hX : F3.base.Excl) (hV : F3.Valid)

include hT hX in
theorem liveArr_iff (v : Fin F3.base.n) :
    geta (liveArr F3.base (pass1 F3.base) (stale F3.base)) v.val = true ↔
      Live (pass3In F3 hV.scopeTip) v := by
  have hp := pass1_correct hT hX
  have hs := stale_correct hT v
  simp only [liveArr, geta_tab _ _ v.isLt, Bool.and_eq_true, Bool.not_eq_true', Live, pass3In]
  constructor
  · rintro ⟨ha, hst⟩
    refine ⟨(hp.2.2 v).1 ha, fun h => by simp [hs.2 h] at hst⟩
  · rintro ⟨ha, hst⟩
    refine ⟨(hp.2.2 v).2 ha, ?_⟩
    cases hb : geta (stale F3.base) v.val
    · rfl
    · exact absurd (hs.1 hb) hst

theorem evalPol3_eq (v : Fin F3.base.n) :
    evalPol3 F3 v.val = evalPol (world3 F3) (pass3In F3 hV.scopeTip) v := by
  simp only [evalPol3, evalPol, world3, pass3In]
  cases (F3.cell3 v.val).schema <;> rfl

theorem endorsers_mem_iff (w : Fin F3.base.n) (k : Nat) :
    k ∈ geta (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) w.val ↔
      k ∈ witnessEndorsers (world3 F3) (pass3In F3 hV.scopeTip) w := by
  simp only [endorsersArr, geta_tab _ _ w.isLt, witnessEndorsers3, witnessEndorsers, world3, pass3In]
  cases hl : (F3.base.cell w.val).isLocal
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro ⟨sf, hsf, hk⟩
      have hlt := mem_liveScopesArr_lt F3 _ hV.accScope hsf
      exact ⟨⟨sf, hlt⟩, (mem_finList F3.base).2 hsf, hk⟩
    · rintro ⟨sf, hsf, hk⟩
      exact ⟨sf.val, (mem_finList F3.base).1 hsf, hk⟩
  · simp

theorem projMetB_iff (v : Fin F3.base.n) :
    projMetB F3 (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) v.val = true ↔
      ProjMet (world3 F3) (pass3In F3 hV.scopeTip) v := by
  simp only [projMetB, ProjMet, world3]
  cases (F3.cell3 v.val).customPol with
  | none => simp
  | some p =>
      exact Bool.eq_iff_iff.mp (quorumP3_ext F3 _ _ p (endorsers_mem_iff hV v))

include hT hX in
theorem inWmaxB_iff (v w : Fin F3.base.n) :
    inWmaxB F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)) v.val w.val = true ↔
      InWmax (world3 F3) (pass3In F3 hV.scopeTip) (List.finRange F3.base.n) v w := by
  simp only [inWmaxB, InWmax, List.mem_finRange, true_and, Bool.and_eq_true,
    List.contains_iff_mem, liveArr_iff hT hX hV w, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · simp only [world3, mem_finList]
  · have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
    rw [hsch]
    cases hs : (F3.cell3 v.val).schema
    case contract | decision =>
      simp only [world3, Bool.and_eq_true, beq_iff_eq, bind_toFin_eq_some, and_assoc]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      have hreq : (pass3In F3 hV.scopeTip).req v = if (F3.cell3 v.val).req then some 0 else none := rfl
      have hvw : ((pass3In F3 hV.scopeTip).verdict w).witness = (F3.cell3 w.val).witness.bind (toFin F3.base) := rfl
      have hva : ((pass3In F3 hV.scopeTip).verdict w).attested = (F3.cell3 w.val).attested := rfl
      have hvr : ((pass3In F3 hV.scopeTip).verdict w).replayed = (F3.cell3 w.val).replayed := rfl
      have hrok : ∀ c, (pass3In F3 hV.scopeTip).replayOK c v ↔ (c.val, v.val) ∈ F3.replayOK := fun _ => Iff.rfl
      rw [hreq, hvw, hva, hvr]
      cases hr : (F3.cell3 v.val).req
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Option.isNone_iff_eq_none, bind_toFin_isNone (hV.witness w.val)]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        refine and_congr Iff.rfl ?_
        cases hw : (F3.cell3 w.val).witness with
        | none => simp [Option.bind]
        | some c =>
            have hcn : c < F3.base.n := hV.witness w.val c hw
            simp only [Option.bind_some, toFin, hcn, ↓reduceDIte, Bool.and_eq_true,
              decide_eq_true_eq, and_assoc]
            constructor
            · rintro ⟨-, hlv, hok⟩
              exact ⟨⟨c, hcn⟩, rfl, (liveArr_iff hT hX hV ⟨c, hcn⟩).1 hlv, (hrok _).2 (by simpa using hok)⟩
            · rintro ⟨⟨c', hcn'⟩, hc, hlv, hok⟩
              cases hc
              exact ⟨trivial, (liveArr_iff hT hX hV ⟨c, hcn⟩).2 hlv, by simpa using (hrok _).1 hok⟩
    case question => simp [world3, pass3In]
    all_goals simp

include hT hX in
theorem wmax_faithful :
    WmaxFaithful (world3 F3) (pass3In F3 hV.scopeTip) (List.finRange F3.base.n)
      (fun v => finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) v.val)) := by
  intro v w
  simp only [wmaxArr, geta_tab _ _ v.isLt, mem_finList]
  cases hs : (F3.cell3 v.val).schema with
  | contract | decision | question =>
      simp only [List.mem_filter, List.mem_range, w.isLt, true_and]
      exact inWmaxB_iff hT hX hV v w
  | _ =>
      simp only [List.not_mem_nil, false_iff]
      intro hin
      have hbad := (inWmaxB_iff hT hX hV v w).2 hin
      simp [inWmaxB, hs] at hbad

include hT hX in
theorem mem_invalidVerdicts {b : Nat} :
    b ∈ invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)) ↔
      ∃ hb : b < F3.base.n, Live (pass3In F3 hV.scopeTip) ⟨b, hb⟩ ∧
        (F3.cell3 b).schema = .verdict ∧ (F3.base.cell b).verdictInvalid = true := by
  simp only [invalidVerdicts, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hb, ⟨hlv, hs⟩, hi⟩
    exact ⟨hb, (liveArr_iff hT hX hV ⟨b, hb⟩).1 hlv, hs, hi⟩
  · rintro ⟨hb, hlv, hs, hi⟩
    exact ⟨hb, ⟨(liveArr_iff hT hX hV ⟨b, hb⟩).2 hlv, hs⟩, hi⟩

include hT hX in
theorem withdrawnB_iff (v w : Fin F3.base.n) (k : Nat) :
    withdrawnB F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) v.val w.val k = true ↔
      Withdrawn (world3 F3) (pass3In F3 hV.scopeTip) (List.finRange F3.base.n) v w k := by
  simp only [withdrawnB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isSome_iff_exists, List.contains_iff_mem]
  constructor
  · rintro ⟨b, hb, ⟨hpay, hver⟩, hk⟩
    obtain ⟨hbn, hlb, hsb, hib⟩ := (mem_invalidVerdicts hT hX hV).1 hb
    refine ⟨⟨b, hbn⟩, List.mem_finRange _, hlb, ?_, ?_, hib, hver, ?_⟩
    · exact hsb
    · rcases hpay with hp | ⟨⟨c, hc⟩, hw⟩
      · left; exact (bind_toFin_eq_some).2 hp
      · right
        have hne : ((pass3In F3 hV.scopeTip).verdict w).witness ≠ none := by
          simp [pass3In, hc, toFin, hV.witness w.val c hc]
        have heq := (bind_toFin_eq_bind_toFin (hV.witness b) (hV.witness w.val)).2 hw
        exact ⟨hne, by simpa [pass3In] using heq⟩
    · exact (endorsers_mem_iff hV ⟨b, hbn⟩ k).1 hk
  · rintro ⟨b, -, hlb, hsb, hpay, hib, hver, hk⟩
    refine ⟨b.val, (mem_invalidVerdicts hT hX hV).2 ⟨b.isLt, hlb, hsb, hib⟩, ⟨?_, hver⟩,
      (endorsers_mem_iff hV b k).2 hk⟩
    rcases hpay with hp | ⟨hne, hw⟩
    · left; exact (bind_toFin_eq_some).1 hp
    · right
      cases hcw : (F3.cell3 w.val).witness with
      | none => simp [pass3In, hcw] at hne
      | some c =>
          exact ⟨⟨c, rfl⟩, ((bind_toFin_eq_bind_toFin (hV.witness b.val) (hV.witness w.val)).1 hw).trans hcw⟩

include hT hX in
theorem cntList_mem_iff (v w : Fin F3.base.n) (k : Nat) :
    k ∈ cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) v.val w.val ↔
      Counts (world3 F3) (pass3In F3 hV.scopeTip) (List.finRange F3.base.n) v w k := by
  have hend := endorsers_mem_iff hV w k
  unfold cntList Counts
  have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
  rw [hsch]
  cases hs : (F3.cell3 v.val).schema with
  | contract | decision =>
      simp only [List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨hk, hnw⟩
        refine ⟨hend.1 hk, fun hw => ?_⟩
        rw [← withdrawnB_iff hT hX hV v w k] at hw
        simp [hw] at hnw
      · rintro ⟨hk, hnw⟩
        refine ⟨hend.2 hk, ?_⟩
        cases hb : withdrawnB F3 _ _ v.val w.val k
        · rfl
        · exact absurd ((withdrawnB_iff hT hX hV v w k).1 hb) hnw
  | _ => simpa using hend

include hT hX in
theorem cnt_faithful :
    CntFaithful (world3 F3) (pass3In F3 hV.scopeTip) (List.finRange F3.base.n)
      (fun v w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) v.val w.val) :=
  cntList_mem_iff hT hX hV

/-- Keys collected from `wmaxCntArr` equal `wmaxFin.flatMap cntFin`. -/
theorem wmaxCnt_flatMap_iff (v : Fin F3.base.n) (k : Nat) :
    k ∈ (geta (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) v.val).flatMap Prod.snd ↔
      k ∈ ((finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) v.val)).flatMap
        (fun w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) v.val w.val)) := by
  simp only [wmaxCntArr, geta_tab _ _ v.isLt, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, ⟨w, hw, rfl⟩, hk⟩
    have hwn : w < F3.base.n := by
      simp only [wmaxArr, geta_tab _ _ v.isLt] at hw
      cases hs : (F3.cell3 v.val).schema <;> simp [hs] at hw
      all_goals exact hw.1
    exact ⟨⟨w, hwn⟩, (mem_finList F3.base).2 hw, hk⟩
  · rintro ⟨w, hw, hk⟩
    exact ⟨(w.val, cntList F3 _ _ v.val w.val), ⟨w.val, (mem_finList F3.base).1 hw, rfl⟩, hk⟩

include hT hX in
/-- **Executable Pass 3 equality (`Settled`).** -/
theorem settled_correct (v : Fin F3.base.n) :
    geta (settledExec F3) v.val = true ↔
      Settled (world3 F3) (pass3In F3 hV.scopeTip)
        (fun u => finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) u.val))
        (fun u w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) u.val w.val)
        v := by
  unfold settledExec settledArr
  rw [geta_tab _ _ v.isLt]
  have hst : staleOf F3.base (pass1 F3.base) = stale F3.base := rfl
  rw [hst]
  simp only [settledB, Settled, Bool.and_eq_true, liveArr_iff hT hX hV v]
  refine and_congr Iff.rfl ?_
  have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
  have hauth : (pass3In F3 hV.scopeTip).authorized v ↔ (F3.base.cell v.val).authorized = true := Iff.rfl
  rw [hsch]
  cases (F3.cell3 v.val).schema
  case metaSchema | scope => exact hauth.symm
  case projection => exact projMetB_iff hV v
  case contract | decision | question =>
      rw [← evalPol3_eq hV v]
      exact Bool.eq_iff_iff.mp (quorumP3_ext F3 _ _ _ (wmaxCnt_flatMap_iff v))
  all_goals simp

include hT hX in
/-- **Executable Pass 3 equality (`Provisional`).** -/
theorem provisional_correct (v : Fin F3.base.n) :
    geta (provisionalExec F3) v.val = true ↔
      Provisional (world3 F3) (pass3In F3 hV.scopeTip)
        (fun u => finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) u.val))
        (fun u w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) u.val w.val)
        v := by
  unfold provisionalExec provisionalArr
  rw [geta_tab _ _ v.isLt]
  have hst : staleOf F3.base (pass1 F3.base) = stale F3.base := rfl
  rw [hst]
  change (geta (liveArr F3.base (pass1 F3.base) (stale F3.base)) v.val && !(geta (settledExec F3) v.val)) = true ↔
    Live (pass3In F3 hV.scopeTip) v ∧ ¬Settled _ _ _ _ v
  simp only [Bool.and_eq_true, Bool.not_eq_true', liveArr_iff hT hX hV v]
  refine and_congr Iff.rfl ?_
  have hs := settled_correct hT hX hV v
  constructor
  · intro h hf; rw [← hs] at hf; simp [hf] at h
  · intro h
    cases hb : geta (settledExec F3) v.val
    · rfl
    · exact absurd (hs.1 hb) h

include hT hX in
theorem gStep_iff (G : Array Bool) (v : Fin F3.base.n) :
    gStep F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
          (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        G v.val = true ↔
      GΦ (world3 F3) (pass3In F3 hV.scopeTip)
        (fun u => finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) u.val))
        (fun u w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) u.val w.val)
        (fun c => geta G c.val = true) v := by
  let lv := liveArr F3.base (pass1 F3.base) (stale F3.base)
  let ls := liveScopesArr F3 lv
  let endArr := endorsersArr F3 ls
  let invV := invalidVerdicts F3 lv
  let wm := wmaxArr F3 lv
  let wmc := wmaxCntArr F3 invV endArr wm
  simp only [gStep, GΦ, Bool.and_eq_true, List.all_eq_true, and_assoc, liveArr_iff hT hX hV v]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · have hrel : ((world3 F3).info v).relies = finList F3.base (F3.base.cell v.val).relies := rfl
    rw [hrel]
    constructor
    · intro h d hd
      exact h d.val ((mem_finList F3.base).1 hd)
    · intro h d hd
      have hdn : d < F3.base.n := Nat.lt_trans (hT.relies v.val d hd) v.isLt
      exact h ⟨d, hdn⟩ ((mem_finList F3.base).2 hd)
  · have hsch : ((world3 F3).info v).schema = (F3.cell3 v.val).schema := rfl
    have hauth : (pass3In F3 hV.scopeTip).authorized v ↔ (F3.base.cell v.val).authorized = true := Iff.rfl
    rw [hsch]
    cases (F3.cell3 v.val).schema
    case metaSchema | scope => exact hauth.symm
    case projection => exact projMetB_iff hV v
    case contract | decision | question =>
        rw [← evalPol3_eq hV v]
        let keys := ((geta wmc v.val).filter fun p => geta G p.1).flatMap Prod.snd
        have hmem_keys : ∀ k, k ∈ keys ↔
            ∃ w ∈ finList F3.base (geta wm v.val),
              geta G w.val = true ∧ k ∈ cntList F3 invV endArr v.val w.val := by
          intro k
          simp only [keys, wmc, wmaxCntArr, geta_tab _ _ v.isLt, List.mem_flatMap, List.mem_filter,
            List.mem_map, mem_finList]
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
          exact ⟨keys, hq, fun k hk => (hmem_keys k).1 hk⟩
        · rintro ⟨E, hq, hE⟩
          exact quorumP3_mono F3 E keys (evalPol3 F3 v.val) (fun k hk => (hmem_keys k).2 (hE k hk)) hq
    all_goals simp

include hT hX in
theorem gRepeat_corr :
    ∀ k, (fun v : Fin F3.base.n =>
      geta (Nat.repeat (gRound F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
          (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))))
        k (tab F3.base.n fun _ => false)) v.val = true) =
      iter (GΦ (world3 F3) (pass3In F3 hV.scopeTip)
        (fun u => finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) u.val))
        (fun u w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) u.val w.val)) k
  | 0 => by
      funext v
      simp [Nat.repeat, iter, geta_tab _ _ v.isLt]
  | k + 1 => by
      funext v
      have ih := gRepeat_corr k
      simp only [Nat.repeat, gRound, geta_tab _ _ v.isLt, iter]
      rw [← ih]
      exact propext (gStep_iff hT hX hV _ v)

include hT hX in
/-- **Executable Pass 3 equality (`Grounded` = least fixed point of `GΦ`).** -/
theorem grounded_correct (v : Fin F3.base.n) :
    geta (groundedExec F3) v.val = true ↔
      Grounded (world3 F3) (pass3In F3 hV.scopeTip)
        (fun u => finList F3.base (geta (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))) u.val))
        (fun u w => cntList F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
          (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))) u.val w.val)
        v := by
  have h := congrFun (gRepeat_corr hT hX hV F3.base.n) v
  change geta (groundedOf F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))
      (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
      (wmaxCntArr F3 (invalidVerdicts F3 (liveArr F3.base (pass1 F3.base) (stale F3.base)))
        (endorsersArr F3 (liveScopesArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))
        (wmaxArr F3 (liveArr F3.base (pass1 F3.base) (stale F3.base))))) v.val = true ↔ _
  simp only [groundedOf] at h ⊢
  rw [h]
  exact (grounded_iter (world3 F3) (pass3In F3 hV.scopeTip) _ _).2.2 v

end Proof

end Vars1.Exec
