import Vars1.WitnessGrounded

/-!
# Unfounded-set checker & prover (`vars1witness --unfounded`, `--prove-unfounded`)

Closes the gap between `experiments/witness/check.py --unfounded` and `WitnessGrounded.lean`:

* **Full negative-liveness closure (`notLiveList`)**: captures all Pass 1 and Pass 2 reasons a cell fails to
  stand — `deadB` (Invalidated), `retDeadB` (Retired by a local Effective cell via a latched edge), `supSet`
  (transitively Superseded via latched edges), `unlatchedOwnSupB` (its own `supersedes` edge failed to latch),
  relying on an absent cell (`r ∉ S.cells`), and transitive `relies` closure (`notLiveSet`).
* **Upper-bounded quorum failure (`quorumMissB`)**: for a live local contract or decision without a computation,
  counts distinct policy keys sealing potentially live ATTESTED verdicts outside `U` that are not withdrawn by a
  standing local INVALID verdict (`standInvList`). Refuses (`allLocalUpper`) if any potentially live candidate
  verdict outside `U` is foreign, since `PinComplete.seals` applies only to local verdicts.
* **Mutual exclusion (`groundCheck_and_unfoundedCheck_false`)**: `groundCheck` and `unfoundedCheck` can never
  simultaneously return `true` under `Pin`, `PinComplete`, `WmaxFaithful`, and `CntFaithful`.
* **Complete decidable duality on `UFragment`**: `proveUnfounded` takes the cells of `suppClose` in `S.cells`
  missed by `groundRounds` (`supp \ G`), and `unfoundedProveCheck_iff_not_grounded` / `groundCheck_or_unfoundedProveCheck`
  prove that on `UFragment` with `Ranked` ranks, `unfoundedProveCheck S n d = true ↔ ¬ Grounded W X wmax cnt d`.
-/

set_option linter.unusedSectionVars false

namespace Vars1.Witness

open Vars1

variable {C K P : Type} [DecidableEq C] [DecidableEq K] [DecidableEq P]

section Executable

variable (S : Store C K P)

/-- Retired by a latched edge from a local cell holding `effB`. -/
def retDeadB (n : Nat) (v : C) : Bool :=
  S.cells.any fun w => decide (v ∈ S.retires w) && S.isLocal w && latchOK S w v .retires && effB S n w

/-- One step of transitive `Superseded` closure via latched edges from Effective local starters. -/
def supStep (n : Nat) (cur : List C) (v : C) : Bool :=
  S.cells.any fun w =>
    decide (v ∈ S.supersedes w) && latchOK S w v .supersedes && ((S.isLocal w && effB S n w) || decide (w ∈ cur))

/-- Cells superseded within `k` steps of `supStep`. -/
def supSet (n : Nat) : Nat → List C
  | 0 => []
  | k + 1 => S.cells.filter (supStep S n (supSet n k))

/-- Round `r` stabilizes `supSet`. -/
def supStable (n r : Nat) : Bool :=
  let G := supSet S n r
  (supSet S n (r + 1)).all fun c => decide (c ∈ G)

/-- First round `< S.cells.length` at which `supSet` stabilizes, or `S.cells.length`. -/
def supRounds (n : Nat) : Nat :=
  ((List.range S.cells.length).find? (supStable S n)).getD S.cells.length

/-- Own `supersedes` edge proved unlatched, failing Active (§4.2 Pass 1 authorized-supersedes clause). -/
def unlatchedOwnSupB (v : C) : Bool :=
  decide (v ∈ S.cells) && (S.supersedes v).any fun u => unlatchedOK S v u .supersedes

/-- Direct (non-`relies`-closure) Pass 1 / Pass 2 reasons a cell does not stand. -/
def notLiveBase (n : Nat) (sup : List C) (v : C) : Bool :=
  deadB S n v || retDeadB S n v || decide (v ∈ sup) || unlatchedOwnSupB S v ||
    (S.relies v).any fun r => !decide (r ∈ S.cells)

/-- One step of backward `relies` closure from `base`. -/
def notLiveStep (base cur : List C) (v : C) : Bool :=
  decide (v ∈ base) || (S.relies v).any fun r => decide (r ∈ cur)

/-- Cells known not live within `k` `relies` steps from `base`. -/
def notLiveSet (base : List C) : Nat → List C
  | 0 => []
  | k + 1 => S.cells.filter (notLiveStep S base (notLiveSet base k))

def notLiveStable (base : List C) (r : Nat) : Bool :=
  let G := notLiveSet S base r
  (notLiveSet S base (r + 1)).all fun c => decide (c ∈ G)

def notLiveRounds (base : List C) : Nat :=
  ((List.range S.cells.length).find? (notLiveStable S base)).getD S.cells.length

/-- Full fixed-point closure of cells proved not live (`¬ Live X v`). -/
def notLiveList (n : Nat) : List C :=
  let sup := supSet S n (supRounds S n)
  let base := S.cells.filter (notLiveBase S n sup)
  notLiveSet S base (notLiveRounds S base)

/-- Standing local INVALID verdicts (computed once per unfounded check). -/
def standInvList (n : Nat) : List C :=
  (S.cells.filter fun b => S.isLocal b && decide (S.schema b = .verdict) && (S.verdict b).invalid).filter
    (standsB S n n)

/-- Whether some standing local INVALID verdict in `invs` withdraws key `k` for `(v, ver)`. -/
def invalidStanding (invs : List C) (v : C) (ver : Nat) (k : K) : Bool :=
  invs.any fun b => decide (S.payload b = some v) && decide ((S.verdict b).verifier = ver) && sealedBy S b k

/-- Candidate ATTESTED verdicts on `v` outside `U` that could still stand (`∉ nl`). -/
def upperWitnesses (nl U : List C) (v : C) : List C :=
  S.cells.filter fun w =>
    decide (w ∉ U) && decide (S.schema w = .verdict) && decide (S.payload w = some v) &&
      decide (v ∈ S.attests w) && (S.verdict w).attested && decide ((S.verdict w).witness = none) &&
      decide (w ∉ nl)

/-- Soundness guard: `PinComplete.seals` gives cumulative seals only for local verdicts. -/
def allLocalUpper (nl U : List C) (v : C) : Bool :=
  (upperWitnesses S nl U v).all fun w => S.isLocal w

/-- Distinct policy keys of `v` that seal some non-withdrawn candidate verdict outside `U`. -/
def upperKeys (nl invs U : List C) (v : C) : List K :=
  dedup ((S.keys (evalPol S v)).filter fun k =>
    (upperWitnesses S nl U v).any fun w =>
      sealedBy S w k && !invalidStanding S invs v (S.verdict w).verifier k)

/-- For a contract/decision without a computation, its quorum cannot be met outside `U`. -/
def quorumMissB (nl invs U : List C) (v : C) : Bool :=
  decide (v ∈ S.cells) && (decide (S.schema v = .contract) || decide (S.schema v = .decision)) &&
    decide (S.req v = none) && decide (evalPol S v ∈ S.pols) && allLocalUpper S nl U v &&
    decide ((upperKeys S nl invs U v).length < S.thr (evalPol S v))

/-- Each member `v ∈ U` fails `GΦ` when only cells outside `U` are given. -/
def unfoundedMemberOK (nl invs U : List C) (v : C) : Bool :=
  decide (v ∈ nl) || (S.relies v).any (fun r => decide (r ∈ U)) || quorumMissB S nl invs U v

/-- **Executable unfounded-set checker (`vars1witness --unfounded`)**. -/
def unfoundedCheck (n : Nat) (U : List C) (d : C) : Bool :=
  if !(decide (d ∈ U)) then false
  else
    let nl := notLiveList S n
    let invs := standInvList S n
    U.all fun v => decide (v ∈ S.cells) && unfoundedMemberOK S nl invs U v

/-- **Unfounded-set candidate builder (`suppClose \ G`)**. -/
def proveUnfounded (n : Nat) (d : C) : List C :=
  let supp := suppClose S (S.cells.length + 1) [d]
  let V := groundCands S n d
  let tbl := V.map fun c => (c, pairs S n c)
  let pr := fun c => (assocOf c tbl).getD []
  let G := groundSet S pr V (groundRounds S pr V)
  supp.filter fun c => decide (c ∈ S.cells) && decide (c ∉ G)

/-- **Executable unfounded-set prover (`vars1witness --prove-unfounded`)**. -/
def unfoundedProveCheck (n : Nat) (d : C) : Bool :=
  unfoundedCheck S n (proveUnfounded S n d) d

end Executable

/-! ## Generic fixed-point stability & bound lemmas for `supSet` and `notLiveSet` -/

section FixedPoints

variable (S : Store C K P)

theorem mem_supSet {n R : Nat} {v : C} :
    v ∈ supSet S n (R + 1) ↔ v ∈ S.cells ∧ supStep S n (supSet S n R) v = true := by
  simp [supSet, List.mem_filter]

theorem supStep_mono {n : Nat} {A B : List C} (hAB : ∀ c ∈ A, c ∈ B) {v : C}
    (h : supStep S n A v = true) : supStep S n B v = true := by
  simp only [supStep, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨w, hw, ⟨⟨hvw, hl⟩, he | hA⟩⟩ := h
  · exact ⟨w, hw, ⟨⟨hvw, hl⟩, Or.inl he⟩⟩
  · exact ⟨w, hw, ⟨⟨hvw, hl⟩, Or.inr (hAB _ hA)⟩⟩

theorem supSet_mono (n : Nat) : ∀ {R : Nat} {v : C}, v ∈ supSet S n R → v ∈ supSet S n (R + 1)
  | 0, _, h => by simp [supSet] at h
  | R + 1, v, h => by
    obtain ⟨hv, hst⟩ := (mem_supSet S).mp h
    exact (mem_supSet S).mpr ⟨hv, supStep_mono S (fun _ hx => supSet_mono n hx) hst⟩

theorem supSet_add (n : Nat) {R : Nat} {v : C} (h : v ∈ supSet S n R) : ∀ k, v ∈ supSet S n (R + k)
  | 0 => h
  | k + 1 => supSet_mono S n (supSet_add n h k)

theorem supSet_mono_le (n : Nat) {R R' : Nat} (hle : R ≤ R') {v : C} (h : v ∈ supSet S n R) :
    v ∈ supSet S n R' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact supSet_add S n h k

theorem supSet_sub (n : Nat) : ∀ {R : Nat} {v : C}, v ∈ supSet S n R → v ∈ S.cells
  | 0, _, h => by simp [supSet] at h
  | _ + 1, _, h => ((mem_supSet S).mp h).1

theorem supStable_all {n r : Nat} (hs : supStable S n r = true) :
    ∀ R {v : C}, v ∈ supSet S n R → v ∈ supSet S n r := by
  simp only [supStable, List.all_eq_true, decide_eq_true_eq] at hs
  have up : ∀ k {v : C}, v ∈ supSet S n (r + k) → v ∈ supSet S n r := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro v h
      obtain ⟨hv, hst⟩ := (mem_supSet S).mp (show v ∈ supSet S n (r + k + 1) from h)
      exact hs v ((mem_supSet S).mpr ⟨hv, supStep_mono S (fun _ hx => ih hx) hst⟩)
  intro R v h
  rcases Nat.le_total R r with hle | hle
  · exact supSet_mono_le S n hle h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact up k h

theorem supSet_bound (n : Nat) :
    ∀ (R : Nat) {v : C}, v ∈ supSet S n R → v ∈ supSet S n S.cells.length := by
  let f : Nat → Nat := fun R => (S.cells.filter fun c => decide (c ∈ supSet S n R)).length
  have claim : ∀ R, (∃ r, r ≤ R ∧ supStable S n r = true) ∨ R ≤ f R := by
    intro R
    induction R with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ R ih =>
      rcases ih with ⟨r, hr, hs⟩ | hR
      · exact Or.inl ⟨r, Nat.le_succ_of_le hr, hs⟩
      · rcases filter_lt_or_eq (fun c => decide (c ∈ supSet S n R))
            (fun c => decide (c ∈ supSet S n (R + 1))) S.cells
            (fun x _ hx => by simpa using supSet_mono S n (by simpa using hx)) with hlt | heq
        · exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hR hlt))
        · refine Or.inl ⟨R, Nat.le_succ R, ?_⟩
          simp only [supStable, List.all_eq_true, decide_eq_true_eq]
          intro c hc
          simpa using heq c (supSet_sub S n hc) (by simpa using hc)
  intro R v h
  rcases claim S.cells.length with ⟨r, hr, hs⟩ | hN
  · exact supSet_mono_le S n hr (supStable_all S hs R h)
  · rcases filter_lt_or_eq (fun c => decide (c ∈ supSet S n S.cells.length)) (fun _ => true) S.cells
        (fun _ _ _ => rfl) with hlt | hall
    · exfalso
      have h1 : (S.cells.filter fun _ => true).length = S.cells.length := filter_true_length S.cells
      have h2 : f S.cells.length = (S.cells.filter fun c => decide (c ∈ supSet S n S.cells.length)).length := rfl
      omega
    · simpa using hall v (supSet_sub S n h) rfl

theorem supRounds_ok (n : Nat) :
    S.cells.length ≤ supRounds S n ∨ supStable S n (supRounds S n) = true := by
  unfold supRounds
  cases h : (List.range S.cells.length).find? (supStable S n) with
  | none => exact Or.inl (Nat.le_refl _)
  | some r => exact Or.inr (List.find?_some h)

theorem supStep_of_supRounds {n : Nat} {v : C} (hv : v ∈ S.cells)
    (hs : supStep S n (supSet S n (supRounds S n)) v = true) :
    v ∈ supSet S n (supRounds S n) := by
  have hmem : v ∈ supSet S n (supRounds S n + 1) := (mem_supSet S).mpr ⟨hv, hs⟩
  rcases supRounds_ok S n with hle | hst
  · exact supSet_mono_le S n hle (supSet_bound S n (supRounds S n + 1) hmem)
  · exact supStable_all S hst (supRounds S n + 1) hmem

theorem mem_notLiveSet {base : List C} {R : Nat} {v : C} :
    v ∈ notLiveSet S base (R + 1) ↔ v ∈ S.cells ∧ notLiveStep S base (notLiveSet S base R) v = true := by
  simp [notLiveSet, List.mem_filter]

theorem notLiveStep_mono {base A B : List C} (hAB : ∀ c ∈ A, c ∈ B) {v : C}
    (h : notLiveStep S base A v = true) : notLiveStep S base B v = true := by
  simp only [notLiveStep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨r, hr, hA⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hr, hAB _ hA⟩

theorem notLiveSet_mono (base : List C) : ∀ {R : Nat} {v : C},
    v ∈ notLiveSet S base R → v ∈ notLiveSet S base (R + 1)
  | 0, _, h => by simp [notLiveSet] at h
  | R + 1, v, h => by
    obtain ⟨hv, hst⟩ := (mem_notLiveSet S).mp h
    exact (mem_notLiveSet S).mpr ⟨hv, notLiveStep_mono S (fun _ hx => notLiveSet_mono base hx) hst⟩

theorem notLiveSet_add (base : List C) {R : Nat} {v : C} (h : v ∈ notLiveSet S base R) :
    ∀ k, v ∈ notLiveSet S base (R + k)
  | 0 => h
  | k + 1 => notLiveSet_mono S base (notLiveSet_add base h k)

theorem notLiveSet_mono_le (base : List C) {R R' : Nat} (hle : R ≤ R') {v : C}
    (h : v ∈ notLiveSet S base R) : v ∈ notLiveSet S base R' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact notLiveSet_add S base h k

theorem notLiveSet_sub (base : List C) : ∀ {R : Nat} {v : C},
    v ∈ notLiveSet S base R → v ∈ S.cells
  | 0, _, h => by simp [notLiveSet] at h
  | _ + 1, _, h => ((mem_notLiveSet S).mp h).1

theorem notLiveStable_all {base : List C} {r : Nat} (hs : notLiveStable S base r = true) :
    ∀ R {v : C}, v ∈ notLiveSet S base R → v ∈ notLiveSet S base r := by
  simp only [notLiveStable, List.all_eq_true, decide_eq_true_eq] at hs
  have up : ∀ k {v : C}, v ∈ notLiveSet S base (r + k) → v ∈ notLiveSet S base r := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro v h
      obtain ⟨hv, hst⟩ := (mem_notLiveSet S).mp (show v ∈ notLiveSet S base (r + k + 1) from h)
      exact hs v ((mem_notLiveSet S).mpr ⟨hv, notLiveStep_mono S (fun _ hx => ih hx) hst⟩)
  intro R v h
  rcases Nat.le_total R r with hle | hle
  · exact notLiveSet_mono_le S base hle h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact up k h

theorem notLiveSet_bound (base : List C) :
    ∀ (R : Nat) {v : C}, v ∈ notLiveSet S base R → v ∈ notLiveSet S base S.cells.length := by
  let f : Nat → Nat := fun R => (S.cells.filter fun c => decide (c ∈ notLiveSet S base R)).length
  have claim : ∀ R, (∃ r, r ≤ R ∧ notLiveStable S base r = true) ∨ R ≤ f R := by
    intro R
    induction R with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ R ih =>
      rcases ih with ⟨r, hr, hs⟩ | hR
      · exact Or.inl ⟨r, Nat.le_succ_of_le hr, hs⟩
      · rcases filter_lt_or_eq (fun c => decide (c ∈ notLiveSet S base R))
            (fun c => decide (c ∈ notLiveSet S base (R + 1))) S.cells
            (fun x _ hx => by simpa using notLiveSet_mono S base (by simpa using hx)) with hlt | heq
        · exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hR hlt))
        · refine Or.inl ⟨R, Nat.le_succ R, ?_⟩
          simp only [notLiveStable, List.all_eq_true, decide_eq_true_eq]
          intro c hc
          simpa using heq c (notLiveSet_sub S base hc) (by simpa using hc)
  intro R v h
  rcases claim S.cells.length with ⟨r, hr, hs⟩ | hN
  · exact notLiveSet_mono_le S base hr (notLiveStable_all S hs R h)
  · rcases filter_lt_or_eq (fun c => decide (c ∈ notLiveSet S base S.cells.length)) (fun _ => true) S.cells
        (fun _ _ _ => rfl) with hlt | hall
    · exfalso
      have h1 : (S.cells.filter fun _ => true).length = S.cells.length := filter_true_length S.cells
      have h2 : f S.cells.length =
          (S.cells.filter fun c => decide (c ∈ notLiveSet S base S.cells.length)).length := rfl
      omega
    · simpa using hall v (notLiveSet_sub S base h) rfl

theorem notLiveRounds_ok (base : List C) :
    S.cells.length ≤ notLiveRounds S base ∨ notLiveStable S base (notLiveRounds S base) = true := by
  unfold notLiveRounds
  cases h : (List.range S.cells.length).find? (notLiveStable S base) with
  | none => exact Or.inl (Nat.le_refl _)
  | some r => exact Or.inr (List.find?_some h)

theorem notLiveStep_of_notLiveRounds {base : List C} {v : C} (hv : v ∈ S.cells)
    (hs : notLiveStep S base (notLiveSet S base (notLiveRounds S base)) v = true) :
    v ∈ notLiveSet S base (notLiveRounds S base) := by
  have hmem : v ∈ notLiveSet S base (notLiveRounds S base + 1) := (mem_notLiveSet S).mpr ⟨hv, hs⟩
  rcases notLiveRounds_ok S base with hle | hst
  · exact notLiveSet_mono_le S base hle (notLiveSet_bound S base (notLiveRounds S base + 1) hmem)
  · exact notLiveStable_all S hst (notLiveRounds S base + 1) hmem

theorem mem_notLiveList_base {n : Nat} {v : C} (hv : v ∈ S.cells)
    (hb : notLiveBase S n (supSet S n (supRounds S n)) v = true) :
    v ∈ notLiveList S n := by
  unfold notLiveList
  apply notLiveStep_of_notLiveRounds S hv
  simp only [notLiveStep, Bool.or_eq_true, decide_eq_true_eq, List.mem_filter]
  exact Or.inl ⟨hv, hb⟩

theorem mem_notLiveList_relies {n : Nat} {v r : C} (hv : v ∈ S.cells)
    (hr : r ∈ S.relies v) (hnl : r ∈ notLiveList S n) :
    v ∈ notLiveList S n := by
  unfold notLiveList at hnl ⊢
  apply notLiveStep_of_notLiveRounds S hv
  simp only [notLiveStep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨r, hr, hnl⟩

end FixedPoints

/-! ## Soundness of `effB`, `deadB`, `retDeadB`, `supSet`, `unlatchedOwnSupB`, `notLiveList`, `standsB` -/

section Soundness

variable {S : Store C K P} {W : World C K P} {X : Pass3In C K P} {wmax : C → List C} {cnt : C → C → List K}
variable {AE : C → C → Kind → Bool} {Present isIntrinsic : C → Prop} {Auth : C → Bool}
variable {Inv Eff Ret Acc : C → Prop}

/-- Direct soundness of `effB` and `deadB` without needing `hwmax` / `hcnt`. -/
theorem kernelB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) :
    ∀ n : Nat, (∀ y, effB S n y = true → Eff y) ∧ (∀ x, deadB S n x = true → Inv x)
  | 0 => ⟨fun _ h => by simp [effB] at h, fun _ h => by simp [deadB, killerOf, effB] at h⟩
  | n + 1 => by
    have ih := kernelB_sound pin n
    have heff : ∀ y, effB S (n + 1) y = true → Eff y := by
      intro y hy
      simp only [effB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hy
      obtain ⟨hyc, hall⟩ := hy
      refine (pin.pass1.eff_eq y).mpr ⟨(pin.present y).mpr hyc, fun hinv => ?_⟩
      obtain ⟨w, hw, -, hyw, hae, hkill⟩ := (pin.pass1.inv_eq y).mp hinv
      have hwc := eff_present pin hw
      rcases hall w hwc with ha | hdead
      · simp only [attacker] at ha
        by_cases hmem : y ∈ S.invalidates w
        · by_cases hni : nonInv S w = true
          · rw [nonInv_of_killer pin hwc hkill] at hni; exact Bool.noConfusion hni
          · cases hu : unlatchedOK S w y .invalidates with
            | false =>
              have htrue : (decide (y ∈ S.invalidates w) && !nonInv S w &&
                  !unlatchedOK S w y .invalidates) = true := by
                simp [hmem, hni, hu]
              rw [htrue] at ha
              exact Bool.noConfusion ha
            | true =>
              rw [unlatched_sound pin hu] at hae; exact Bool.noConfusion hae
        · exact hmem ((pin.invalidates w hwc) ▸ hyw)
      · have hd' : Inv w := ih.2 w hdead
        exact not_eff_of_inv pin hd' hw
    have hdead : ∀ x, deadB S (n + 1) x = true → Inv x := by
      intro x hx
      simp only [deadB, killerOf, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
      obtain ⟨y, hy, ⟨⟨⟨⟨hxy, hl⟩, hk⟩, hlat⟩, he⟩⟩ := hx
      exact (pin.pass1.inv_eq x).mpr ⟨y, heff y he, acc_of_local pin hy hl,
        (pin.invalidates y hy).symm ▸ hxy, latch_sound pin hlat, killer_of_nonInv pin hy hk⟩
    exact ⟨heff, hdead⟩

theorem effB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} {y : C}
    (h : effB S n y = true) : Eff y :=
  (kernelB_sound pin n).1 y h

theorem deadB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} {x : C}
    (h : deadB S n x = true) : Inv x :=
  (kernelB_sound pin n).2 x h

theorem retDeadB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} {v : C}
    (h : retDeadB S n v = true) : Ret v := by
  simp only [retDeadB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, hw, ⟨⟨⟨hvw, hl⟩, hlat⟩, he⟩⟩ := h
  exact (pin.pass1.ret_eq v).mpr ⟨w, effB_sound pin he, acc_of_local pin hw hl,
    (pin.retires w hw).symm ▸ hvw, latch_sound pin hlat⟩

theorem supSet_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} :
    ∀ {R : Nat} {v : C}, v ∈ supSet S n R → Superseded W AE Eff Acc v
  | 0, _, h => by simp [supSet] at h
  | R + 1, v, h => by
    obtain ⟨-, hst⟩ := (mem_supSet S).mp h
    simp only [supStep, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hst
    obtain ⟨w, hw, ⟨⟨hvw, hlat⟩, ⟨hl, he⟩ | hprev⟩⟩ := hst
    · exact Superseded.direct ((pin.supersedes w hw).symm ▸ hvw) (latch_sound pin hlat)
        (effB_sound pin he) (acc_of_local pin hw hl)
    · exact Superseded.trans ((pin.supersedes w hw).symm ▸ hvw) (latch_sound pin hlat)
        (supSet_sound pin hprev)

theorem unlatchedOwnSupB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {v : C}
    (h : unlatchedOwnSupB S v = true) : ¬ Active W AE Eff Acc Ret v := by
  simp only [unlatchedOwnSupB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hv, u, hu, hun⟩ := h
  intro hact
  have hae : AE v u .supersedes = true := hact.2.2.2.2 u ((pin.supersedes v hv) ▸ hu)
  rw [unlatched_sound pin hun] at hae
  exact Bool.noConfusion hae

theorem notLiveBase_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} {v : C}
    (hv : v ∈ S.cells) (h : notLiveBase S n (supSet S n (supRounds S n)) v = true) : ¬ Live X v := by
  intro hl
  have hact : Active W AE Eff Acc Ret v := (pin.active v).mp hl.1
  simp only [notLiveBase, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with (((hd | hr) | hs) | hu) | ⟨r, hrv, hrnc⟩
  · exact not_eff_of_inv pin (deadB_sound pin hd) hact.1
  · exact hact.2.1 (retDeadB_sound pin hr)
  · exact hact.2.2.1 (supSet_sound pin hs)
  · exact unlatchedOwnSupB_sound pin hu hact
  · have hlr := pin.reliesLive v r hl.1 hl.2 ((pin.relies v hv).symm ▸ hrv)
    exact hrnc (live_mem pin hlr)

theorem notLiveSet_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    {base : List C} (hbase : ∀ u ∈ base, ¬ Live X u) :
    ∀ {R : Nat} {v : C}, v ∈ notLiveSet S base R → ¬ Live X v
  | 0, _, h => by simp [notLiveSet] at h
  | R + 1, v, h => by
    obtain ⟨hv, hst⟩ := (mem_notLiveSet S).mp h
    simp only [notLiveStep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hst
    rcases hst with hb | ⟨r, hr, hprev⟩
    · exact hbase v hb
    · intro hlv
      have hlr := pin.reliesLive v r hlv.1 hlv.2 ((pin.relies v hv).symm ▸ hr)
      exact notLiveSet_sound pin hbase hprev hlr

theorem notLiveList_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} {v : C}
    (h : v ∈ notLiveList S n) : ¬ Live X v := by
  unfold notLiveList at h
  exact notLiveSet_sound pin (fun u hu =>
    notLiveBase_sound pin (List.mem_filter.mp hu).1 (List.mem_filter.mp hu).2) h

theorem standsB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat} :
    ∀ (m : Nat) {c : C}, standsB S n m c = true → c ∈ S.cells ∧ Live X c
  | 0, _, h => by simp [standsB] at h
  | m + 1, c, h => by
    simp only [standsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hc, hl⟩, he⟩, hu⟩, hret⟩, ho⟩, hrel⟩ := h
    have heff : Eff c := effB_sound pin he
    have hns : ¬ Superseded W AE Eff Acc c := by
      have huns : ∀ k w, unsupB S k w = true → ¬ Superseded W AE Eff Acc w := by
        intro k
        induction k with
        | zero => intro w hw; simp [unsupB] at hw
        | succ k ih =>
          intro w hw hs
          simp only [unsupB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hw
          cases hs with
          | @direct u _ hwu hae hEu _ =>
            have huc := eff_present pin hEu
            rcases hw u huc with ha | ⟨hd, -⟩
            · simp only [supAttacker] at ha
              have hwu' : w ∈ S.supersedes u := (pin.supersedes u huc) ▸ hwu
              cases hun : unlatchedOK S u w .supersedes with
              | false => simp [hwu', hun] at ha
              | true => rw [unlatched_sound pin hun] at hae; exact Bool.noConfusion hae
            · exact not_eff_of_inv pin (deadB_sound pin hd) hEu
          | @trans u _ hwu hae hsu =>
            have huc := (pin.present u).mp (pin.edgeFrom u w .supersedes hae)
            rcases hw u huc with ha | ⟨-, hsu'⟩
            · simp only [supAttacker] at ha
              have hwu' : w ∈ S.supersedes u := (pin.supersedes u huc) ▸ hwu
              cases hun : unlatchedOK S u w .supersedes with
              | false => simp [hwu', hun] at ha
              | true => rw [unlatched_sound pin hun] at hae; exact Bool.noConfusion hae
            · exact ih u hsu' hsu
      exact huns n c hu
    have hret' : ∀ w ∈ S.cells, c ∈ S.retires w → Inv w ∨ AE w c .retires = false := by
      intro w hw hcw
      simp only [retB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hret
      rcases hret w hw with ha | hd
      · simp only [retAttacker] at ha
        cases hun : unlatchedOK S w c .retires with
        | false => simp [hcw, hun] at ha
        | true => exact Or.inr (unlatched_sound pin hun)
      · exact Or.inl (deadB_sound pin hd)
    have hout : ∀ u ∈ S.supersedes c, AE c u .supersedes = true := by
      intro u hu'
      simp only [outB, List.all_eq_true] at ho
      exact latch_sound pin (ho u hu')
    have hact := active_of_stand pin hc hl heff hns hret' hout
    refine ⟨hc, (pin.active c).mpr hact, fun hst => ?_⟩
    rcases pin.stale c hst with ⟨d, hd, hdead⟩ | hnl
    · rw [pin.relies c hc] at hd
      have hrd := (standsB_sound pin m (hrel d hd)).2
      rcases hdead with hda | hds
      · exact hda hrd.1
      · exact hrd.2 hds
    · rw [pin.isLocal c hc, hl] at hnl
      exact Bool.noConfusion hnl

/-- An INVALID verdict found by `invalidStanding` genuinely withdraws `(v, ver, k)` in the model. -/
theorem invalidStanding_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {n : Nat}
    {v : C} (hv : v ∈ S.cells) {ver : Nat} {k : K}
    (h : invalidStanding S (standInvList S n) v ver k = true) :
    ∃ b ∈ S.cells, Live X b ∧ (W.info b).schema = .verdict ∧ (W.info b).payload = some v ∧
      (X.verdict b).invalid = true ∧ (X.verdict b).verifier = ver ∧ k ∈ witnessEndorsers W X b := by
  simp only [invalidStanding, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb_in, ⟨hbp, hbver⟩, hseal⟩ := h
  simp only [standInvList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hb_in
  obtain ⟨⟨hb, ⟨hbl, hbs⟩, hbi⟩, hbst⟩ := hb_in
  have hblive : Live X b := (standsB_sound pin n hbst).2
  have hvs := pin.verdict b hb hbs
  have hend : k ∈ witnessEndorsers W X b := by
    simp only [sealedBy, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hseal
    obtain ⟨cp, hcp, hkcp, s, hs, ⟨hst, hsc⟩, hsk⟩ := hseal
    unfold witnessEndorsers
    rw [pin.isLocal b hb, hbl, if_pos rfl]
    have hc := pin.cumulative s hs cp hcp hsc (hst ▸ hbl) (hsk ▸ hkcp)
    rw [hst, hsk] at hc
    exact hc
  exact ⟨b, hb, hblive, (pin.schema b hb) ▸ hbs, (pin.payload b hb v hv).mpr hbp,
    hvs.2.1.symm ▸ hbi, hvs.2.2.2.symm ▸ hbver, hend⟩

/-- Helper relating `evalPol W X v` and `Witness.evalPol S v`. -/
theorem evalPol_eq (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) {v : C} (hv : v ∈ S.cells)
    (hsch : S.schema v = .decision ∨ S.schema v = .contract) :
    Vars1.evalPol W X v = Witness.evalPol S v := by
  unfold Vars1.evalPol Witness.evalPol
  rw [pin.schema v hv, pin.customPol v hv, pin.scope, pin.pol0]
  rcases hsch with h | h <;> rw [h]

/-- `quorumMissB` implies `GΦ` fails on `v` when only cells outside `U` are given. -/
theorem quorumMissB_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    (pc : PinComplete S W X) (hwmax : WmaxFaithful W X S.cells wmax) (hcnt : CntFaithful W X S.cells cnt)
    {n : Nat} {U : List C} {v : C}
    (hqm : quorumMissB S (notLiveList S n) (standInvList S n) U v = true) :
    ¬ GΦ W X wmax cnt (fun c => c ∉ U) v := by
  simp only [quorumMissB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hqm
  obtain ⟨⟨⟨⟨⟨hv, hsch⟩, hreq⟩, hpol⟩, hallLoc⟩, hlt⟩ := hqm
  intro ⟨_, _, hk⟩
  rw [pin.schema v hv] at hk
  have hsch' : S.schema v = .decision ∨ S.schema v = .contract := hsch.symm
  have hxreq : X.req v = none := (pin.req v hv hsch').mpr hreq
  have hep := evalPol_eq pin hv hsch'
  have quorumCont : (∃ E : List K, W.quorum E (Vars1.evalPol W X v) = true ∧
      ∀ k ∈ E, ∃ w ∈ wmax v, (fun c => ¬c ∈ U) w ∧ k ∈ cnt v w) → False := by
    rintro ⟨E, hq, hE⟩
    rw [hep] at hq
    obtain ⟨ks, hnd, hkE, hkK, hthr⟩ := pin.quorumConv _ hpol E hq
    have hsub : ∀ k ∈ ks, k ∈ upperKeys S (notLiveList S n) (standInvList S n) U v := by
      intro k hk
      obtain ⟨w, hw, hwU, hkw⟩ := hE k (hkE k hk)
      obtain ⟨hwc, hwl, hatt, hrest⟩ := (hwmax v w).mp hw
      rw [pin.schema v hv] at hrest
      have hrest' : (W.info w).schema = .verdict ∧ (W.info w).payload = some v ∧
          (X.verdict w).witness = none ∧ (X.verdict w).attested = true := by
        rcases hsch with h | h <;> rw [h] at hrest <;> rw [hxreq] at hrest <;>
          exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
      obtain ⟨hvs, hvp, hvw, hva⟩ := hrest'
      have hvs' : S.schema w = .verdict := (pin.schema w hwc) ▸ hvs
      have hvp' : S.payload w = some v := (pin.payload w hwc v hv).mp hvp
      have hv_att : v ∈ S.attests w := (pin.attests w hwc) ▸ hatt
      have hvo := pin.verdict w hwc hvs'
      have hw_att : (S.verdict w).attested = true := hvo.1 ▸ hva
      have hw_wit : (S.verdict w).witness = none := hvo.2.2.1.mp hvw
      have hwnl : w ∉ notLiveList S n := fun hmem => notLiveList_sound pin hmem hwl
      have hw_up : w ∈ upperWitnesses S (notLiveList S n) U v := by
        simp only [upperWitnesses, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hwc, ⟨⟨⟨⟨⟨⟨hwU, hvs'⟩, hvp'⟩, hv_att⟩, hw_att⟩, hw_wit⟩, hwnl⟩⟩
      have hwloc : S.isLocal w = true := by
        simp only [allLocalUpper, List.all_eq_true] at hallLoc
        exact hallLoc w hw_up
      have hcnt' := (hcnt v w k).mp hkw
      have hend : k ∈ X.cumulative w := by
        have h1 := hcnt'.1
        unfold witnessEndorsers at h1
        rw [pin.isLocal w hwc, hwloc, if_pos rfl] at h1
        exact h1
      obtain ⟨cp, hcp, hroster, s, hs, hst, hsc, hsk⟩ := pc.seals w hwc hwloc k hend
      have hseal : sealedBy S w k = true := by
        simp only [sealedBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨cp, hcp, hroster, s, hs, ⟨hst, hsc⟩, hsk⟩
      have hninv : invalidStanding S (standInvList S n) v (S.verdict w).verifier k = false := by
        cases hinvs : invalidStanding S (standInvList S n) v (S.verdict w).verifier k with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨b, hbc, hblive, hbs, hbp, hbi, hbver, hbk⟩ := invalidStanding_sound pin hv hinvs
          have hnot : ¬ Withdrawn W X S.cells v w k := by
            have h2 := hcnt'.2
            rw [pin.schema v hv] at h2
            rcases hsch with h | h <;> rw [h] at h2 <;> exact h2
          exact hnot ⟨b, hbc, hblive, hbs, Or.inl hbp, hbi, hvo.2.2.2.symm ▸ hbver, hbk⟩
      simp only [upperKeys, mem_dedup, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨hkK k hk, w, hw_up, hseal, hninv⟩
    have hlen := nodup_length_le hnd hsub
    omega
  rcases hsch with h | h <;> rw [h] at hk <;> exact quorumCont hk

/-- **Soundness of `unfoundedCheck`**: every cell of `U` is in `S.cells` and fails `GΦ` when only cells
outside `U` are given, so `U` is an unfounded set and `d` is not Grounded. -/
theorem unfoundedCheck_sound (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    (pc : PinComplete S W X) (hwmax : WmaxFaithful W X S.cells wmax) (hcnt : CntFaithful W X S.cells cnt)
    {n : Nat} {U : List C} {d : C} (h : unfoundedCheck S n U d = true) :
    ¬ Grounded W X wmax cnt d := by
  unfold unfoundedCheck at h
  by_cases hdU : d ∈ U
  · simp only [hdU, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have hU : IsUnfounded W X wmax cnt (· ∈ U) := by
      refine unfounded_of_each W X wmax cnt (fun v hvU => ?_)
      obtain ⟨hvc, hmem⟩ := h v hvU
      simp only [unfoundedMemberOK, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hmem
      rcases hmem with (hnl | ⟨r, hr, hrU⟩) | hqm
      · intro hG
        exact notLiveList_sound pin hnl hG.1
      · intro hG
        exact (hG.2.1 r ((pin.relies v hvc).symm ▸ hr)) hrU
      · exact quorumMissB_sound pin pc hwmax hcnt hqm
    exact unfounded_sound W X wmax cnt hU hdU
  · simp [hdU] at h

/-- **Mutual exclusion**: `groundCheck` and `unfoundedCheck` cannot both accept. -/
theorem groundCheck_and_unfoundedCheck_false (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    (pc : PinComplete S W X) (hwmax : WmaxFaithful W X S.cells wmax) (hcnt : CntFaithful W X S.cells cnt)
    {n : Nat} {U : List C} {d : C}
    (hg : groundCheck S n d = true) (hu : unfoundedCheck S n U d = true) : False :=
  unfoundedCheck_sound pin pc hwmax hcnt hu (witness_ground_sound pin hwmax hcnt hg)

end Soundness

/-! ## Completeness & decidable duality on `UFragment` -/

section Complete

variable {S : Store C K P} {W : World C K P} {X : Pass3In C K P} {wmax : C → List C} {cnt : C → C → List K}
variable {AE : C → C → Kind → Bool} {Present isIntrinsic : C → Prop} {Auth : C → Bool}
variable {Inv Eff Ret Acc : C → Prop}

/-- Fragment where `vars1witness --unfounded` / `--prove-unfounded` is both complete and dual to `--ground`:
every cell in `S.cells` is local and has every edge decided; every cell reachable from `d` in `suppClose` lies
in `S.cells`, is not a scope, custom-schema, question or projection, requires no computation (`req = none`),
and has every INVALID verdict on it live or `DownByInv`. -/
structure UFragment (S : Store C K P) (W : World C K P) (X : Pass3In C K P) (Inv : C → Prop) (d : C) : Prop where
  isLocal : ∀ c ∈ S.cells, S.isLocal c = true
  invDecided : ∀ y ∈ S.cells, ∀ x ∈ S.cells, x ∈ S.invalidates y → decided S y x .invalidates = true
  evictDecided : ∀ y ∈ S.cells, ∀ (x : C) (k : Kind), k ≠ .invalidates → x ∈ edgesOf S y k → decided S y x k = true
  supp : ∀ c ∈ suppClose S (S.cells.length + 1) [d], c ∈ S.cells ∧ S.req c = none ∧
    S.schema c ≠ .scope ∧ S.schema c ≠ .metaSchema ∧ S.schema c ≠ .question ∧ S.schema c ≠ .projection ∧
    (∀ b ∈ S.cells, S.schema b = .verdict → S.payload b = some c → (S.verdict b).invalid = true →
      Live X b ∨ DownByInv S Inv b)

/-- Every `suppClose` member of `UFragment` is in the settle fragment `Fragment`. -/
theorem UFragment.fragment {d : C} (hu : UFragment S W X Inv d) {c : C}
    (hc : c ∈ suppClose S (S.cells.length + 1) [d]) : Fragment S W X Inv c := by
  have hsc := hu.supp c hc
  exact ⟨hsc.2.1, hu.isLocal, hu.invDecided, fun y hy x k hk hxy _ => hu.evictDecided y hy x k hk hxy,
    hsc.2.2.2.2.2.2⟩

theorem mem_suppClose_self {d : C} (hd : d ∈ S.cells) :
    d ∈ suppClose S (S.cells.length + 1) [d] := by
  rcases suppClose_spec S (S.cells.length + 1) [d] List.mem_cons_self with h | ⟨hd', -⟩
  · rw [h]; exact hd
  · exact hd'

theorem mem_suppClose_relies {d c r : C}
    (hc : c ∈ suppClose S (S.cells.length + 1) [d]) (hr : r ∈ S.relies c)
    (hrCells : r ∈ S.cells) : r ∈ suppClose S (S.cells.length + 1) [d] := by
  rcases suppClose_spec S (S.cells.length + 1) [d] List.mem_cons_self with h | ⟨-, hclosed⟩
  · rw [h]; exact hrCells
  · exact hclosed c hc r (List.mem_append_left _ hr)

theorem mem_suppClose_payload {d c w : C}
    (hc : c ∈ suppClose S (S.cells.length + 1) [d]) (hw : w ∈ S.cells) (hwp : S.payload w = some c) :
    w ∈ suppClose S (S.cells.length + 1) [d] := by
  rcases suppClose_spec S (S.cells.length + 1) [d] List.mem_cons_self with h | ⟨-, hclosed⟩
  · rw [h]; exact hw
  · exact hclosed c hc w (List.mem_append_right _ (List.mem_filter.mpr ⟨hw, by simp [hwp]⟩))

/-- `UFragment` implies `GFragment`. -/
theorem UFragment.toGFragment (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    (hwmax : WmaxFaithful W X S.cells wmax) {d : C} (hd : d ∈ S.cells)
    (hu : UFragment S W X Inv d) : GFragment S W X Inv wmax d := by
  have hmem : ∀ c, Support W X wmax d c → Live X c → c ∈ suppClose S (S.cells.length + 1) [d] := by
    intro c hs hl
    induction hs with
    | self => exact mem_suppClose_self hd
    | @relies c r hs' hlc hr ih =>
      have hsc := hu.supp c (ih hlc)
      have hrc : r ∈ S.relies c := (pin.relies c hsc.1) ▸ hr
      exact mem_suppClose_relies (ih hlc) hrc (live_mem pin hl)
    | @witness c w hs' hlc hw' ih =>
      have hsc := hu.supp c (ih hlc)
      have hwc := live_mem pin hl
      obtain ⟨-, -, -, hrest⟩ := (hwmax c w).mp hw'
      rw [pin.schema c hsc.1] at hrest
      have hsch' := hsc.2.2
      cases hs0 : S.schema c <;> simp only [hs0] at hrest hsch'
      case contract | decision =>
        exact mem_suppClose_payload (ih hlc) hwc ((pin.payload w hwc c hsc.1).mp hrest.2.1)
      all_goals first
        | exact absurd rfl hsch'.1
        | exact absurd rfl hsch'.2.1
        | exact absurd rfl hsch'.2.2.1
        | exact absurd rfl hsch'.2.2.2.1
        | exact hrest.elim
  refine ⟨fun c hs hl => hu.fragment (hmem c hs hl), fun c hs hl => ?_⟩
  have hsc := hu.supp c (hmem c hs hl)
  exact ⟨hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1⟩

/-- Every superseded cell whose rank is below `m` lands in `supSet S n (supRounds S n)`. -/
theorem supSet_of_not_unsupB (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    (hloc : ∀ c ∈ S.cells, S.isLocal c = true)
    (hinv : ∀ y ∈ S.cells, ∀ x ∈ S.cells, x ∈ S.invalidates y → decided S y x .invalidates = true)
    (hevic : ∀ y ∈ S.cells, ∀ (x : C) (k : Kind), k ≠ .invalidates → x ∈ edgesOf S y k → decided S y x k = true)
    {rank ht : C → Nat} {n : Nat} (hr : Ranked S rank ht n) :
    ∀ m, ∀ w ∈ S.cells, ht w < m → unsupB S m w = false → w ∈ supSet S n (supRounds S n)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, w, hw, hwm, hnu => by
    simp only [unsupB] at hnu
    have hK_m := kernel_iff pin hloc hinv ht hr.invalidates m
    have hK_n := kernel_iff pin hloc hinv ht hr.invalidates n
    have hex : ∃ u ∈ S.cells, supAttacker S w u = true ∧ (deadB S m u = false ∨ unsupB S m u = false) := by
      -- Decidable search over finite list `S.cells`
      have hall : ¬ (∀ u ∈ S.cells, !supAttacker S w u = true ∨ deadB S m u = true ∧ unsupB S m u = true) := by
        rw [← Bool.not_eq_true, List.all_eq_true] at hnu
        simpa [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] using hnu
      cases hfin : (S.cells.find? fun u => supAttacker S w u && !(deadB S m u && unsupB S m u)) with
      | none =>
        exfalso; apply hall; intro u hu
        have hn := List.find?_eq_none.mp hfin u hu
        cases hsa : supAttacker S w u with
        | false => exact Or.inl rfl
        | true =>
          right
          cases hd : deadB S m u with
          | false => simp [hsa, hd] at hn
          | true =>
            cases hus : unsupB S m u with
            | false => simp [hsa, hd, hus] at hn
            | true => exact ⟨rfl, rfl⟩
      | some u =>
        have hmem := List.mem_of_find?_eq_some hfin
        have hp := List.find?_some hfin
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        refine ⟨u, hmem, hp.1, ?_⟩
        cases hd : deadB S m u with
        | false => exact Or.inl rfl
        | true =>
          cases hus : unsupB S m u with
          | false => exact Or.inr rfl
          | true => simp [hd, hus] at hp
    obtain ⟨u, hu, hsa, hfail⟩ := hex
    simp only [supAttacker, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsa
    obtain ⟨hwu, hun⟩ := hsa
    have hlat : latchOK S u w .supersedes = true :=
      latchOK_of_not_unlatched (hevic u hu w .supersedes (by decide) hwu) hun
    have hum : ht u < m := by have := hr.supersedes u hu w hwu; omega
    have hun' : ht u < n := (hr.bound u hu).2
    apply supStep_of_supRounds S hw
    simp only [supStep, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨u, hu, ⟨hwu, hlat⟩, ?_⟩
    rcases hfail with hd | hus
    · left
      have hni : ¬ Inv u := fun hi => by rw [(hK_m.2 u hu hum).mpr hi] at hd; exact Bool.noConfusion hd
      have hEu : Eff u := (pin.pass1.eff_eq u).mpr ⟨(pin.present u).mpr hu, hni⟩
      exact ⟨hloc u hu, (hK_n.1 u hu hun').mpr hEu⟩
    · right
      exact supSet_of_not_unsupB pin hloc hinv hevic hr m u hu hum hus

/-- On a ranked store with all local cells and decided edges, any cell failing `standsB` enters `notLiveList`. -/
theorem notLiveList_of_not_standsB (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X)
    (hloc : ∀ c ∈ S.cells, S.isLocal c = true)
    (hinv : ∀ y ∈ S.cells, ∀ x ∈ S.cells, x ∈ S.invalidates y → decided S y x .invalidates = true)
    (hevic : ∀ y ∈ S.cells, ∀ (x : C) (k : Kind), k ≠ .invalidates → x ∈ edgesOf S y k → decided S y x k = true)
    {rank ht : C → Nat} {n : Nat} (hr : Ranked S rank ht n) :
    ∀ (m : Nat) {c : C}, c ∈ S.cells → rank c < m → standsB S n m c = false → c ∈ notLiveList S n
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, c, hc, hcm, hns => by
    have hK := kernel_iff pin hloc hinv ht hr.invalidates n
    have hcn := (hr.bound c hc).2
    cases he : effB S n c with
    | false =>
      have hni : ¬ Eff c := fun hE => by rw [(hK.1 c hc hcn).mpr hE] at he; exact Bool.noConfusion he
      have hI : Inv c := by
        cases hI : _root_.Classical.em (Inv c) with
        | inl h => exact h
        | inr hn => exact absurd ((pin.pass1.eff_eq c).mpr ⟨(pin.present c).mpr hc, hn⟩) hni
      exact mem_notLiveList_base S hc (by simp [notLiveBase, (hK.2 c hc hcn).mpr hI])
    | true =>
      cases hus : unsupB S n c with
      | false =>
        have hsup := supSet_of_not_unsupB pin hloc hinv hevic hr n c hc hcn hus
        exact mem_notLiveList_base S hc (by simp [notLiveBase, hsup])
      | true =>
        cases hret : retB S n c with
        | false =>
          have hex : ∃ w ∈ S.cells, retAttacker S c w = true ∧ deadB S n w = false := by
            unfold retB at hret
            rw [← Bool.not_eq_true, List.all_eq_true] at hret
            cases hfin : (S.cells.find? fun w => retAttacker S c w && !deadB S n w) with
            | none =>
              exfalso; apply hret; intro w hw
              have hn := List.find?_eq_none.mp hfin w hw
              cases hra : retAttacker S c w with
              | false => rfl
              | true =>
                cases hd : deadB S n w with
                | false => simp [hra, hd] at hn
                | true => rfl
            | some w =>
              have hp := List.find?_some hfin
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
              exact ⟨w, List.mem_of_find?_eq_some hfin, hp.1, hp.2⟩
          obtain ⟨w, hw, hra, hdw⟩ := hex
          simp only [retAttacker, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hra
          have hlat := latchOK_of_not_unlatched (hevic w hw c .retires (by decide) hra.1) hra.2
          have hwn := (hr.bound w hw).2
          have hni : ¬ Inv w := fun hi => by rw [(hK.2 w hw hwn).mpr hi] at hdw; exact Bool.noConfusion hdw
          have hEw : Eff w := (pin.pass1.eff_eq w).mpr ⟨(pin.present w).mpr hw, hni⟩
          have hretd : retDeadB S n c = true := by
            simp only [retDeadB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨w, hw, ⟨⟨hra.1, hloc w hw⟩, hlat⟩, (hK.1 w hw hwn).mpr hEw⟩
          exact mem_notLiveList_base S hc (by simp [notLiveBase, hretd])
        | true =>
          cases hout : outB S c with
          | false =>
            have hex : ∃ u ∈ S.supersedes c, latchOK S c u .supersedes = false := by
              unfold outB at hout
              rw [← Bool.not_eq_true, List.all_eq_true] at hout
              cases hfin : ((S.supersedes c).find? fun u => !latchOK S c u .supersedes) with
              | none =>
                exfalso; apply hout; intro u hu
                have hn := List.find?_eq_none.mp hfin u hu
                cases hl : latchOK S c u .supersedes <;> simp_all
              | some u =>
                have hp := List.find?_some hfin
                simp only [Bool.not_eq_true'] at hp
                exact ⟨u, List.mem_of_find?_eq_some hfin, hp⟩
            obtain ⟨u, hcu, hnlat⟩ := hex
            have hdec := hevic c hc u .supersedes (by decide) hcu
            simp only [decided, hnlat, Bool.false_or] at hdec
            have hunl : unlatchedOwnSupB S c = true := by
              simp only [unlatchedOwnSupB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
              exact ⟨hc, u, hcu, hdec⟩
            exact mem_notLiveList_base S hc (by simp [notLiveBase, hunl])
          | true =>
            have hrel_f : (S.relies c).all (standsB S n m) = false := by
              simp only [standsB, hc, decide_true, hloc c hc, he, hus, hret, hout, Bool.true_and] at hns
              exact hns
            have hex : ∃ r ∈ S.relies c, standsB S n m r = false := by
              cases hfin : ((S.relies c).find? fun r => !standsB S n m r) with
              | none =>
                exfalso
                have htrue : ((S.relies c).all (standsB S n m)) = true := by
                  simp only [List.all_eq_true]
                  intro r hr'
                  have hn := List.find?_eq_none.mp hfin r hr'
                  cases hs : standsB S n m r <;> simp_all
                rw [htrue] at hrel_f; exact Bool.noConfusion hrel_f
              | some r =>
                have hp := List.find?_some hfin
                simp only [Bool.not_eq_true'] at hp
                exact ⟨r, List.mem_of_find?_eq_some hfin, hp⟩
            obtain ⟨r, hrc, hsr⟩ := hex
            by_cases hrCells : r ∈ S.cells
            · have hnlr := notLiveList_of_not_standsB pin hloc hinv hevic hr m hrCells
                (by have := hr.relies c hc r hrc; omega) hsr
              exact mem_notLiveList_relies S hc hrc hnlr
            · exact mem_notLiveList_base S hc (by
                simp only [notLiveBase, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                exact Or.inr ⟨r, hrc, hrCells⟩)

/-- **Completeness of `unfoundedProveCheck`**: on `UFragment`, whenever `groundCheck` rejects `d`,
`unfoundedProveCheck` accepts (`proveUnfounded` builds a valid unfounded set). -/
theorem unfoundedProveCheck_of_not_groundCheck
    (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) (pc : PinComplete S W X)
    {rank ht : C → Nat} {n : Nat} (hr : Ranked S rank ht n) {d : C} (hd : d ∈ S.cells)
    (hu : UFragment S W X Inv d) (hng : groundCheck S n d = false) :
    unfoundedProveCheck S n d = true := by
  unfold unfoundedProveCheck unfoundedCheck proveUnfounded
  let supp := suppClose S (S.cells.length + 1) [d]
  let V := groundCands S n d
  let tbl := V.map fun c => (c, pairs S n c)
  let pr : C → List (C × K) := fun c => (assocOf c tbl).getD []
  let R := groundRounds S pr V
  let G := groundSet S pr V R
  let U := supp.filter fun c => decide (c ∈ S.cells) && decide (c ∉ G)
  have hC : Cands S n pr V := by
    intro c hc
    have hf := (List.mem_filter.mp hc).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    refine ⟨hf.1, hf.2, ?_⟩
    show (assocOf c (V.map fun x => (x, pairs S n x))).getD [] = pairs S n c
    rw [assocOf_map (fun x => pairs S n x) V hc]
    rfl
  have hdG : d ∉ G := by
    intro hdG'
    obtain ⟨o0, e0, he0, -⟩ := edge_run S []
    obtain ⟨out, hrun, hgs, -⟩ := round_run S n hC R o0 he0
    have hacc : groundCheck S n d = true := by
      show acceptsGround S (proveGround S n pr V R) d = true
      unfold acceptsGround proveGround
      rw [run_append, e0]
      simp only [Option.bind_some]
      rw [hrun]
      simp only [decide_eq_true_eq]
      exact hgs _ (List.mem_flatMap.mpr ⟨d, hdG', by simp⟩)
    rw [hacc] at hng
    exact Bool.noConfusion hng
  have hdU : d ∈ U := by
    simp only [U, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨mem_suppClose_self hd, hd, hdG⟩
  change (if !decide (d ∈ U) then false else
    let nl := notLiveList S n
    let invs := standInvList S n
    U.all fun v => decide (v ∈ S.cells) && unfoundedMemberOK S nl invs U v) = true
  rw [if_neg (by simpa using hdU)]
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro v hvU
  have hvU' := List.mem_filter.mp hvU
  have hvSupp : v ∈ supp := hvU'.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvU'
  obtain ⟨hvCells, hvG⟩ := hvU'.2
  refine ⟨hvCells, ?_⟩
  simp only [unfoundedMemberOK, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  cases hvs : standsB S n n v with
  | false =>
    left; left
    exact notLiveList_of_not_standsB pin hu.isLocal hu.invDecided hu.evictDecided hr n hvCells
      (hr.bound v hvCells).1 hvs
  | true =>
    have hvV : v ∈ V := List.mem_filter.mpr ⟨hvSupp, by simp [hvCells, hvs]⟩
    have hstep : groundStep S pr G v = false := by
      cases hst : groundStep S pr G v with
      | false => rfl
      | true =>
        exfalso
        have hv1 : v ∈ groundSet S pr V (R + 1) := (mem_groundSet S).mpr ⟨hvV, hst⟩
        rcases groundRounds_ok S pr V with hle | hstab
        · exact hvG (groundSet_mono_le S hle (groundSet_bound S (R + 1) hv1))
        · exact hvG (stable_all S hstab (R + 1) hv1)
    by_cases hrelG : ∀ r ∈ S.relies v, r ∈ G
    · right
      have hsc := hu.supp v hvSupp
      have hallRel : ((S.relies v).all fun r => decide (r ∈ G)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]; exact hrelG
      unfold groundStep at hstep
      rw [hallRel, Bool.true_and] at hstep
      cases hvs_sch : S.schema v <;> simp only [hvs_sch] at hstep
      case scope | metaSchema | question | projection =>
        exfalso
        rcases hsc.2.2 with ⟨h1, h2, h3, h4, _⟩
        first
          | exact absurd hvs_sch h1
          | exact absurd hvs_sch h2
          | exact absurd hvs_sch h3
          | exact absurd hvs_sch h4
      case contract | decision =>
        have hsch_v : S.schema v = .decision ∨ S.schema v = .contract := by
          simp [hvs_sch]
        simp only [hsc.2.1, decide_true, Bool.true_and, Bool.and_eq_false_imp, decide_eq_true_eq,
          decide_eq_false_iff_not, Nat.not_le] at hstep
        have hpol_v : evalPol S v ∈ S.pols := pc.pols v hvCells hsch_v
        have hthr_v : (dedup ((gpairs pr G v).map Prod.snd)).length < S.thr (evalPol S v) :=
          hstep hpol_v
        have hallLoc : allLocalUpper S (notLiveList S n) U v = true := by
          simp only [allLocalUpper, upperWitnesses, List.all_eq_true, List.mem_filter]
          intro w hw; exact hu.isLocal w hw.1
        have hkey_sub : ∀ k ∈ upperKeys S (notLiveList S n) (standInvList S n) U v,
            k ∈ dedup ((gpairs pr G v).map Prod.snd) := by
          intro k hk
          simp only [upperKeys, mem_dedup, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
            Bool.not_eq_true'] at hk
          obtain ⟨hkK, w, hw_up, hseal, hninv⟩ := hk
          simp only [upperWitnesses, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw_up
          obtain ⟨hwc, ⟨⟨⟨⟨⟨⟨hwU, hws⟩, hwp⟩, hwa⟩, hwatt⟩, hwwit⟩, hwnl⟩⟩ := hw_up
          have hwSupp : w ∈ supp := mem_suppClose_payload hvSupp hwc hwp
          have hw_st : standsB S n n w = true := by
            cases hst' : standsB S n n w with
            | true => rfl
            | false =>
              exact absurd (notLiveList_of_not_standsB pin hu.isLocal hu.invDecided hu.evictDecided hr n hwc
                (hr.bound w hwc).1 hst') hwnl
          have hwG : w ∈ G := by
            cases hg' : _root_.Classical.em (w ∈ G) with
            | inl h => exact h
            | inr hng' =>
              exfalso; apply hwU
              simp only [U, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hwSupp, hwc, hng'⟩
          have hw_seal : endorseOK S w k [] = true := by
            simp only [sealedBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hseal
            simp only [endorseOK, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true,
              decide_eq_true_eq, List.any_eq_true]
            exact ⟨⟨hwc, hu.isLocal w hwc⟩, hseal⟩
          have hw_nw : (S.cells.all fun b => !withdraws S v w k b || downB S n n b) = true := by
            simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
            intro b hbc
            cases hwd : withdraws S v w k b with
            | false => exact Or.inl rfl
            | true =>
              right
              simp only [withdraws, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
                Bool.not_eq_true'] at hwd
              obtain ⟨⟨⟨⟨hbs, hbp⟩, hbi⟩, hbver⟩, hbloc⟩ := hwd
              have hbSupp : b ∈ supp := mem_suppClose_payload hvSupp hbc hbp
              rcases hsc.2.2.2.2.2.2 b hbc hbs hbp hbi with hblive | hbdown
              · exfalso
                have hb_st : standsB S n n b = true :=
                  stands_of_cone pin (hu.fragment hbSupp) hr hblive n b (hr.bound b hbc).1 Cone.self
                have hbl := hu.isLocal b hbc
                have hbSeal : sealedBy S b k = true := by
                  rcases hbloc with hnl | hbsl
                  · rw [hbl] at hnl; exact Bool.noConfusion hnl
                  · exact hbsl
                have hinvS : invalidStanding S (standInvList S n) v (S.verdict w).verifier k = true := by
                  refine List.any_eq_true.mpr ⟨b, ?_, ?_⟩
                  · simp only [standInvList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨⟨hbc, ⟨⟨hbl, hbs⟩, hbi⟩⟩, hb_st⟩
                  · simp [hbp, hbver, hbSeal]
                rw [hinvS] at hninv
                exact Bool.noConfusion hninv
              · exact downB_of pin (hu.fragment hvSupp) hr n b (hr.bound b hbc).1 hbdown
          have hw_cnt : countable S n v w = true := by
            simp only [countable, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨⟨hws, hwp⟩, hwa⟩, hwatt⟩, hwwit⟩, hw_st⟩
          have hpair : (w, k) ∈ pairs S n v := by
            unfold pairs
            exact List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨hwc, hw_cnt⟩,
              List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hkK, by simp [hw_seal, hw_nw]⟩, rfl⟩⟩
          have hprv : (w, k) ∈ pr v := by
            have hvV' : v ∈ V := hvV
            rw [(hC v hvV').2.2]
            exact hpair
          exact mem_dedup.mpr (List.mem_map.mpr ⟨(w, k), (mem_gpairs (pr := pr)).mpr ⟨hprv, hwG⟩, rfl⟩)
        have hlen : (upperKeys S (notLiveList S n) (standInvList S n) U v).length ≤
            (dedup ((gpairs pr G v).map Prod.snd)).length :=
          nodup_length_le (by unfold upperKeys; exact nodup_dedup _) hkey_sub
        simp only [quorumMissB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨hvCells, by simp [hvs_sch]⟩, hsc.2.1⟩, hpol_v⟩, hallLoc⟩, by omega⟩
      all_goals simp at hstep
    · left; right
      -- ∃ r ∈ S.relies v, r ∉ G; since standsB S n n v = true, r ∈ S.cells, so r ∈ U
      cases hfin : ((S.relies v).find? fun r => !decide (r ∈ G)) with
      | none =>
        exfalso; apply hrelG; intro r hr'
        have hn := List.find?_eq_none.mp hfin r hr'
        cases hg' : decide (r ∈ G) with
        | true => exact decide_eq_true_eq.mp hg'
        | false => simp [hg'] at hn
      | some r =>
        have hr' := List.mem_of_find?_eq_some hfin
        have hrnG : r ∉ G := by
          have hp := List.find?_some hfin
          simpa using hp
        have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hr.bound v hvCells).1
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
        have hst_r : standsB S n k r = true := by
          have hvs' : standsB S n (k + 1) v = true := by
            rw [show k + 1 = k.succ from rfl, ← hk]; exact hvs
          simp only [standsB, Bool.and_eq_true, List.all_eq_true] at hvs'
          exact hvs'.2 r hr'
        have hrCells : r ∈ S.cells := (standsB_sound pin k hst_r).1
        have hrU : r ∈ U := by
          simp only [U, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨mem_suppClose_relies hvSupp hr' hrCells, hrCells, hrnG⟩
        exact ⟨r, hr', hrU⟩

/-- **Decidable dichotomy on `UFragment`**: at least one of `--ground` and `--prove-unfounded` accepts. -/
theorem groundCheck_or_unfoundedProveCheck
    (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) (pc : PinComplete S W X)
    {rank ht : C → Nat} {n : Nat} (hr : Ranked S rank ht n) {d : C} (hd : d ∈ S.cells)
    (hu : UFragment S W X Inv d) :
    groundCheck S n d = true ∨ unfoundedProveCheck S n d = true := by
  cases hg : groundCheck S n d with
  | true => exact Or.inl rfl
  | false => exact Or.inr (unfoundedProveCheck_of_not_groundCheck pin pc hr hd hu hg)

/-- **`vars1witness --prove-unfounded` decides `¬ Grounded` on `UFragment`**. -/
theorem unfoundedProveCheck_iff_not_grounded
    (pin : Pin S W AE Present isIntrinsic Auth Inv Eff Ret Acc X) (pc : PinComplete S W X)
    (hwmax : WmaxFaithful W X S.cells wmax) (hcnt : CntFaithful W X S.cells cnt)
    {rank ht : C → Nat} {n : Nat} (hr : Ranked S rank ht n) {d : C} (hd : d ∈ S.cells)
    (hu : UFragment S W X Inv d) :
    unfoundedProveCheck S n d = true ↔ ¬ Grounded W X wmax cnt d := by
  constructor
  · exact unfoundedCheck_sound pin pc hwmax hcnt
  · intro hng
    rcases groundCheck_or_unfoundedProveCheck pin pc hr hd hu with hg | hup
    · exact absurd (witness_ground_sound pin hwmax hcnt hg) hng
    · exact hup

end Complete

end Vars1.Witness
