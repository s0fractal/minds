import Vars1.ExecFrame

/-!
# Soundness, Completeness, and Frame/Delta Duality (`Vars1/ExecFrameProof`)

Proves with zero `sorry` and zero custom axioms:
* `clos_iff_rtc` — array-accelerated BFS closure `clos` computes exact `Vars1.RTC` reachability.
* `execFrame_guard_settled_iff` & `execFrame_guard_grounded_iff` — `execFrame`'s `guard`
  matches `Vars1.InSettled` and `Vars1.InGrounded` (`Vars1/Delta.lean`).
* `execDirty_iff_execTouches` — exact forward/backward duality: for every valid tip `F`,
  delta `D`, grounded mode `g`, and evaluated cell `d < F.n`,
  `(execDirty F g D).getD d false = true ↔ execTouches F d g D = true`.
* `execFrame_settled_sub_grounded` — monotonicity between Settled and Grounded frames.
-/

namespace Vars1.Exec

/-! ## Clean `Array.getD` wrappers (Lean 4.31 core only) -/

theorem getD_set_eq {α : Type} (a : Array α) (i w : Nat) (d x : α) (h : i < a.size) :
    (a.set i x h).getD w d = if w = i then x else a.getD w d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set]
  by_cases hw : w = i
  · subst hw; simp
  · simp [hw, Ne.symm hw]

theorem getD_ofFn_lt {α : Type} {n w : Nat} (f : Fin n → α) (d : α) (hw : w < n) :
    (Array.ofFn f).getD w d = f ⟨w, hw⟩ := by
  simp [Array.getD_eq_getD_getElem?, hw]

theorem getD_replicate_lt {α : Type} {n w : Nat} (x d : α) (hw : w < n) :
    (Array.replicate n x).getD w d = x := by
  simp [Array.getD_eq_getD_getElem?, hw]

theorem getD_false_of_ge {a : Array Bool} {n i : Nat} (hs : a.size = n) (hge : n ≤ i) :
    a.getD i false = false := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
  rfl

theorem getD_lt_of_true {a : Array Bool} {n i : Nat} (hs : a.size = n) (ht : a.getD i false = true) :
    i < n := by
  by_cases hi : i < n
  · exact hi
  · have hf := getD_false_of_ge hs (Nat.le_of_not_lt hi)
    rw [hf] at ht; contradiction

/-! ## Basic array and list helper lemmas -/

theorem markListGo_size : ∀ (xs : List Nat) (a : Array Bool), (markListGo xs a).size = a.size
  | [], _ => rfl
  | i :: rest, a => by
      simp only [markListGo]
      rw [markListGo_size rest _]
      split <;> simp

theorem getD_markListGo : ∀ (xs : List Nat) (a : Array Bool) (i : Nat), i < a.size →
    ((markListGo xs a).getD i false = true ↔ i ∈ xs ∨ a.getD i false = true)
  | [], a, i, _ => by simp [markListGo]
  | x :: rest, a, i, hi => by
      simp only [markListGo]
      have hs : (if h : x < a.size then a.set x true h else a).size = a.size := by split <;> simp
      rw [getD_markListGo rest _ i (hs.symm ▸ hi)]
      by_cases hx : x < a.size
      · simp only [dif_pos hx, getD_set_eq a x i false true hx]
        by_cases hix : i = x
        · subst hix; simp
        · simp [List.mem_cons, hix]
      · simp only [dif_neg hx, List.mem_cons]
        have hne : i ≠ x := fun h => hx (h ▸ hi)
        simp [hne]

theorem markArr_size (n : Nat) (xs : List Nat) : (markArr n xs).size = n := by
  simp [markArr, markListGo_size]

theorem getD_markArr {n : Nat} (xs : List Nat) {i : Nat} (hi : i < n) :
    (markArr n xs).getD i false = true ↔ i ∈ xs := by
  have hi' : i < (Array.replicate n false).size := by simpa using hi
  have := getD_markListGo xs (Array.replicate n false) i hi'
  simpa [markArr, getD_replicate_lt false false hi] using this

theorem addEdgesGo_size : ∀ es (acc : Array (List Nat)), (addEdgesGo es acc).size = acc.size
  | [], _ => rfl
  | (_, y) :: rest, acc => by
      simp only [addEdgesGo]
      rw [addEdgesGo_size rest _]
      split <;> simp

theorem mem_addEdgesGo : ∀ es (acc : Array (List Nat)) (y u : Nat), y < acc.size →
    (u ∈ (addEdgesGo es acc).getD y [] ↔ (u, y) ∈ es ∨ u ∈ acc.getD y [])
  | [], acc, y, u, _ => by simp [addEdgesGo]
  | (x, y') :: rest, acc, y, u, hy => by
      simp only [addEdgesGo]
      have hs : (if h : y' < acc.size then acc.set y' (x :: acc[y']) h else acc).size = acc.size := by
        split <;> simp
      rw [mem_addEdgesGo rest _ y u (hs.symm ▸ hy)]
      by_cases hy' : y' < acc.size
      · simp only [dif_pos hy', getD_set_eq acc y' y [] (x :: acc[y']) hy']
        by_cases heq : y = y'
        · subst heq
          have hacc : acc.getD y [] = acc[y] := by simp [Array.getD_eq_getD_getElem?, hy]
          rw [if_pos rfl, List.mem_cons, hacc, List.mem_cons]
          simp [or_left_comm, or_assoc]
        · have hne' : y' ≠ y := Ne.symm heq
          rw [if_neg heq, List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          · rintro ((⟨_, h2⟩ | h) | h)
            · exact absurd h2.symm hne'
            · exact Or.inl h
            · exact Or.inr h
      · simp only [dif_neg hy', List.mem_cons, Prod.mk.injEq]
        have hne : y' ≠ y := fun h => hy' (h ▸ hy)
        constructor
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((⟨_, h2⟩ | h) | h)
          · exact absurd h2.symm hne
          · exact Or.inl h
          · exact Or.inr h

theorem mem_buildRevAdj (size : Nat) (edges : List (Nat × Nat)) {y u : Nat} (hy : y < size) :
    u ∈ (buildRevAdj size edges).getD y [] ↔ (u, y) ∈ edges := by
  have hy' : y < (Array.replicate size ([] : List Nat)).size := by simpa using hy
  have := mem_addEdgesGo edges (Array.replicate size []) y u hy'
  simpa [buildRevAdj, getD_replicate_lt ([] : List Nat) [] hy] using this

theorem mem_collectPairs (n : Nat) (fwd : Nat → List Nat) (x y : Nat) :
    (x, y) ∈ collectPairs n fwd ↔ x < n ∧ y ∈ fwd x := by
  simp [collectPairs]

theorem mem_mkRevAdj (n : Nat) (fwd : Nat → List Nat) {y x : Nat} (hy : y < n) :
    x ∈ (mkRevAdj n fwd).getD y [] ↔ x < n ∧ y ∈ fwd x := by
  rw [mkRevAdj, mem_buildRevAdj n (collectPairs n fwd) hy, mem_collectPairs]

theorem mem_mkFwdArr (n : Nat) (fwd : Nat → List Nat) {x y : Nat} (hx : x < n) :
    y ∈ (mkFwdArr n fwd).getD x [] ↔ y ∈ fwd x := by
  rw [mkFwdArr, getD_ofFn_lt _ [] hx]

theorem mem_boolArrToList (a : Array Bool) (i : Nat) :
    i ∈ boolArrToList a ↔ i < a.size ∧ a.getD i false = true := by
  simp [boolArrToList]

theorem foldl_markListGo_size {α : Type} (f : α → List Nat) :
    ∀ (xs : List α) (a : Array Bool), (xs.foldl (fun acc x => markListGo (f x) acc) a).size = a.size
  | [], _ => rfl
  | x :: rest, a => by
      simp only [List.foldl_cons]
      rw [foldl_markListGo_size f rest _, markListGo_size]

theorem getD_foldl_markListGo {α : Type} (f : α → List Nat) :
    ∀ (xs : List α) (a : Array Bool) (i : Nat), i < a.size →
      ((xs.foldl (fun acc x => markListGo (f x) acc) a).getD i false = true ↔
        (∃ x ∈ xs, i ∈ f x) ∨ a.getD i false = true)
  | [], a, i, _ => by simp
  | x :: rest, a, i, hi => by
      simp only [List.foldl_cons]
      have hs : (markListGo (f x) a).size = a.size := markListGo_size _ _
      rw [getD_foldl_markListGo f rest _ i (hs.symm ▸ hi), getD_markListGo (f x) a i hi]
      constructor
      · rintro (⟨y, hy, hfy⟩ | (hfx | ha))
        · exact Or.inl ⟨y, List.mem_cons_of_mem x hy, hfy⟩
        · exact Or.inl ⟨x, List.mem_cons_self, hfx⟩
        · exact Or.inr ha
      · rintro (⟨y, hy, hfy⟩ | ha)
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inr (Or.inl hfy)
          · exact Or.inl ⟨y, hy', hfy⟩
        · exact Or.inr (Or.inr ha)

/-! ## `clos_iff_rtc`: exact array closure equivalence with `Vars1.RTC` -/

theorem closStep_size (n : Nat) (revAdj : Array (List Nat)) (cur : Array Bool) :
    (closStep n revAdj cur).size = n := by
  simp [closStep]

theorem getD_closStep (n : Nat) (revAdj : Array (List Nat)) (cur : Array Bool) {y : Nat} (hy : y < n) :
    (closStep n revAdj cur).getD y false =
      (cur.getD y false || (revAdj.getD y []).any (fun x => cur.getD x false)) := by
  rw [closStep, getD_ofFn_lt _ false hy]

theorem closStep_mono (n : Nat) (revAdj : Array (List Nat)) (cur : Array Bool)
    {y : Nat} (hy : y < n) (hc : cur.getD y false = true) :
    (closStep n revAdj cur).getD y false = true := by
  rw [getD_closStep n revAdj cur hy, hc]; rfl

theorem closLoop_size (n : Nat) (revAdj : Array (List Nat)) :
    ∀ k (cur : Array Bool), cur.size = n → (closLoop n revAdj k cur).size = n
  | 0, _, h => h
  | k + 1, cur, h => by
      simp only [closLoop]
      split
      · exact h
      · exact closLoop_size n revAdj k _ (closStep_size n revAdj cur)

theorem closLoop_mono (n : Nat) (revAdj : Array (List Nat)) :
    ∀ k (cur : Array Bool) {y : Nat}, cur.size = n → y < n →
      cur.getD y false = true → (closLoop n revAdj k cur).getD y false = true
  | 0, _, _, _, _, hyc => hyc
  | k + 1, cur, y, hsz, hy, hyc => by
      simp only [closLoop]
      split
      · exact hyc
      · exact closLoop_mono n revAdj k _ (closStep_size n revAdj cur) hy
          (closStep_mono n revAdj cur hy hyc)

theorem closLoop_sound (n : Nat) (revAdj : Array (List Nat)) (init : Array Bool)
    (hinit : init.size = n) (hr : ∀ x y, y < n → x ∈ revAdj.getD y [] → x < n) :
    ∀ k (cur : Array Bool), cur.size = n →
      (∀ u, u < n → cur.getD u false = true →
        ∃ x, x < n ∧ init.getD x false = true ∧
          RTC (fun a b => a < n ∧ b < n ∧ a ∈ revAdj.getD b []) x u) →
      ∀ y, y < n → (closLoop n revAdj k cur).getD y false = true →
        ∃ x, x < n ∧ init.getD x false = true ∧
          RTC (fun a b => a < n ∧ b < n ∧ a ∈ revAdj.getD b []) x y
  | 0, cur, _, inv, y, hy, hyc => inv y hy hyc
  | k + 1, cur, hsz, inv, y, hy, hyc => by
      simp only [closLoop] at hyc
      split at hyc
      · exact inv y hy hyc
      · refine closLoop_sound n revAdj init hinit hr k (closStep n revAdj cur)
          (closStep_size n revAdj cur) ?_ y hy hyc
        intro u hu hstep
        rw [getD_closStep n revAdj cur hu, Bool.or_eq_true] at hstep
        rcases hstep with hcu | hany
        · exact inv u hu hcu
        · rw [List.any_eq_true] at hany
          rcases hany with ⟨w, hwmem, hcw⟩
          have hwlt := hr w u hu hwmem
          rcases inv w hwlt hcw with ⟨x, hxlt, hxinit, hrtc⟩
          exact ⟨x, hxlt, hxinit, .tail hrtc ⟨hwlt, hu, hwmem⟩⟩

def countTrue (n : Nat) (a : Array Bool) : Nat :=
  ((List.range n).filter fun i => a.getD i false).length

theorem countTrue_le (n : Nat) (a : Array Bool) : countTrue n a ≤ n := by
  unfold countTrue
  have hle := List.length_filter_le (fun i => a.getD i false) (List.range n)
  simpa using hle

theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.filter_cons]
      cases hpa : p a
      · cases q a <;> simp <;> omega
      · have hqa := h a List.mem_cons_self hpa
        simp [hqa]; omega

theorem filter_length_lt_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true) (y : α) (hy : y ∈ l)
    (hq : q y = true) (hp : p y = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hy
  | cons a rest ih =>
      have hle : ∀ z ∈ rest, p z = true → q z = true := fun z hz => h z (List.mem_cons_of_mem a hz)
      have hfilt := filter_length_le_of_imp p q rest hle
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hy with rfl | hyl
      · simp [hq, hp]; omega
      · have ih' := ih hle hyl
        cases hpa : p a
        · cases q a <;> simp <;> omega
        · have hqa := h a List.mem_cons_self hpa
          simp [hqa]; omega

theorem closStep_eq_or_countTrue_lt (n : Nat) (revAdj : Array (List Nat)) (cur : Array Bool)
    (hsz : cur.size = n) (hne : closStep n revAdj cur ≠ cur) :
    countTrue n cur < countTrue n (closStep n revAdj cur) := by
  have hex : ∃ i, i < n ∧ cur.getD i false = false ∧ (closStep n revAdj cur).getD i false = true := by
    by_cases hno : ∀ i, i < n → cur.getD i false = (closStep n revAdj cur).getD i false
    · exfalso; apply hne
      apply Array.ext
      · rw [closStep_size, hsz]
      · intro i h1 h2
        have hlt : i < n := hsz ▸ h2
        have heq := hno i hlt
        have hc : cur.getD i false = cur[i] := by simp [Array.getD_eq_getD_getElem?, h2]
        have hs : (closStep n revAdj cur).getD i false = (closStep n revAdj cur)[i] := by
          simp [Array.getD_eq_getD_getElem?, h1]
        exact (hs.symm.trans heq.symm).trans hc
    · have hex' : ∃ i, i < n ∧ cur.getD i false ≠ (closStep n revAdj cur).getD i false := by
        by_cases hhex : ∃ i, i < n ∧ cur.getD i false ≠ (closStep n revAdj cur).getD i false
        · exact hhex
        · exfalso; apply hno; intro i hi
          by_cases heq : cur.getD i false = (closStep n revAdj cur).getD i false
          · exact heq
          · exact absurd ⟨i, hi, heq⟩ hhex
      rcases hex' with ⟨i, hi, hne_i⟩
      cases hc : cur.getD i false
      · cases hs : (closStep n revAdj cur).getD i false
        · exact absurd (hc.trans hs.symm) hne_i
        · exact ⟨i, hi, hc, hs⟩
      · have hm := closStep_mono n revAdj cur hi hc
        rw [hc, hm] at hne_i
        exact absurd rfl hne_i
  rcases hex with ⟨y, hylt, hyf, hyt⟩
  unfold countTrue
  exact filter_length_lt_of_imp (fun i => cur.getD i false) (fun i => (closStep n revAdj cur).getD i false)
    (List.range n) (fun x hx hcx => closStep_mono n revAdj cur (List.mem_range.mp hx) hcx)
    y (List.mem_range.mpr hylt) hyt hyf

theorem closLoop_fixed (n : Nat) (revAdj : Array (List Nat)) :
    ∀ k (cur : Array Bool), cur.size = n → n ≤ countTrue n cur + k →
      closStep n revAdj (closLoop n revAdj k cur) = closLoop n revAdj k cur
  | 0, cur, hsz, hk => by
      by_cases hne : closStep n revAdj cur = cur
      · exact hne
      · have hlt := closStep_eq_or_countTrue_lt n revAdj cur hsz hne
        have hle := countTrue_le n (closStep n revAdj cur)
        omega
  | k + 1, cur, hsz, hk => by
      simp only [closLoop]
      by_cases hbeq : (closStep n revAdj cur == cur) = true
      · simp only [hbeq, ↓reduceIte]
        exact beq_iff_eq.mp hbeq
      · have hne_b : (closStep n revAdj cur == cur) = false := Bool.eq_false_iff.mpr hbeq
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
        have hne : closStep n revAdj cur ≠ cur := fun h => hbeq (beq_iff_eq.mpr h)
        have hlt := closStep_eq_or_countTrue_lt n revAdj cur hsz hne
        exact closLoop_fixed n revAdj k (closStep n revAdj cur) (closStep_size n revAdj cur) (by omega)

theorem clos_size (n : Nat) (revAdj : Array (List Nat)) (init : Array Bool) (hsz : init.size = n) :
    (clos n revAdj init).size = n :=
  closLoop_size n revAdj n init hsz

theorem clos_fixed (n : Nat) (revAdj : Array (List Nat)) (init : Array Bool) (hsz : init.size = n) :
    closStep n revAdj (clos n revAdj init) = clos n revAdj init :=
  closLoop_fixed n revAdj n init hsz (by omega)

theorem clos_iff_rtc (n : Nat) (revAdj : Array (List Nat)) (init : Array Bool)
    (hsz : init.size = n) (hr : ∀ x y, y < n → x ∈ revAdj.getD y [] → x < n) :
    ∀ y, y < n →
      ((clos n revAdj init).getD y false = true ↔
        ∃ x, x < n ∧ init.getD x false = true ∧
          RTC (fun a b => a < n ∧ b < n ∧ a ∈ revAdj.getD b []) x y) := by
  intro y hy
  constructor
  · intro hclos
    exact closLoop_sound n revAdj init hsz hr n init hsz
      (fun u hu hui => ⟨u, hu, hui, .refl u⟩) y hy hclos
  · rintro ⟨x, hxlt, hxinit, hrtc⟩
    have hres_x : (clos n revAdj init).getD x false = true :=
      closLoop_mono n revAdj n init hsz hxlt hxinit
    have hfix := clos_fixed n revAdj init hsz
    induction hrtc with
    | refl => exact hres_x
    | @tail b c _ hab ih =>
        rcases hab with ⟨hlt_b, hlt_c, hmem⟩
        have hb_res := ih hlt_b
        have hstep_c : (closStep n revAdj (clos n revAdj init)).getD c false = true := by
          rw [getD_closStep n revAdj _ hlt_c, Bool.or_eq_true]
          right
          rw [List.any_eq_true]
          exact ⟨b, hmem, hb_res⟩
        simpa [hfix] using hstep_c

/-! ## `FrameIndex` correctness against `JudgeRel`, `NamedCellRel`, `RelRel`, `BRel` -/

theorem mem_directTargets_lt (F : FrameFacts) (hv : F.Valid) {w v : Nat} (hw : w < F.n)
    (hm : v ∈ directTargets (F.cell w)) : v < F.n := by
  simp only [directTargets] at hm
  split at hm
  · cases hp : (F.cell w).payload with
    | none => rw [hp] at hm; exact hv.attests w v hw hm
    | some p =>
        rw [hp] at hm
        rcases List.mem_cons.mp hm with rfl | ha
        · exact hv.payload w v hw hp
        · exact hv.attests w v hw ha
  · exact hv.attests w v hw hm

theorem mem_directJudgesOf (F : FrameFacts) (v w : Nat) (hv : v < F.n) :
    w ∈ (buildFrameIndex F).directJudgesOf.getD v [] ↔ DirectJudgeRel F v w := by
  simp only [buildFrameIndex]
  rw [mem_mkRevAdj F.n (fun w => directTargets (F.cell w)) hv]
  rfl

theorem mem_onNamed (F : FrameFacts) (k w : Nat) (hk : k < F.kCnt) :
    w ∈ (buildFrameIndex F).onNamed.getD k [] ↔
      w < F.n ∧ (F.cell w).isVerdict = true ∧ (F.cell w).namedKey = some k := by
  simp only [buildFrameIndex]
  have hk' : k < (Array.replicate F.kCnt ([] : List Nat)).size := by simpa using hk
  rw [mem_addEdgesGo _ _ k w hk', getD_replicate_lt ([] : List Nat) [] hk]
  simp only [List.mem_map, Prod.mk.injEq, List.mem_filterMap, List.mem_range, namedKeyPairs,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨k', w'⟩, ⟨⟨x, hx, hres⟩, h1, h2⟩⟩
    subst h1; subst h2
    by_cases hisv : (F.cell x).isVerdict = true
    · simp only [hisv, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hres
      rcases hres with ⟨k0, hk0, rfl, rfl⟩
      exact ⟨hx, hisv, hk0⟩
    · have hf : (F.cell x).isVerdict = false := Bool.eq_false_iff.mpr hisv
      simp [hf] at hres
  · rintro ⟨hw, hisv, hnk⟩
    refine ⟨(k, w), ⟨w, hw, ?_⟩, rfl, rfl⟩
    simp [hisv, hnk]

theorem mem_onNamedCell (F : FrameFacts) (m w : Nat) (hm : m < F.n) :
    w ∈ (buildFrameIndex F).onNamedCell.getD m [] ↔
      w < F.n ∧ (F.cell w).isVerdict = true ∧ (F.cell w).namedCell = some m := by
  simp only [buildFrameIndex]
  have hm' : m < (Array.replicate F.n ([] : List Nat)).size := by simpa using hm
  rw [mem_addEdgesGo _ _ m w hm', getD_replicate_lt ([] : List Nat) [] hm]
  simp only [List.mem_map, Prod.mk.injEq, List.mem_filterMap, List.mem_range, namedCellPairs,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨m', w'⟩, ⟨⟨x, hx, hres⟩, h1, h2⟩⟩
    subst h1; subst h2
    by_cases hisv : (F.cell x).isVerdict = true
    · simp only [hisv, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hres
      rcases hres with ⟨m0, hm0, rfl, rfl⟩
      exact ⟨hx, hisv, hm0⟩
    · have hf : (F.cell x).isVerdict = false := Bool.eq_false_iff.mpr hisv
      simp [hf] at hres
  · rintro ⟨hw, hisv, hnc⟩
    refine ⟨(m, w), ⟨w, hw, ?_⟩, rfl, rfl⟩
    simp [hisv, hnc]

theorem mem_judgesOfList (F : FrameFacts) (hv : F.Valid) {v j : Nat} (hvn : v < F.n) :
    j ∈ judgesOfList F (buildFrameIndex F) v ↔ JudgeRel F v j := by
  simp only [judgesOfList, List.mem_append, List.mem_flatMap, JudgeRel]
  rw [mem_directJudgesOf F v j hvn]
  constructor
  · rintro (hd | ⟨w, hwdir, hvia⟩)
    · exact ⟨hd.1, Or.inl hd⟩
    · have hwdir' := (mem_directJudgesOf F v w hvn).mp hwdir
      by_cases hisv : (F.cell w).isVerdict = true
      · simp only [hisv, ↓reduceIte] at hvia
        cases hnk : (F.cell w).namedKey with
        | none => simp [hnk] at hvia
        | some k =>
            rw [hnk] at hvia
            have hk := hv.namedKey w k hwdir'.1 hisv hnk
            rcases (mem_onNamed F k j hk).mp hvia with ⟨hj, hjv, hjnk⟩
            exact ⟨hj, Or.inr ⟨k, w, hwdir', hisv, hnk, hjv, hjnk⟩⟩
      · have hf : (F.cell w).isVerdict = false := Bool.eq_false_iff.mpr hisv
        simp [hf] at hvia
  · rintro ⟨hj, hd | ⟨k, w, hwdir, hisv, hnk, hjv, hjnk⟩⟩
    · exact Or.inl hd
    · right
      refine ⟨w, (mem_directJudgesOf F v w hvn).mpr hwdir, ?_⟩
      simp only [hisv, hnk, ↓reduceIte]
      exact (mem_onNamed F k j (hv.namedKey w k hwdir.1 hisv hnk)).mpr ⟨hj, hjv, hjnk⟩

theorem mem_namedCellsOfList (F : FrameFacts) (hv : F.Valid) {v m : Nat} (hvn : v < F.n) :
    m ∈ namedCellsOfList F (buildFrameIndex F) v ↔ NamedCellRel F v m := by
  simp only [namedCellsOfList, List.mem_filterMap, NamedCellRel]
  constructor
  · rintro ⟨w, hwdir, hm⟩
    have hwdir' := (mem_directJudgesOf F v w hvn).mp hwdir
    by_cases hisv : (F.cell w).isVerdict = true
    · simp only [hisv, ↓reduceIte] at hm
      exact ⟨hv.namedCell w m hwdir'.1 hm, w, hwdir', hisv, hm⟩
    · have hf : (F.cell w).isVerdict = false := Bool.eq_false_iff.mpr hisv
      simp [hf] at hm
  · rintro ⟨_, w, hwdir, hisv, hnc⟩
    refine ⟨w, (mem_directJudgesOf F v w hvn).mpr hwdir, ?_⟩
    simp [hisv, hnc]

theorem mem_judgedBy (F : FrameFacts) (hv : F.Valid) {v j : Nat} (hjn : j < F.n) (_ : v < F.n) :
    v ∈ judgedBy F (buildFrameIndex F) j ↔ JudgeRel F v j := by
  simp only [judgedBy, hjn, ↓reduceIte, List.mem_append]
  constructor
  · rintro (hdir | hsh)
    · exact ⟨hjn, Or.inl ⟨hjn, hdir⟩⟩
    · by_cases hjv : (F.cell j).isVerdict = true
      · simp only [hjv, ↓reduceIte] at hsh
        cases hnk : (F.cell j).namedKey with
        | none => simp [hnk] at hsh
        | some k =>
            rw [hnk, List.mem_flatMap] at hsh
            rcases hsh with ⟨w, hwon, hwtgt⟩
            rcases (mem_onNamed F k w (hv.namedKey j k hjn hjv hnk)).mp hwon with ⟨hw, hwv, hwnk⟩
            exact ⟨hjn, Or.inr ⟨k, w, ⟨hw, hwtgt⟩, hwv, hwnk, hjv, hnk⟩⟩
      · have hf : (F.cell j).isVerdict = false := Bool.eq_false_iff.mpr hjv
        simp [hf] at hsh
  · rintro ⟨_, hdir | ⟨k, w, ⟨hw, hwtgt⟩, hwv, hwnk, hjv, hjnk⟩⟩
    · exact Or.inl hdir.2
    · right
      have hwon := (mem_onNamed F k w (hv.namedKey j k hjn hjv hjnk)).mpr ⟨hw, hwv, hwnk⟩
      simp only [hjv, hjnk, ↓reduceIte, List.mem_flatMap]
      exact ⟨w, hwon, hwtgt⟩

theorem mem_namedFor (F : FrameFacts) (_ : F.Valid) {v m : Nat} (hmn : m < F.n) (_ : v < F.n) :
    v ∈ namedFor F (buildFrameIndex F) m ↔ NamedCellRel F v m := by
  simp only [namedFor, hmn, ↓reduceIte, List.mem_flatMap]
  constructor
  · rintro ⟨w, hwon, hwtgt⟩
    rcases (mem_onNamedCell F m w hmn).mp hwon with ⟨hw, hwv, hwnc⟩
    exact ⟨hmn, w, ⟨hw, hwtgt⟩, hwv, hwnc⟩
  · rintro ⟨_, w, ⟨hw, hwtgt⟩, hwv, hwnc⟩
    exact ⟨w, (mem_onNamedCell F m w hmn).mpr ⟨hw, hwv, hwnc⟩, hwtgt⟩

theorem mem_relRev (F : FrameFacts) (_ : F.Valid) {x r : Nat} (hr : r < F.n) :
    x ∈ (buildFrameIndex F).relRev.getD r [] ↔ RelRel F x r := by
  simp only [buildFrameIndex]
  rw [mem_mkRevAdj F.n (fun x => (F.cell x).relies) hr, RelRel]
  constructor
  · rintro ⟨hx, hmem⟩; exact ⟨hx, hr, hmem⟩
  · rintro ⟨hx, _, hmem⟩; exact ⟨hx, hmem⟩

theorem mem_relFwd (F : FrameFacts) (hv : F.Valid) {x r : Nat} (hx : x < F.n) :
    r ∈ (buildFrameIndex F).relFwd.getD x [] ↔ RelRel F x r := by
  simp only [buildFrameIndex]
  rw [mem_mkFwdArr F.n (fun x => (F.cell x).relies) hx, RelRel]
  constructor
  · intro hmem; exact ⟨hx, hv.relies x r hx hmem, hmem⟩
  · rintro ⟨_, _, hmem⟩; exact hmem

theorem mem_bRev (F : FrameFacts) (hv : F.Valid) {x y : Nat} (hy : y < F.n) :
    x ∈ (buildFrameIndex F).bRev.getD y [] ↔ BRel F x y := by
  simp only [buildFrameIndex]
  rw [getD_ofFn_lt _ [] hy, List.mem_append, mem_mkRevAdj F.n (fun x => (F.cell x).supersedes) hy, BRel]
  constructor
  · rintro (⟨hx, hsup⟩ | hev)
    · exact ⟨hx, hy, Or.inl hsup⟩
    · exact ⟨hv.evict y x hy hev, hy, Or.inr hev⟩
  · rintro ⟨hx, _, hsup | hev⟩
    · exact Or.inl ⟨hx, hsup⟩
    · exact Or.inr hev

theorem mem_bFwd (F : FrameFacts) (hv : F.Valid) {x y : Nat} (hx : x < F.n) :
    y ∈ (buildFrameIndex F).bFwd.getD x [] ↔ BRel F x y := by
  simp only [buildFrameIndex]
  rw [getD_ofFn_lt _ [] hx, List.mem_append, mem_mkRevAdj F.n (fun y => (F.cell y).evict) hx, BRel]
  constructor
  · rintro (hsup | ⟨hy, hev⟩)
    · exact ⟨hx, hv.supersedes x y hx hsup, Or.inl hsup⟩
    · exact ⟨hx, hy, Or.inr hev⟩
  · rintro ⟨_, hy, hsup | hev⟩
    · exact Or.inl hsup
    · exact Or.inr ⟨hy, hev⟩

theorem rtc_congr {α : Type} {R S : α → α → Prop} (h : ∀ x y, R x y ↔ S x y) {a b : α} :
    RTC R a b ↔ RTC S a b := by
  constructor
  · intro hrtc
    induction hrtc with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih ((h _ _).mp step)
  · intro hrtc
    induction hrtc with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih ((h _ _).mpr step)

theorem rtc_trans {α : Type} {R : α → α → Prop} {a b c : α} (hab : RTC R a b) (hbc : RTC R b c) :
    RTC R a c := by
  induction hbc with
  | refl => exact hab
  | tail _ step ih => exact .tail ih step

/-! ## Forward `execFrame` characterization (`InSettled`, `InGrounded`, fields) -/

theorem markRootOptJ_size (F : FrameFacts) (v : Nat) (arr : Array Bool) :
    (markRootOptJ F (buildFrameIndex F) v arr).size = arr.size := by
  simp [markRootOptJ, markListGo_size]

theorem getD_markRootOptJ (F : FrameFacts) (hv : F.Valid) {v x : Nat}
    (hvn : v < F.n) (hxn : x < F.n) (arr : Array Bool) (hsz : arr.size = F.n) :
    (markRootOptJ F (buildFrameIndex F) v arr).getD x false = true ↔
      Opt (JRel F) v x ∨ arr.getD x false = true := by
  let ix := buildFrameIndex F
  have h1 : (markListGo [v] arr).size = F.n := (markListGo_size _ _).trans hsz
  have h2 : (markListGo (judgesOfList F ix v) (markListGo [v] arr)).size = F.n :=
    (markListGo_size _ _).trans h1
  simp only [markRootOptJ]
  rw [getD_markListGo _ _ x (h2.symm ▸ hxn)]
  rw [getD_markListGo _ _ x (h1.symm ▸ hxn)]
  rw [getD_markListGo [v] arr x (hsz.symm ▸ hxn)]
  rw [mem_namedCellsOfList F hv hvn, mem_judgesOfList F hv hvn]
  simp only [List.mem_singleton, Opt, JRel, or_left_comm, or_assoc]

theorem markBatchOptJ_size (F : FrameFacts) :
    ∀ (vs : List Nat) (arr : Array Bool), (markBatchOptJ F (buildFrameIndex F) vs arr).size = arr.size
  | [], _ => rfl
  | v :: vs, arr => by
      simp only [markBatchOptJ]
      rw [markBatchOptJ_size F vs _, markRootOptJ_size]

theorem getD_markBatchOptJ (F : FrameFacts) (hv : F.Valid) :
    ∀ (vs : List Nat), (∀ v ∈ vs, v < F.n) → ∀ (arr : Array Bool), arr.size = F.n → ∀ x, x < F.n →
      ((markBatchOptJ F (buildFrameIndex F) vs arr).getD x false = true ↔
        (∃ v ∈ vs, Opt (JRel F) v x) ∨ arr.getD x false = true)
  | [], _, arr, _, x, _ => by simp [markBatchOptJ]
  | v :: vs, hvs, arr, hsz, x, hxn => by
      simp only [markBatchOptJ]
      have hv0 : v < F.n := hvs v List.mem_cons_self
      have hsz1 : (markRootOptJ F (buildFrameIndex F) v arr).size = F.n :=
        (markRootOptJ_size F v arr).trans hsz
      rw [getD_markBatchOptJ F hv vs (fun u hu => hvs u (List.mem_cons_of_mem v hu)) _ hsz1 x hxn]
      rw [getD_markRootOptJ F hv hv0 hxn arr hsz]
      constructor
      · rintro (⟨u, hu, ho⟩ | (ho0 | ha))
        · exact Or.inl ⟨u, List.mem_cons_of_mem v hu, ho⟩
        · exact Or.inl ⟨v, List.mem_cons_self, ho0⟩
        · exact Or.inr ha
      · rintro (⟨u, hu, ho⟩ | ha)
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inr (Or.inl ho)
          · exact Or.inl ⟨u, hu', ho⟩
        · exact Or.inr (Or.inr ha)

theorem clos_relRev_iff (F : FrameFacts) (hv : F.Valid) (init : Array Bool) (hsz : init.size = F.n)
    {y : Nat} (hy : y < F.n) :
    (clos F.n (buildFrameIndex F).relRev init).getD y false = true ↔
      ∃ x, x < F.n ∧ init.getD x false = true ∧ RTC (RelRel F) x y := by
  have hr : ∀ x y, y < F.n → x ∈ (buildFrameIndex F).relRev.getD y [] → x < F.n := by
    intro x y hy' hx
    exact ((mem_relRev F hv hy').mp hx).1
  rw [clos_iff_rtc F.n _ init hsz hr y hy]
  constructor <;> rintro ⟨x, hxlt, hxi, hrtc⟩ <;> refine ⟨x, hxlt, hxi, ?_⟩
  · exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_relRev F hv hb).mp hm
      · intro hrel; exact ⟨hrel.1, hrel.2.1, (mem_relRev F hv hrel.2.1).mpr hrel⟩)).mp hrtc
  · exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_relRev F hv hb).mp hm
      · intro hrel; exact ⟨hrel.1, hrel.2.1, (mem_relRev F hv hrel.2.1).mpr hrel⟩)).mpr hrtc

theorem clos_bRev_iff (F : FrameFacts) (hv : F.Valid) (init : Array Bool) (hsz : init.size = F.n)
    {y : Nat} (hy : y < F.n) :
    (clos F.n (buildFrameIndex F).bRev init).getD y false = true ↔
      ∃ x, x < F.n ∧ init.getD x false = true ∧ RTC (BRel F) x y := by
  have hr : ∀ x y, y < F.n → x ∈ (buildFrameIndex F).bRev.getD y [] → x < F.n := by
    intro x y hy' hx
    exact ((mem_bRev F hv hy').mp hx).1
  rw [clos_iff_rtc F.n _ init hsz hr y hy]
  constructor <;> rintro ⟨x, hxlt, hxi, hrtc⟩ <;> refine ⟨x, hxlt, hxi, ?_⟩
  · exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_bRev F hv hb).mp hm
      · intro hrel; exact ⟨hrel.1, hrel.2.1, (mem_bRev F hv hrel.2.1).mpr hrel⟩)).mp hrtc
  · exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_bRev F hv hb).mp hm
      · intro hrel; exact ⟨hrel.1, hrel.2.1, (mem_bRev F hv hrel.2.1).mpr hrel⟩)).mpr hrtc

theorem clos_bFwd_iff (F : FrameFacts) (hv : F.Valid) (init : Array Bool) (hsz : init.size = F.n)
    {r : Nat} (hrn : r < F.n) :
    (clos F.n (buildFrameIndex F).bFwd init).getD r false = true ↔
      ∃ x, x < F.n ∧ init.getD x false = true ∧ RTC (BRel F) r x := by
  have hr : ∀ a b, b < F.n → a ∈ (buildFrameIndex F).bFwd.getD b [] → a < F.n := by
    intro a b hb ha
    exact ((mem_bFwd F hv hb).mp ha).2.1
  rw [clos_iff_rtc F.n _ init hsz hr r hrn]
  constructor
  · rintro ⟨x, hxlt, hxi, hrtc⟩
    refine ⟨x, hxlt, hxi, rtc_flip.mp ?_⟩
    exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_bFwd F hv hb).mp hm
      · intro hrel; exact ⟨hrel.2.1, hrel.1, (mem_bFwd F hv hrel.1).mpr hrel⟩)).mp hrtc
  · rintro ⟨x, hxlt, hxi, hrtc⟩
    refine ⟨x, hxlt, hxi, ?_⟩
    have hinv := rtc_flip.mpr hrtc
    exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_bFwd F hv hb).mp hm
      · intro hrel; exact ⟨hrel.2.1, hrel.1, (mem_bFwd F hv hrel.1).mpr hrel⟩)).mpr hinv

theorem clos_relFwd_iff (F : FrameFacts) (hv : F.Valid) (init : Array Bool) (hsz : init.size = F.n)
    {y : Nat} (hyn : y < F.n) :
    (clos F.n (buildFrameIndex F).relFwd init).getD y false = true ↔
      ∃ r, r < F.n ∧ init.getD r false = true ∧ RTC (RelRel F) y r := by
  have hr : ∀ a b, b < F.n → a ∈ (buildFrameIndex F).relFwd.getD b [] → a < F.n := by
    intro a b hb ha
    exact ((mem_relFwd F hv hb).mp ha).2.1
  rw [clos_iff_rtc F.n _ init hsz hr y hyn]
  constructor
  · rintro ⟨r, hrlt, hri, hrtc⟩
    refine ⟨r, hrlt, hri, rtc_flip.mp ?_⟩
    exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_relFwd F hv hb).mp hm
      · intro hrel; exact ⟨hrel.2.1, hrel.1, (mem_relFwd F hv hrel.1).mpr hrel⟩)).mp hrtc
  · rintro ⟨r, hrlt, hri, hrtc⟩
    refine ⟨r, hrlt, hri, ?_⟩
    have hinv := rtc_flip.mpr hrtc
    exact (rtc_congr (fun a b => by
      constructor
      · rintro ⟨_, hb, hm⟩; exact (mem_relFwd F hv hb).mp hm
      · intro hrel; exact ⟨hrel.2.1, hrel.1, (mem_relFwd F hv hrel.1).mpr hrel⟩)).mpr hinv

theorem opt_jrel_lt (F : FrameFacts) (_ : F.Valid) {v x : Nat} (hvn : v < F.n) (ho : Opt (JRel F) v x) :
    x < F.n := by
  rcases ho with rfl | (hj | hn)
  · exact hvn
  · exact hj.1
  · exact hn.1

theorem rtc_relrel_lt (F : FrameFacts) {a r : Nat} (ha : a < F.n) (hrtc : RTC (RelRel F) a r) :
    r < F.n := by
  cases hrtc with
  | refl => exact ha
  | tail _ step => exact step.2.1

theorem rtc_raweval_lt (F : FrameFacts) {d v : Nat} (hd : d < F.n) (hrtc : RTC (RawEvalRel F) d v) :
    v < F.n := by
  cases hrtc with
  | refl => exact hd
  | tail _ step => exact step.2.1

theorem rtc_eval_iff_raw (F : FrameFacts) {d : Nat} (heval : (F.cell d).isEval = true) (v : Nat) :
    RTC (EvalRel F) d v ↔ RTC (RawEvalRel F) d v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih ⟨step.1, step.2.1, step.2.2.2.1, step.2.2.2.2⟩
  · intro h
    have hsub : ∀ x, RTC (RawEvalRel F) d x → (x = d ∨ (F.cell x).isEval = true) ∧ RTC (EvalRel F) d x := by
      intro x hx
      induction hx with
      | refl => exact ⟨Or.inl rfl, .refl _⟩
      | @tail u w _ step ih =>
          rcases ih with ⟨hud, hrtc⟩
          have hue : (F.cell u).isEval = true := hud.elim (· ▸ heval) id
          exact ⟨Or.inr step.2.2.1, .tail hrtc ⟨step.1, step.2.1, hue, step.2.2.1, step.2.2.2⟩⟩
    exact (hsub v h).2

theorem eval_of_frame_prop (F : FrameFacts) {d v : Nat} (heval : (F.cell d).isEval = true) (g : Bool)
    (hp : if g then RTC (RawEvalRel F) d v else v = d) : (F.cell v).isEval = true := by
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp; subst hp; exact heval
  · simp only [↓reduceIte] at hp
    cases hp with
    | refl => exact heval
    | tail _ step => exact step.2.2.1

/-- Loop invariant for `execFrameGo`. -/
def FrameLoopInv (F : FrameFacts) (d : Nat) (curEv curRead : Array Bool) : Prop :=
  curEv.size = F.n ∧ curRead.size = F.n ∧
  curEv.getD d false = true ∧
  (∀ v, v < F.n → curEv.getD v false = true → RTC (RawEvalRel F) d v) ∧
  (∀ y, y < F.n →
    (curRead.getD y false = true ↔
      ∃ v, v < F.n ∧ curEv.getD v false = true ∧ ∃ a, Opt (JRel F) v a ∧ RTC (RelRel F) a y))

theorem execFrame_go_sound_and_complete (F : FrameFacts) (hv : F.Valid) {d : Nat} (hd : d < F.n) :
    ∀ k (curEv curRead : Array Bool),
      FrameLoopInv F d curEv curRead →
      F.n ≤ countTrue F.n curEv + k →
      let res := execFrameGo F (buildFrameIndex F) k curEv curRead
      res.1.size = F.n ∧ res.2.size = F.n ∧
      (∀ v, v < F.n → (res.1.getD v false = true ↔ RTC (RawEvalRel F) d v)) ∧
      (∀ y, y < F.n →
        (res.2.getD y false = true ↔
          ∃ v, v < F.n ∧ RTC (RawEvalRel F) d v ∧ ∃ a, Opt (JRel F) v a ∧ RTC (RelRel F) a y))
  | 0, curEv, curRead, ⟨hszE, hszR, hdE, hsubE, hRd⟩, hcnt => by
      simp only [execFrameGo]
      have hall : ∀ v, v < F.n → curEv.getD v false = true := by
        intro v hvlt
        by_cases hcv : curEv.getD v false = true
        · exact hcv
        · have hcvf : curEv.getD v false = false := Bool.eq_false_iff.mpr hcv
          have hlt := filter_length_lt_of_imp (fun i => curEv.getD i false) (fun _ => true) (List.range F.n)
            (fun _ _ _ => rfl) v (List.mem_range.mpr hvlt) rfl hcvf
          have hlen : ((List.range F.n).filter fun _ => true).length = F.n := by
            rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_range]
          unfold countTrue at hcnt
          omega
      refine ⟨hszE, hszR, fun v hvlt => ⟨hsubE v hvlt, fun _ => hall v hvlt⟩, fun y hy => ?_⟩
      rw [hRd y hy]
      constructor
      · rintro ⟨v, hvlt, hve, a, ha, hr⟩; exact ⟨v, hvlt, hsubE v hvlt hve, a, ha, hr⟩
      · rintro ⟨v, hvlt, _, a, ha, hr⟩; exact ⟨v, hvlt, hall v hvlt, a, ha, hr⟩
  | k + 1, curEv, curRead, ⟨hszE, hszR, hdE, hsubE, hRd⟩, hcnt => by
      let ix := buildFrameIndex F
      let nxtEv : Array Bool := Array.ofFn (n := F.n) fun x =>
        curEv.getD x.val false || (curRead.getD x.val false && (F.cell x.val).isEval)
      let added : List Nat := (List.range F.n).filter fun v => nxtEv.getD v false && !curEv.getD v false
      rw [show execFrameGo F (buildFrameIndex F) (k + 1) curEv curRead =
          if added.isEmpty = true then (curEv, curRead)
          else execFrameGo F ix k nxtEv (clos F.n ix.relRev (markBatchOptJ F ix added curRead))
        by simp [execFrameGo, ix, nxtEv, added]]
      have hnxs : nxtEv.size = F.n := by simp [nxtEv]
      have hnxt_get : ∀ x, x < F.n →
          (nxtEv.getD x false = true ↔
            curEv.getD x false = true ∨ (curRead.getD x false = true ∧ (F.cell x).isEval = true)) := by
        intro x hx
        simp only [nxtEv, getD_ofFn_lt _ false hx, Bool.or_eq_true, Bool.and_eq_true]
      by_cases hemp : added.isEmpty = true
      · rw [if_pos hemp]
        have hno_add : ∀ v, v < F.n → curRead.getD v false = true → (F.cell v).isEval = true →
            curEv.getD v false = true := by
          intro v hvlt hvrd hvev
          by_cases hcv : curEv.getD v false = true
          · exact hcv
          · exfalso
            have hncf : curEv.getD v false = false := Bool.eq_false_iff.mpr hcv
            have hvmem : v ∈ added := by
              simp only [added, List.mem_filter, List.mem_range]
              refine ⟨hvlt, ?_⟩
              have hnx : nxtEv.getD v false = true := (hnxt_get v hvlt).mpr (Or.inr ⟨hvrd, hvev⟩)
              simp [hnx, hncf]
            have heq : added = [] := by cases hadd : added <;> simp_all
            rw [heq] at hvmem
            simp at hvmem
        have hcomp : ∀ v, RTC (RawEvalRel F) d v → curEv.getD v false = true := by
          intro v hrtc
          induction hrtc with
          | refl => exact hdE
          | @tail u w _ step ih =>
              have hul : u < F.n := step.1
              have hwl : w < F.n := step.2.1
              have hwe : (F.cell w).isEval = true := step.2.2.1
              rcases step.2.2.2 with ⟨a, ha, hrel⟩
              have hwrd : curRead.getD w false = true := (hRd w hwl).mpr ⟨u, hul, ih, a, ha, hrel⟩
              exact hno_add w hwl hwrd hwe
        refine ⟨hszE, hszR, fun v hvlt => ⟨hsubE v hvlt, fun hr => hcomp v hr⟩, fun y hy => ?_⟩
        rw [hRd y hy]
        constructor
        · rintro ⟨v, hvlt, hve, a, ha, hr⟩; exact ⟨v, hvlt, hsubE v hvlt hve, a, ha, hr⟩
        · rintro ⟨v, hvlt, hr_v, a, ha, hr⟩; exact ⟨v, hvlt, hcomp v hr_v, a, ha, hr⟩
      · have hempf : added.isEmpty = false := Bool.eq_false_iff.mpr hemp
        rw [if_neg hemp]
        have hadd_lt : ∀ v ∈ added, v < F.n := by
          intro v hvmem
          simp only [added, List.mem_filter, List.mem_range] at hvmem
          exact hvmem.1
        have hadd_spec : ∀ v, v ∈ added ↔
            v < F.n ∧ curEv.getD v false = false ∧ curRead.getD v false = true ∧ (F.cell v).isEval = true := by
          intro v
          simp only [added, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨hvlt, hnx, hcf⟩
            rcases (hnxt_get v hvlt).mp hnx with hc | ⟨hrd, hev⟩
            · rw [hc] at hcf; contradiction
            · exact ⟨hvlt, hcf, hrd, hev⟩
          · rintro ⟨hvlt, hcf, hrd, hev⟩
            exact ⟨hvlt, (hnxt_get v hvlt).mpr (Or.inr ⟨hrd, hev⟩), hcf⟩
        have hlt_ev : countTrue F.n curEv < countTrue F.n nxtEv := by
          have hmem : ∃ v, v ∈ added := by
            cases hadd : added with
            | nil => rw [hadd] at hempf; simp at hempf
            | cons v _ => exact ⟨v, List.mem_cons_self⟩
          rcases hmem with ⟨v, hvmem⟩
          rcases (hadd_spec v).mp hvmem with ⟨hvlt, hcf, hrd, hev⟩
          have hnx : nxtEv.getD v false = true := (hnxt_get v hvlt).mpr (Or.inr ⟨hrd, hev⟩)
          unfold countTrue
          exact filter_length_lt_of_imp (fun i => curEv.getD i false) (fun i => nxtEv.getD i false)
            (List.range F.n)
            (fun x hx hcx => (hnxt_get x (List.mem_range.mp hx)).mpr (Or.inl hcx))
            v (List.mem_range.mpr hvlt) hnx hcf
        let newSeed := markBatchOptJ F ix added curRead
        let newRead := clos F.n ix.relRev newSeed
        have hseedSz : newSeed.size = F.n := (markBatchOptJ_size F added curRead).trans hszR
        have hnewReadSz : newRead.size = F.n := clos_size F.n _ newSeed hseedSz
        have hnx_sub : ∀ v, v < F.n → nxtEv.getD v false = true → RTC (RawEvalRel F) d v := by
          intro v hvlt hnx
          rcases (hnxt_get v hvlt).mp hnx with hc | ⟨hrd, hev⟩
          · exact hsubE v hvlt hc
          · rcases (hRd v hvlt).mp hrd with ⟨u, hult, huc, a, ha, hrel⟩
            exact .tail (hsubE u hult huc) ⟨hult, hvlt, hev, a, ha, hrel⟩
        have hnx_d : nxtEv.getD d false = true := (hnxt_get d hd).mpr (Or.inl hdE)
        have hnewRd_iff : ∀ y, y < F.n →
            (newRead.getD y false = true ↔
              ∃ v, v < F.n ∧ nxtEv.getD v false = true ∧ ∃ a, Opt (JRel F) v a ∧ RTC (RelRel F) a y) := by
          intro y hy
          rw [clos_relRev_iff F hv newSeed hseedSz hy]
          constructor
          · rintro ⟨x, hxlt, hxs, hxy⟩
            rw [getD_markBatchOptJ F hv added hadd_lt curRead hszR x hxlt] at hxs
            rcases hxs with ⟨v, hvadd, hva⟩ | hcrd
            · rcases (hadd_spec v).mp hvadd with ⟨hvlt, _, hrd, hev⟩
              exact ⟨v, hvlt, (hnxt_get v hvlt).mpr (Or.inr ⟨hrd, hev⟩), x, hva, hxy⟩
            · rcases (hRd x hxlt).mp hcrd with ⟨v, hvlt, hvc, a, hva, hax⟩
              exact ⟨v, hvlt, (hnxt_get v hvlt).mpr (Or.inl hvc), a, hva, rtc_trans hax hxy⟩
          · rintro ⟨v, hvlt, hvnx, a, hva, hay⟩
            have halt : a < F.n := opt_jrel_lt F hv hvlt hva
            refine ⟨a, halt, ?_, hay⟩
            rw [getD_markBatchOptJ F hv added hadd_lt curRead hszR a halt]
            rcases (hnxt_get v hvlt).mp hvnx with hvc | ⟨hrd, hev⟩
            · right; exact (hRd a halt).mpr ⟨v, hvlt, hvc, a, hva, .refl a⟩
            · by_cases hcv : curEv.getD v false = true
              · right; exact (hRd a halt).mpr ⟨v, hvlt, hcv, a, hva, .refl a⟩
              · left
                refine ⟨v, (hadd_spec v).mpr ⟨hvlt, Bool.eq_false_iff.mpr hcv, hrd, hev⟩, hva⟩
        exact execFrame_go_sound_and_complete F hv hd k nxtEv newRead
          ⟨hnxs, hnewReadSz, hnx_d, hnx_sub, hnewRd_iff⟩ (by omega)

theorem execFrameEvRead_iff (F : FrameFacts) (hv : F.Valid) {d : Nat} (hd : d < F.n) (g : Bool) :
    let p := execFrameEvRead F (buildFrameIndex F) d g
    p.1.size = F.n ∧ p.2.size = F.n ∧
    (∀ v, v < F.n → (p.1.getD v false = true ↔ (if g then RTC (RawEvalRel F) d v else v = d))) ∧
    (∀ y, y < F.n → (p.2.getD y false = true ↔
      ∃ v, v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d) ∧
        ∃ a, Opt (JRel F) v a ∧ RTC (RelRel F) a y)) := by
  have hev0_sz : (markArr F.n (if d < F.n then [d] else [])).size = F.n := markArr_size F.n _
  have hseed0_sz : (markBatchOptJ F (buildFrameIndex F) (if d < F.n then [d] else []) (Array.replicate F.n false)).size = F.n := by
    rw [markBatchOptJ_size]; simp
  have hrd0_sz : (clos F.n (buildFrameIndex F).relRev
      (markBatchOptJ F (buildFrameIndex F) (if d < F.n then [d] else []) (Array.replicate F.n false))).size = F.n :=
    clos_size F.n _ _ hseed0_sz
  have hinv0 : FrameLoopInv F d
      (markArr F.n (if d < F.n then [d] else []))
      (clos F.n (buildFrameIndex F).relRev
        (markBatchOptJ F (buildFrameIndex F) (if d < F.n then [d] else []) (Array.replicate F.n false))) := by
    refine ⟨hev0_sz, hrd0_sz, ?_, ?_, ?_⟩
    · rw [getD_markArr _ hd, if_pos hd, List.mem_singleton]
    · intro x hx hmx
      rw [getD_markArr _ hx, if_pos hd, List.mem_singleton] at hmx
      subst hmx; exact .refl _
    · intro y hy
      rw [clos_relRev_iff F hv _ hseed0_sz hy]
      constructor
      · rintro ⟨a, halt, hseed, hrtc⟩
        rw [getD_markBatchOptJ F hv _ (by intro u hu; simp [hd] at hu; omega) _ (by simp) a halt] at hseed
        rcases hseed with ⟨v', hv', ho⟩ | hrep
        · simp only [hd, ↓reduceIte, List.mem_singleton] at hv'; subst v'
          refine ⟨d, hd, ?_, a, ho, hrtc⟩
          rw [getD_markArr _ hd, if_pos hd, List.mem_singleton]
        · rw [getD_replicate_lt false false halt] at hrep; contradiction
      · rintro ⟨v', hv', hv'm, a, ho, hrtc⟩
        rw [getD_markArr _ hv', if_pos hd, List.mem_singleton] at hv'm
        subst hv'm
        have halt := opt_jrel_lt F hv hd ho
        refine ⟨a, halt, ?_, hrtc⟩
        rw [getD_markBatchOptJ F hv _ (by intro u hu; simp [hd] at hu; omega) _ (by simp) a halt]
        exact Or.inl ⟨v', by simp [hd], ho⟩
  simp only [execFrameEvRead]
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hev0_sz, hrd0_sz, ?_, ?_⟩
    · intro v hvn; rw [getD_markArr _ hvn, if_pos hd, List.mem_singleton]
    · intro y hy
      rw [hinv0.2.2.2.2 y hy]
      constructor
      · rintro ⟨v, hvlt, hvm, a, ha, hr⟩
        rw [getD_markArr _ hvlt, if_pos hd, List.mem_singleton] at hvm
        exact ⟨v, hvlt, hvm, a, ha, hr⟩
      · rintro ⟨v, hvlt, hvm, a, ha, hr⟩
        refine ⟨v, hvlt, ?_, a, ha, hr⟩
        rw [getD_markArr _ hvlt, if_pos hd, List.mem_singleton]
        exact hvm
  · simp only [↓reduceIte]
    exact execFrame_go_sound_and_complete F hv hd F.n _ _ hinv0 (by omega)

theorem execFrame_ev_iff (F : FrameFacts) (hv : F.Valid) {d : Nat} (hd : d < F.n) (g : Bool)
    {v : Nat} (hvn : v < F.n) :
    (execFrame F d g).evaluated.getD v false = true ↔
      if g then RTC (RawEvalRel F) d v else v = d :=
  (execFrameEvRead_iff F hv hd g).2.2.1 v hvn

theorem execFrame_fields_iff (F : FrameFacts) (hv : F.Valid) {d : Nat} (hd : d < F.n) (g : Bool) :
    let fr := execFrame F d g
    let P := fun v => v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d)
    (fr.read.size = F.n ∧ fr.guard.size = F.n ∧ fr.judges.size = F.n ∧
     fr.named.size = F.n ∧ fr.sources.size = F.n ∧ fr.evaluated.size = F.n ∧
     fr.watch.size = F.n ∧ fr.fallback.size = F.n) ∧
    (∀ y, y < F.n → (fr.read.getD y false = true ↔ ∃ v, P v ∧ ∃ a, Opt (JRel F) v a ∧ RTC (RelRel F) a y)) ∧
    (∀ y, y < F.n → (fr.guard.getD y false = true ↔ ∃ v, P v ∧ ∃ a r, Opt (JRel F) v a ∧ RTC (RelRel F) a r ∧ RTC (BRel F) r y)) ∧
    (∀ j, j < F.n → (fr.judges.getD j false = true ↔ ∃ v, P v ∧ JudgeRel F v j)) ∧
    (∀ m, m < F.n → (fr.named.getD m false = true ↔ ∃ v, P v ∧ NamedCellRel F v m)) ∧
    (∀ w, w < F.n → (fr.sources.getD w false = true ↔ ∃ v, P v ∧ ∃ a r y, Opt (JRel F) v a ∧ RTC (RelRel F) a r ∧ RTC (BRel F) r y ∧ y ∈ (F.cell w).evict)) ∧
    (∀ x, x < F.n → (fr.watch.getD x false = true ↔
      fr.judges.getD x false = true ∨ fr.sources.getD x false = true ∨ (fr.guard.getD x false = true ∧ (F.cell x).isLatching = true))) ∧
    (∀ v, v < F.n → (fr.fallback.getD v false = true ↔ P v ∧ (F.cell v).hasOwnPol = false)) ∧
    (fr.covered = true ↔ ∀ y, y < F.n → fr.guard.getD y false = true → (F.cell y).isLocal = true) := by
  have hev_read := execFrameEvRead_iff F hv hd g
  rcases hev_read with ⟨hev_sz, hrd_sz, hev_iff, hrd_iff⟩
  let ix := buildFrameIndex F
  let p := execFrameEvRead F ix d g
  dsimp only [execFrame, execFrameWith]
  have hgrd_sz : (clos F.n ix.bRev p.2).size = F.n := clos_size F.n _ p.2 hrd_sz
  have hjdg_sz : ((boolArrToList p.1).foldl (fun acc v => markListGo (judgesOfList F ix v) acc)
      (Array.replicate F.n false)).size = F.n := by
    rw [foldl_markListGo_size]; simp
  have hnmd_sz : ((boolArrToList p.1).foldl (fun acc v => markListGo (namedCellsOfList F ix v) acc)
      (Array.replicate F.n false)).size = F.n := by
    rw [foldl_markListGo_size]; simp
  have hsrc_sz : (mkBoolArr F.n fun w => ((F.cell w).evict).any fun x => (clos F.n ix.bRev p.2).getD x false).size = F.n := by
    simp [mkBoolArr]
  have hwtc_sz : (execFrame F d g).watch.size = F.n := by
    simp only [execFrame, execFrameWith, Array.size_ofFn]
  have hfbk_sz : (Array.ofFn (n := F.n) fun v => p.1.getD v.val false && !(F.cell v.val).hasOwnPol).size = F.n := by
    simp
  have hgrd_iff : ∀ y, y < F.n →
      ((clos F.n ix.bRev p.2).getD y false = true ↔
        ∃ v, (v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d)) ∧
          ∃ a r, Opt (JRel F) v a ∧ RTC (RelRel F) a r ∧ RTC (BRel F) r y) := by
    intro y hy
    rw [clos_bRev_iff F hv p.2 hrd_sz hy]
    constructor
    · rintro ⟨r, hrlt, hprd, hry⟩
      rcases (hrd_iff r hrlt).mp hprd with ⟨v, hvlt, hvg, a, hva, har⟩
      exact ⟨v, ⟨hvlt, hvg⟩, a, r, hva, har, hry⟩
    · rintro ⟨v, ⟨hvlt, hvg⟩, a, r, hva, har, hry⟩
      have hrlt := rtc_relrel_lt F (opt_jrel_lt F hv hvlt hva) har
      exact ⟨r, hrlt, (hrd_iff r hrlt).mpr ⟨v, hvlt, hvg, a, hva, har⟩, hry⟩
  have hjdg_iff : ∀ j, j < F.n →
      (((boolArrToList p.1).foldl (fun acc v => markListGo (judgesOfList F ix v) acc)
        (Array.replicate F.n false)).getD j false = true ↔
        ∃ v, (v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d)) ∧ JudgeRel F v j) := by
    intro j hj
    have hj' : j < (Array.replicate F.n false).size := by simpa using hj
    have hev_sz' : p.1.size = F.n := hev_sz
    rw [getD_foldl_markListGo _ (boolArrToList p.1) (Array.replicate F.n false) j hj']
    rw [getD_replicate_lt false false hj]
    simp only [Bool.false_eq_true, or_false, mem_boolArrToList, hev_sz']
    constructor
    · rintro ⟨v, ⟨hvlt, hvp⟩, hjm⟩
      exact ⟨v, ⟨hvlt, (hev_iff v hvlt).mp hvp⟩, (mem_judgesOfList F hv hvlt).mp hjm⟩
    · rintro ⟨v, ⟨hvlt, hvp⟩, hjrel⟩
      exact ⟨v, ⟨hvlt, (hev_iff v hvlt).mpr hvp⟩, (mem_judgesOfList F hv hvlt).mpr hjrel⟩
  have hnmd_iff : ∀ m, m < F.n →
      (((boolArrToList p.1).foldl (fun acc v => markListGo (namedCellsOfList F ix v) acc)
        (Array.replicate F.n false)).getD m false = true ↔
        ∃ v, (v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d)) ∧ NamedCellRel F v m) := by
    intro m hm
    have hm' : m < (Array.replicate F.n false).size := by simpa using hm
    have hev_sz' : p.1.size = F.n := hev_sz
    rw [getD_foldl_markListGo _ (boolArrToList p.1) (Array.replicate F.n false) m hm']
    rw [getD_replicate_lt false false hm]
    simp only [Bool.false_eq_true, or_false, mem_boolArrToList, hev_sz']
    constructor
    · rintro ⟨v, ⟨hvlt, hvp⟩, hmm⟩
      exact ⟨v, ⟨hvlt, (hev_iff v hvlt).mp hvp⟩, (mem_namedCellsOfList F hv hvlt).mp hmm⟩
    · rintro ⟨v, ⟨hvlt, hvp⟩, hmrel⟩
      exact ⟨v, ⟨hvlt, (hev_iff v hvlt).mpr hvp⟩, (mem_namedCellsOfList F hv hvlt).mpr hmrel⟩
  have hsrc_iff : ∀ w, w < F.n →
      ((mkBoolArr F.n fun w => ((F.cell w).evict).any fun x => (clos F.n ix.bRev p.2).getD x false).getD w false = true ↔
        ∃ v, (v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d)) ∧
          ∃ a r y, Opt (JRel F) v a ∧ RTC (RelRel F) a r ∧ RTC (BRel F) r y ∧ y ∈ (F.cell w).evict) := by
    intro w hw
    rw [mkBoolArr, getD_ofFn_lt _ false hw, List.any_eq_true]
    constructor
    · rintro ⟨y, hyev, hygr⟩
      have hylt := hv.evict w y hw hyev
      rcases (hgrd_iff y hylt).mp hygr with ⟨v, hvp, a, r, hva, har, hry⟩
      exact ⟨v, hvp, a, r, y, hva, har, hry, hyev⟩
    · rintro ⟨v, hvp, a, r, y, hva, har, hry, hyev⟩
      have hylt := hv.evict w y hw hyev
      exact ⟨y, hyev, (hgrd_iff y hylt).mpr ⟨v, hvp, a, r, hva, har, hry⟩⟩
  refine ⟨⟨hrd_sz, hgrd_sz, hjdg_sz, hnmd_sz, hsrc_sz, hev_sz, hwtc_sz, hfbk_sz⟩,
          fun y hy => ?_, hgrd_iff, hjdg_iff, hnmd_iff, hsrc_iff, ?_, ?_, ?_⟩
  · rw [hrd_iff y hy]
    constructor
    · rintro ⟨v, hvlt, hvg, hrest⟩; exact ⟨v, ⟨hvlt, hvg⟩, hrest⟩
    · rintro ⟨v, ⟨hvlt, hvg⟩, hrest⟩; exact ⟨v, hvlt, hvg, hrest⟩
  · intro x hx
    rw [getD_ofFn_lt _ false hx]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    exact or_assoc
  · intro v hvlt
    rw [getD_ofFn_lt _ false hvlt, Bool.and_eq_true, Bool.not_eq_true']
    rw [hev_iff v hvlt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hvlt, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
  · rw [List.all_eq_true]
    constructor
    · intro hcov y hy hgy
      exact hcov y ((mem_boolArrToList _ _).mpr ⟨hgrd_sz.symm ▸ hy, hgy⟩)
    · intro hcov y hy_mem
      rcases (mem_boolArrToList _ _).mp hy_mem with ⟨hy, hgy⟩
      exact hcov y (hgrd_sz ▸ hy) hgy

/-- **Settled guard = `Vars1.InSettled`** (`Vars1/Delta.lean`). -/
theorem execFrame_guard_settled_iff (F : FrameFacts) (hv : F.Valid) {d y : Nat}
    (hd : d < F.n) (hy : y < F.n) :
    (execFrame F d false).guard.getD y false = true ↔
      Vars1.InSettled (JRel F) (RelRel F) (BRel F) d y := by
  have h := (execFrame_fields_iff F hv hd false).2.2.1 y hy
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte, InSettled]
  constructor
  · rintro ⟨v, ⟨_, rfl⟩, a, r, hva, har, hry⟩
    exact ⟨a, r, hva, har, hry⟩
  · rintro ⟨a, r, hva, har, hry⟩
    exact ⟨d, ⟨hd, rfl⟩, a, r, hva, har, hry⟩

/-- **Grounded guard = `Vars1.InGrounded`** (`Vars1/Delta.lean`). -/
theorem execFrame_guard_grounded_iff (F : FrameFacts) (hv : F.Valid) {d y : Nat}
    (hd : d < F.n) (heval : (F.cell d).isEval = true) (hy : y < F.n) :
    (execFrame F d true).guard.getD y false = true ↔
      Vars1.InGrounded (EvalRel F) (JRel F) (RelRel F) (BRel F) d y := by
  have h := (execFrame_fields_iff F hv hd true).2.2.1 y hy
  rw [h]
  simp only [↓reduceIte, InGrounded, InSettled, rtc_eval_iff_raw F heval]
  constructor
  · rintro ⟨v, ⟨_, hdv⟩, a, r, hva, har, hry⟩
    exact ⟨v, hdv, a, r, hva, har, hry⟩
  · rintro ⟨v, hdv, a, r, hva, har, hry⟩
    exact ⟨v, ⟨rtc_raweval_lt F hd hdv, hdv⟩, a, r, hva, har, hry⟩

/-- Every cell in the Settled guard also lies in the Grounded guard. -/
theorem execFrame_settled_sub_grounded (F : FrameFacts) (hv : F.Valid) {d y : Nat}
    (hd : d < F.n) (hy : y < F.n) :
    (execFrame F d false).guard.getD y false = true →
    (execFrame F d true).guard.getD y false = true := by
  have hs := (execFrame_fields_iff F hv hd false).2.2.1 y hy
  have hg := (execFrame_fields_iff F hv hd true).2.2.1 y hy
  rw [hs, hg]
  rintro ⟨v, ⟨hvlt, rfl⟩, a, r, hva, har, hry⟩
  exact ⟨v, ⟨hvlt, .refl v⟩, a, r, hva, har, hry⟩

/-! ## Reverse `execDirty` characterization and `execDirty_iff_execTouches` duality -/

theorem markEvalOptJOne_size (F : FrameFacts) (a : Array Bool) (y : Nat) :
    (markEvalOptJOne F (buildFrameIndex F) a y).size = a.size := by
  simp only [markEvalOptJOne]
  rw [markListGo_size, markListGo_size]
  split <;> simp [markListGo_size]

theorem getD_markEvalOptJOne (F : FrameFacts) (hv : F.Valid) (a : Array Bool) (hsz : a.size = F.n)
    {y u : Nat} (hy : y < F.n) (hu : u < F.n) :
    (markEvalOptJOne F (buildFrameIndex F) a y).getD u false = true ↔
      ((F.cell u).isEval = true ∧ Opt (JRel F) u y) ∨ a.getD u false = true := by
  let ix := buildFrameIndex F
  have h1 : (if (F.cell y).isEval = true then markListGo [y] a else a).size = F.n := by
    split <;> simp [markListGo_size, hsz]
  have h2 : (markListGo ((judgedBy F ix y).filter fun v => (F.cell v).isEval)
      (if (F.cell y).isEval = true then markListGo [y] a else a)).size = F.n :=
    (markListGo_size _ _).trans h1
  simp only [markEvalOptJOne]
  rw [getD_markListGo _ _ u (h2.symm ▸ hu)]
  rw [getD_markListGo _ _ u (h1.symm ▸ hu)]
  simp only [List.mem_filter, mem_namedFor F hv hy hu, mem_judgedBy F hv hy hu]
  by_cases hye : (F.cell y).isEval = true
  · simp only [hye, ↓reduceIte, getD_markListGo [y] a u (hsz.symm ▸ hu), List.mem_singleton]
    simp only [Opt, JRel]
    constructor
    · rintro (⟨hnm, hue⟩ | ⟨hjd, hue⟩ | rfl | ha)
      · exact Or.inl ⟨hue, Or.inr (Or.inr hnm)⟩
      · exact Or.inl ⟨hue, Or.inr (Or.inl hjd)⟩
      · exact Or.inl ⟨hye, Or.inl rfl⟩
      · exact Or.inr ha
    · rintro (⟨hue, rfl | (hjd | hnm)⟩ | ha)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl ⟨hjd, hue⟩)
      · exact Or.inl ⟨hnm, hue⟩
      · exact Or.inr (Or.inr (Or.inr ha))
  · have hyf : (F.cell y).isEval = false := Bool.eq_false_iff.mpr hye
    simp only [hyf, Bool.false_eq_true, ↓reduceIte, Opt, JRel]
    constructor
    · rintro (⟨hnm, hue⟩ | ⟨hjd, hue⟩ | ha)
      · exact Or.inl ⟨hue, Or.inr (Or.inr hnm)⟩
      · exact Or.inl ⟨hue, Or.inr (Or.inl hjd)⟩
      · exact Or.inr ha
    · rintro (⟨hue, hreq | (hjd | hnm)⟩ | ha)
      · subst hreq; rw [hue] at hyf; contradiction
      · exact Or.inr (Or.inl ⟨hjd, hue⟩)
      · exact Or.inl ⟨hnm, hue⟩
      · exact Or.inr (Or.inr ha)

theorem foldl_markEvalOptJOne_size (F : FrameFacts) :
    ∀ (ys : List Nat) (acc : Array Bool),
      (ys.foldl (markEvalOptJOne F (buildFrameIndex F)) acc).size = acc.size
  | [], _ => rfl
  | y :: ys, acc => by
      simp only [List.foldl_cons]
      rw [foldl_markEvalOptJOne_size F ys _, markEvalOptJOne_size]

theorem getD_foldl_markEvalOptJOne (F : FrameFacts) (hv : F.Valid) :
    ∀ (ys : List Nat), (∀ y ∈ ys, y < F.n) →
      ∀ (acc : Array Bool), acc.size = F.n → ∀ u, u < F.n →
        ((ys.foldl (markEvalOptJOne F (buildFrameIndex F)) acc).getD u false = true ↔
          ((F.cell u).isEval = true ∧ ∃ y ∈ ys, Opt (JRel F) u y) ∨ acc.getD u false = true)
  | [], _, acc, _, u, _ => by simp
  | y :: ys, hys, acc, hsz, u, hun => by
      simp only [List.foldl_cons]
      have hy0 := hys y List.mem_cons_self
      have h1 : (markEvalOptJOne F (buildFrameIndex F) acc y).size = F.n :=
        (markEvalOptJOne_size F acc y).trans hsz
      rw [getD_foldl_markEvalOptJOne F hv ys (fun z hz => hys z (List.mem_cons_of_mem y hz)) _ h1 u hun]
      rw [getD_markEvalOptJOne F hv acc hsz hy0 hun]
      constructor
      · rintro (⟨hue, z, hz, ho⟩ | ⟨hue, ho⟩ | ha)
        · exact Or.inl ⟨hue, z, List.mem_cons_of_mem y hz, ho⟩
        · exact Or.inl ⟨hue, y, List.mem_cons_self, ho⟩
        · exact Or.inr ha
      · rintro (⟨hue, z, hz, ho⟩ | ha)
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inr (Or.inl ⟨hue, ho⟩)
          · exact Or.inl ⟨hue, z, hz', ho⟩
        · exact Or.inr (Or.inr ha)

theorem markEvalOptJPre_size (F : FrameFacts) (anc acc : Array Bool) :
    (markEvalOptJPre F (buildFrameIndex F) anc acc).size = acc.size :=
  foldl_markEvalOptJOne_size F _ acc

theorem getD_markEvalOptJPre (F : FrameFacts) (hv : F.Valid) (anc acc : Array Bool)
    (hanc : anc.size = F.n) (hacc : acc.size = F.n) {u : Nat} (hun : u < F.n) :
    (markEvalOptJPre F (buildFrameIndex F) anc acc).getD u false = true ↔
      ((F.cell u).isEval = true ∧ ∃ y, y < F.n ∧ anc.getD y false = true ∧ Opt (JRel F) u y) ∨
        acc.getD u false = true := by
  have hlt : ∀ y ∈ boolArrToList anc, y < F.n := fun y hy => hanc ▸ ((mem_boolArrToList anc y).mp hy).1
  rw [markEvalOptJPre, getD_foldl_markEvalOptJOne F hv _ hlt acc hacc u hun]
  simp only [mem_boolArrToList, hanc, and_assoc]

theorem upEvalStep_size (F : FrameFacts) (cur : Array Bool) (hsz : cur.size = F.n) :
    (upEvalStep F (buildFrameIndex F) cur).size = F.n := by
  rw [upEvalStep, markEvalOptJPre_size, hsz]

theorem getD_upEvalStep (F : FrameFacts) (hv : F.Valid) (cur : Array Bool) (hsz : cur.size = F.n)
    {u : Nat} (hu : u < F.n) :
    (upEvalStep F (buildFrameIndex F) cur).getD u false = true ↔
      cur.getD u false = true ∨
      ((F.cell u).isEval = true ∧
        ∃ v, v < F.n ∧ cur.getD v false = true ∧ ∃ a, Opt (JRel F) u a ∧ RTC (RelRel F) a v) := by
  rw [upEvalStep, getD_markEvalOptJPre F hv _ cur (clos_size F.n _ cur hsz) hsz hu]
  rw [or_comm]
  constructor
  · rintro (hc | ⟨hue, a, halt, hanc, ho⟩)
    · exact Or.inl hc
    · rw [clos_relFwd_iff F hv cur hsz halt] at hanc
      rcases hanc with ⟨v, hvlt, hcv, hav⟩
      exact Or.inr ⟨hue, v, hvlt, hcv, a, ho, hav⟩
  · rintro (hc | ⟨hue, v, hvlt, hcv, a, ho, hav⟩)
    · exact Or.inl hc
    · have halt := opt_jrel_lt F hv hu ho
      right
      refine ⟨hue, a, halt, ?_, ho⟩
      rw [clos_relFwd_iff F hv cur hsz halt]
      exact ⟨v, hvlt, hcv, hav⟩

theorem upEvalStep_mono (F : FrameFacts) (hv : F.Valid) (cur : Array Bool) (hsz : cur.size = F.n)
    {u : Nat} (hu : u < F.n) (hc : cur.getD u false = true) :
    (upEvalStep F (buildFrameIndex F) cur).getD u false = true :=
  (getD_upEvalStep F hv cur hsz hu).mpr (Or.inl hc)

theorem upEvalStep_eq_or_countTrue_lt (F : FrameFacts) (hv : F.Valid) (cur : Array Bool)
    (hsz : cur.size = F.n) (hne : upEvalStep F (buildFrameIndex F) cur ≠ cur) :
    countTrue F.n cur < countTrue F.n (upEvalStep F (buildFrameIndex F) cur) := by
  have hex : ∃ i, i < F.n ∧ cur.getD i false = false ∧ (upEvalStep F (buildFrameIndex F) cur).getD i false = true := by
    by_cases hno : ∀ i, i < F.n → cur.getD i false = (upEvalStep F (buildFrameIndex F) cur).getD i false
    · exfalso; apply hne
      apply Array.ext
      · rw [upEvalStep_size F cur hsz, hsz]
      · intro i h1 h2
        have hlt : i < F.n := hsz ▸ h2
        have heq := hno i hlt
        have hc : cur.getD i false = cur[i] := by simp [Array.getD_eq_getD_getElem?, h2]
        have hs : (upEvalStep F (buildFrameIndex F) cur).getD i false =
            (upEvalStep F (buildFrameIndex F) cur)[i] := by
          simp [Array.getD_eq_getD_getElem?, h1]
        exact (hs.symm.trans heq.symm).trans hc
    · have hex' : ∃ i, i < F.n ∧ cur.getD i false ≠ (upEvalStep F (buildFrameIndex F) cur).getD i false := by
        by_cases hhex : ∃ i, i < F.n ∧ cur.getD i false ≠ (upEvalStep F (buildFrameIndex F) cur).getD i false
        · exact hhex
        · exfalso; apply hno; intro i hi
          by_cases heq : cur.getD i false = (upEvalStep F (buildFrameIndex F) cur).getD i false
          · exact heq
          · exact absurd ⟨i, hi, heq⟩ hhex
      rcases hex' with ⟨i, hi, hne_i⟩
      cases hc : cur.getD i false
      · cases hs : (upEvalStep F (buildFrameIndex F) cur).getD i false
        · exact absurd (hc.trans hs.symm) hne_i
        · exact ⟨i, hi, hc, hs⟩
      · have hm := upEvalStep_mono F hv cur hsz hi hc
        rw [hc, hm] at hne_i
        exact absurd rfl hne_i
  rcases hex with ⟨y, hylt, hyf, hyt⟩
  unfold countTrue
  exact filter_length_lt_of_imp (fun i => cur.getD i false)
    (fun i => (upEvalStep F (buildFrameIndex F) cur).getD i false)
    (List.range F.n) (fun x hx hcx => upEvalStep_mono F hv cur hsz (List.mem_range.mp hx) hcx)
    y (List.mem_range.mpr hylt) hyt hyf

theorem upEvalCloseLoop_size (F : FrameFacts) :
    ∀ k (cur : Array Bool), cur.size = F.n → (upEvalCloseLoop F (buildFrameIndex F) k cur).size = F.n
  | 0, _, h => h
  | k + 1, cur, h => by
      simp only [upEvalCloseLoop]
      split
      · exact h
      · exact upEvalCloseLoop_size F k _ (upEvalStep_size F cur h)

theorem upEvalCloseLoop_mono (F : FrameFacts) (hv : F.Valid) :
    ∀ k (cur : Array Bool) {u : Nat}, cur.size = F.n → u < F.n →
      cur.getD u false = true → (upEvalCloseLoop F (buildFrameIndex F) k cur).getD u false = true
  | 0, _, _, _, _, huc => huc
  | k + 1, cur, u, hsz, hu, huc => by
      simp only [upEvalCloseLoop]
      split
      · exact huc
      · exact upEvalCloseLoop_mono F hv k _ (upEvalStep_size F cur hsz) hu
          (upEvalStep_mono F hv cur hsz hu huc)

theorem upEvalCloseLoop_fixed (F : FrameFacts) (hv : F.Valid) :
    ∀ k (cur : Array Bool), cur.size = F.n → F.n ≤ countTrue F.n cur + k →
      upEvalStep F (buildFrameIndex F) (upEvalCloseLoop F (buildFrameIndex F) k cur) =
        upEvalCloseLoop F (buildFrameIndex F) k cur
  | 0, cur, hsz, hk => by
      by_cases heq : upEvalStep F (buildFrameIndex F) cur = cur
      · exact heq
      · have hlt := upEvalStep_eq_or_countTrue_lt F hv cur hsz heq
        have hle := countTrue_le F.n (upEvalStep F (buildFrameIndex F) cur)
        omega
  | k + 1, cur, hsz, hk => by
      simp only [upEvalCloseLoop]
      by_cases hbeq : (upEvalStep F (buildFrameIndex F) cur == cur) = true
      · simp only [hbeq, ↓reduceIte]; exact beq_iff_eq.mp hbeq
      · have hne_b : (upEvalStep F (buildFrameIndex F) cur == cur) = false := Bool.eq_false_iff.mpr hbeq
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
        have hne : upEvalStep F (buildFrameIndex F) cur ≠ cur := fun h => hbeq (beq_iff_eq.mpr h)
        have hlt := upEvalStep_eq_or_countTrue_lt F hv cur hsz hne
        exact upEvalCloseLoop_fixed F hv k _ (upEvalStep_size F cur hsz) (by omega)

theorem upEvalCloseLoop_sound (F : FrameFacts) (hv : F.Valid) (init : Array Bool) (hsz : init.size = F.n)
    (hinit_ev : ∀ v, v < F.n → init.getD v false = true → (F.cell v).isEval = true) :
    ∀ k (cur : Array Bool), cur.size = F.n →
      (∀ u, u < F.n → cur.getD u false = true →
        (F.cell u).isEval = true ∧
          ∃ v, v < F.n ∧ init.getD v false = true ∧ RTC (EvalRel F) u v) →
      ∀ d, d < F.n → (upEvalCloseLoop F (buildFrameIndex F) k cur).getD d false = true →
        (F.cell d).isEval = true ∧
          ∃ v, v < F.n ∧ init.getD v false = true ∧ RTC (EvalRel F) d v
  | 0, cur, _, inv, d, hd, hdc => inv d hd hdc
  | k + 1, cur, hszc, inv, d, hd, hdc => by
      simp only [upEvalCloseLoop] at hdc
      split at hdc
      · exact inv d hd hdc
      · refine upEvalCloseLoop_sound F hv init hsz hinit_ev k _ (upEvalStep_size F cur hszc) ?_ d hd hdc
        intro u hu hstep
        rw [getD_upEvalStep F hv cur hszc hu] at hstep
        rcases hstep with hc | ⟨hue, w, hwlt, hcw, a, ho, haw⟩
        · exact inv u hu hc
        · rcases inv w hwlt hcw with ⟨hwe, v, hvlt, hvi, hwv⟩
          exact ⟨hue, v, hvlt, hvi, RTC.head ⟨hu, hwlt, hue, hwe, a, ho, haw⟩ hwv⟩

theorem execUpLiftArr_iff (F : FrameFacts) (hv : F.Valid) (g : Bool) (seedMask : Array Bool)
    (_hsz : seedMask.size = F.n) {d : Nat} (hd : d < F.n) :
    (execUpLiftArr F (buildFrameIndex F) g seedMask).getD d false = true ↔
      (F.cell d).isEval = true ∧
        ∃ v, v < F.n ∧ seedMask.getD v false = true ∧ (F.cell v).isEval = true ∧
          (if g then RTC (EvalRel F) d v else d = v) := by
  simp only [execUpLiftArr]
  let evalSeed := mkBoolArr F.n fun v => seedMask.getD v false && (F.cell v).isEval
  have hes_sz : evalSeed.size = F.n := by simp [evalSeed, mkBoolArr]
  have hes_get : ∀ v, v < F.n →
      (evalSeed.getD v false = true ↔ seedMask.getD v false = true ∧ (F.cell v).isEval = true) := by
    intro v hvlt
    simp only [evalSeed, mkBoolArr, getD_ofFn_lt _ false hvlt, Bool.and_eq_true]
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hes_get d hd]
    constructor
    · rintro ⟨hsd, hde⟩; exact ⟨hde, d, hd, hsd, hde, rfl⟩
    · rintro ⟨_, v, _, hsv, _, rfl⟩; exact ⟨hsv, ‹(F.cell d).isEval = true›⟩
  · simp only [↓reduceIte]
    constructor
    · intro hclos
      have hes_ev : ∀ v, v < F.n → evalSeed.getD v false = true → (F.cell v).isEval = true := by
        intro v hvlt hv'; exact ((hes_get v hvlt).mp hv').2
      rcases upEvalCloseLoop_sound F hv evalSeed hes_sz hes_ev F.n evalSeed hes_sz
          (fun u hu hue => ⟨hes_ev u hu hue, u, hu, hue, .refl u⟩) d hd hclos with
        ⟨hde, v, hvlt, hves, hdv⟩
      rcases (hes_get v hvlt).mp hves with ⟨hsv, hve⟩
      exact ⟨hde, v, hvlt, hsv, hve, hdv⟩
    · rintro ⟨hde, v, hvlt, hsv, hve, hdv⟩
      have hres_v : (upEvalCloseLoop F (buildFrameIndex F) F.n evalSeed).getD v false = true :=
        upEvalCloseLoop_mono F hv F.n evalSeed hes_sz hvlt ((hes_get v hvlt).mpr ⟨hsv, hve⟩)
      have hfix := upEvalCloseLoop_fixed F hv F.n evalSeed hes_sz (by omega)
      have hres_sz : (upEvalCloseLoop F (buildFrameIndex F) F.n evalSeed).size = F.n :=
        upEvalCloseLoop_size F F.n evalSeed hes_sz
      have hflip : RTC (fun x y => EvalRel F y x) v d := rtc_flip.mpr hdv
      clear hdv
      induction hflip with
      | refl => exact hres_v
      | @tail w u _ step ih =>
          have hwres := ih step.2.1 step.2.2.2.1
          have hup : (upEvalStep F (buildFrameIndex F)
              (upEvalCloseLoop F (buildFrameIndex F) F.n evalSeed)).getD u false = true := by
            rw [getD_upEvalStep F hv _ hres_sz step.1]
            exact Or.inr ⟨step.2.2.1, w, step.2.1, hwres, step.2.2.2.2⟩
          rw [hfix] at hup; exact hup

/-- **Exact Frame / Delta Duality**: for every valid tip `F`, delta `D`, grounded mode `g`,
and evaluated cell `d < F.n`, backward `execDirty` fires on `d` if and only if forward
`execTouches` fires on `d`'s frame. -/
theorem execDirty_iff_execTouches (F : FrameFacts) (hv : F.Valid) (g : Bool) (D : DeltaFacts)
    {d : Nat} (hd : d < F.n) (heval : (F.cell d).isEval = true) :
    (execDirty F g D).getD d false = true ↔ execTouches F d g D = true := by
  have frProps := execFrame_fields_iff F hv hd g
  rcases frProps with ⟨⟨hrd_sz, hgrd_sz, hjdg_sz, hnmd_sz, hsrc_sz, hev_sz, hwtc_sz, hfbk_sz⟩,
    _, hgrd_iff, hjdg_iff, hnmd_iff, hsrc_iff, hwtc_iff, hfbk_iff, hcov_iff⟩
  simp only [execDirty, execDirtyWith, execTouches]
  by_cases hrules : (F.rulesWaiting || D.newScopeRulesChange) = true
  · simp only [hrules, ↓reduceIte, mkBoolArr, getD_ofFn_lt _ false hd, heval, true_iff]
    dsimp only [execTouchesWith]
    rw [hrules]
    cases (execFrameWith F (buildFrameIndex F) d g).covered <;> simp
  · have hrules_f : (F.rulesWaiting || D.newScopeRulesChange) = false := Bool.eq_false_iff.mpr hrules
    simp only [hrules_f, Bool.false_eq_true, ↓reduceIte]
    let ix := buildFrameIndex F
    let gs0 := mkBoolArr F.n fun x => !(F.cell x).isLocal
    let gs1 := markListGo D.newEvicts gs0
    let gs2 := D.newSeals.foldl (fun acc x =>
      if x < F.n then
        let acc1 := markListGo (F.cell x).evict acc
        if (F.cell x).isLatching then markListGo [x] acc1 else acc1
      else acc) gs1
    have hgs0_sz : gs0.size = F.n := by simp [gs0, mkBoolArr]
    have hgs1_sz : gs1.size = F.n := (markListGo_size _ _).trans hgs0_sz
    have hgs2_sz : gs2.size = F.n := by
      have hfold : ∀ (xs : List Nat) (a : Array Bool), a.size = F.n →
          (xs.foldl (fun acc x =>
            if x < F.n then
              let acc1 := markListGo (F.cell x).evict acc
              if (F.cell x).isLatching then markListGo [x] acc1 else acc1
            else acc) a).size = F.n := by
        intro xs a ha
        induction xs generalizing a with
        | nil => exact ha
        | cons x rest ih =>
            simp only [List.foldl_cons]
            apply ih
            split
            · by_cases hlat : (F.cell x).isLatching = true <;> simp [hlat, markListGo_size, ha]
            · exact ha
      exact hfold D.newSeals gs1 hgs1_sz
    have hgs2_iff : ∀ x, x < F.n → (gs2.getD x false = true ↔
        (F.cell x).isLocal = false ∨
        x ∈ D.newEvicts ∨
        (∃ s ∈ D.newSeals, s < F.n ∧ (x ∈ (F.cell s).evict ∨ (x = s ∧ (F.cell s).isLatching = true)))) := by
      have hfold_get : ∀ (xs : List Nat) (a : Array Bool), a.size = F.n → ∀ x, x < F.n →
          ((xs.foldl (fun acc s =>
            if s < F.n then
              let acc1 := markListGo (F.cell s).evict acc
              if (F.cell s).isLatching then markListGo [s] acc1 else acc1
            else acc) a).getD x false = true ↔
            (∃ s ∈ xs, s < F.n ∧ (x ∈ (F.cell s).evict ∨ (x = s ∧ (F.cell s).isLatching = true))) ∨
              a.getD x false = true) := by
        intro xs a ha x hx
        induction xs generalizing a with
        | nil => simp
        | cons s rest ih =>
            simp only [List.foldl_cons]
            have ha1 : (if s < F.n then
                let acc1 := markListGo (F.cell s).evict a
                if (F.cell s).isLatching then markListGo [s] acc1 else acc1
              else a).size = F.n := by
              split
              · split <;> simp [markListGo_size, ha]
              · exact ha
            rw [ih _ ha1]
            by_cases hslt : s < F.n
            · simp only [hslt, ↓reduceIte]
              have hev_sz1 : (markListGo (F.cell s).evict a).size = F.n := (markListGo_size _ _).trans ha
              by_cases hslat : (F.cell s).isLatching = true
              · simp only [hslat, ↓reduceIte]
                rw [getD_markListGo [s] _ x (hev_sz1.symm ▸ hx), getD_markListGo _ _ x (ha.symm ▸ hx), List.mem_singleton]
                constructor
                · rintro (⟨s', hs', hs'lt, hdisj⟩ | (rfl | hevx | ha'))
                  · exact Or.inl ⟨s', List.mem_cons_of_mem s hs', hs'lt, hdisj⟩
                  · exact Or.inl ⟨x, List.mem_cons_self, hslt, Or.inr ⟨rfl, hslat⟩⟩
                  · exact Or.inl ⟨s, List.mem_cons_self, hslt, Or.inl hevx⟩
                  · exact Or.inr ha'
                · rintro (⟨s', hs', hs'lt, hdisj⟩ | ha')
                  · rcases List.mem_cons.mp hs' with rfl | hs''
                    · rcases hdisj with hevx | ⟨rfl, _⟩
                      · exact Or.inr (Or.inr (Or.inl hevx))
                      · exact Or.inr (Or.inl rfl)
                    · exact Or.inl ⟨s', hs'', hs'lt, hdisj⟩
                  · exact Or.inr (Or.inr (Or.inr ha'))
              · have hsf : (F.cell s).isLatching = false := Bool.eq_false_iff.mpr hslat
                simp only [hsf, Bool.false_eq_true, ↓reduceIte]
                rw [getD_markListGo _ _ x (ha.symm ▸ hx)]
                constructor
                · rintro (⟨s', hs', hs'lt, hdisj⟩ | (hevx | ha'))
                  · exact Or.inl ⟨s', List.mem_cons_of_mem s hs', hs'lt, hdisj⟩
                  · exact Or.inl ⟨s, List.mem_cons_self, hslt, Or.inl hevx⟩
                  · exact Or.inr ha'
                · rintro (⟨s', hs', hs'lt, hdisj⟩ | ha')
                  · rcases List.mem_cons.mp hs' with rfl | hs''
                    · rcases hdisj with hevx | ⟨_, hlat'⟩
                      · exact Or.inr (Or.inl hevx)
                      · rw [hlat'] at hsf; contradiction
                    · exact Or.inl ⟨s', hs'', hs'lt, hdisj⟩
                  · exact Or.inr (Or.inr ha')
            · simp only [hslt, ↓reduceIte]
              constructor
              · rintro (⟨s', hs', hs'lt, hdisj⟩ | ha')
                · exact Or.inl ⟨s', List.mem_cons_of_mem s hs', hs'lt, hdisj⟩
                · exact Or.inr ha'
              · rintro (⟨s', hs', hs'lt, hdisj⟩ | ha')
                · rcases List.mem_cons.mp hs' with rfl | hs''
                  · exact absurd hs'lt hslt
                  · exact Or.inl ⟨s', hs'', hs'lt, hdisj⟩
                · exact Or.inr ha'
      intro x hx
      rw [hfold_get D.newSeals gs1 hgs1_sz x hx]
      rw [getD_markListGo D.newEvicts gs0 x (hgs0_sz.symm ▸ hx)]
      simp only [gs0, mkBoolArr, getD_ofFn_lt _ false hx, Bool.not_eq_true']
      rw [or_left_comm, @or_comm ((F.cell x).isLocal = false)]
      rw [← or_assoc, @or_comm (x ∈ D.newEvicts)]
    let rs := clos F.n ix.bFwd gs2
    let anc := clos F.n ix.relFwd rs
    let evFromGuard := markEvalOptJPre F ix anc (Array.replicate F.n false)
    have hrs_sz : rs.size = F.n := clos_size F.n _ gs2 hgs2_sz
    have hanc_sz : anc.size = F.n := clos_size F.n _ rs hrs_sz
    have hevFG_sz : evFromGuard.size = F.n := (markEvalOptJPre_size F anc _).trans (by simp)
    let ev1 := if F.waiting || D.newScopeFallback then
      Array.ofFn (n := F.n) fun v => evFromGuard.getD v.val false || ((F.cell v.val).isEval && !(F.cell v.val).hasOwnPol)
      else evFromGuard
    have hev1_sz : ev1.size = F.n := by
      by_cases hwf : (F.waiting || D.newScopeFallback) = true
      · simp [ev1, hwf]
      · simp [ev1, Bool.eq_false_iff.mpr hwf, hevFG_sz]
    let ev2 := markListGo D.newAttests ev1
    let ev3 := markListGo D.newVerdictPayloads ev2
    let ev4 := D.newVerdictNamedCells.foldl (fun acc m => markListGo (namedFor F ix m) acc) ev3
    let ev5 := D.newSeals.foldl (fun acc x => markListGo (judgedBy F ix x) acc) ev4
    have hev2_sz : ev2.size = F.n := (markListGo_size _ _).trans hev1_sz
    have hev3_sz : ev3.size = F.n := (markListGo_size _ _).trans hev2_sz
    have hev4_sz : ev4.size = F.n := (foldl_markListGo_size _ _ _).trans hev3_sz
    have hev5_sz : ev5.size = F.n := (foldl_markListGo_size _ _ _).trans hev4_sz
    have hevFG_iff : ∀ v, v < F.n → (evFromGuard.getD v false = true ↔
        (F.cell v).isEval = true ∧ ∃ a r x,
          Opt (JRel F) v a ∧ RTC (RelRel F) a r ∧ RTC (BRel F) r x ∧ x < F.n ∧ gs2.getD x false = true) := by
      intro v hvlt
      rw [getD_markEvalOptJPre F hv anc _ hanc_sz (by simp) hvlt, getD_replicate_lt false false hvlt]
      simp only [Bool.false_eq_true, or_false]
      constructor
      · rintro ⟨hve, a, halt, hanc_a, hva⟩
        rw [clos_relFwd_iff F hv rs hrs_sz halt] at hanc_a
        rcases hanc_a with ⟨r, hrlt, hrs_r, har⟩
        rw [clos_bFwd_iff F hv gs2 hgs2_sz hrlt] at hrs_r
        rcases hrs_r with ⟨x, hxlt, hgx, hrx⟩
        exact ⟨hve, a, r, x, hva, har, hrx, hxlt, hgx⟩
      · rintro ⟨hve, a, r, x, hva, har, hrx, hxlt, hgx⟩
        have halt := opt_jrel_lt F hv hvlt hva
        have hrlt := rtc_relrel_lt F halt har
        refine ⟨hve, a, halt, ?_, hva⟩
        rw [clos_relFwd_iff F hv rs hrs_sz halt]
        refine ⟨r, hrlt, ?_, har⟩
        rw [clos_bFwd_iff F hv gs2 hgs2_sz hrlt]
        exact ⟨x, hxlt, hgx, hrx⟩
    have hev5_iff : ∀ v, v < F.n → (ev5.getD v false = true ∧ (F.cell v).isEval = true ↔
        (F.cell v).isEval = true ∧ (
          (∃ a r x, Opt (JRel F) v a ∧ RTC (RelRel F) a r ∧ RTC (BRel F) r x ∧ x < F.n ∧ gs2.getD x false = true) ∨
          ((F.waiting || D.newScopeFallback) = true ∧ (F.cell v).hasOwnPol = false) ∨
          v ∈ D.newAttests ∨
          v ∈ D.newVerdictPayloads ∨
          (∃ m ∈ D.newVerdictNamedCells, NamedCellRel F v m) ∨
          (∃ s ∈ D.newSeals, JudgeRel F v s))) := by
      intro v hvlt
      rw [getD_foldl_markListGo (judgedBy F ix) D.newSeals ev4 v (hev4_sz.symm ▸ hvlt)]
      rw [getD_foldl_markListGo (namedFor F ix) D.newVerdictNamedCells ev3 v (hev3_sz.symm ▸ hvlt)]
      rw [getD_markListGo D.newVerdictPayloads ev2 v (hev2_sz.symm ▸ hvlt)]
      rw [getD_markListGo D.newAttests ev1 v (hev1_sz.symm ▸ hvlt)]
      have hev1_iff : ev1.getD v false = true ↔
          evFromGuard.getD v false = true ∨
          ((F.waiting || D.newScopeFallback) = true ∧ (F.cell v).isEval = true ∧ (F.cell v).hasOwnPol = false) := by
        simp only [ev1]
        by_cases hwf : (F.waiting || D.newScopeFallback) = true
        · rw [if_pos hwf, getD_ofFn_lt _ false hvlt]
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨(Bool.or_eq_true _ _).mp hwf, h1, h2⟩
          · rintro (h | ⟨_, h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h1, h2⟩
        · have hwff : (F.waiting || D.newScopeFallback) = false := Bool.eq_false_iff.mpr hwf
          rw [if_neg (by simp [hwff])]; exact ⟨Or.inl, fun h => h.elim id (fun h' => by rw [h'.1] at hwff; contradiction)⟩
      rw [hev1_iff, hevFG_iff v hvlt]
      constructor
      · rintro ⟨hdisj, hve⟩
        refine ⟨hve, ?_⟩
        rcases hdisj with ⟨s, hs, hjs⟩ | ⟨m, hm, hnm⟩ | hpl | hat | ⟨_, hfg⟩ | ⟨hwf, _, hnp⟩
        · by_cases hslt : s < F.n
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, (mem_judgedBy F hv hslt hvlt).mp hjs⟩))))
          · simp [judgedBy, hslt] at hjs
        · by_cases hmlt : m < F.n
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, (mem_namedFor F hv hmlt hvlt).mp hnm⟩))))
          · simp [namedFor, hmlt] at hnm
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
        · exact Or.inr (Or.inr (Or.inl hat))
        · exact Or.inl hfg
        · exact Or.inr (Or.inl ⟨hwf, hnp⟩)
      · rintro ⟨hve, hfg | ⟨hwf, hnp⟩ | hat | hpl | ⟨m, hm, hnm⟩ | ⟨s, hs, hjs⟩⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hve, hfg⟩)))), hve⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hwf, hve, hnp⟩)))), hve⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hat))), hve⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hpl)), hve⟩
        · exact ⟨Or.inr (Or.inl ⟨m, hm, (mem_namedFor F hv hnm.1 hvlt).mpr hnm⟩), hve⟩
        · exact ⟨Or.inl ⟨s, hs, (mem_judgedBy F hv hjs.1 hvlt).mpr hjs⟩, hve⟩
    change (execUpLiftArr F ix g ev5).getD d false = true ↔ _
    rw [execUpLiftArr_iff F hv g ev5 hev5_sz hd]
    -- Now equate LHS (`exists v ...`) directly with `execTouches`!
    let fr := execFrame F d g
    have htouch_iff : execTouchesWith F ix d g D = true ↔
        (∃ x, x < F.n ∧ fr.guard.getD x false = true ∧ gs2.getD x false = true) ∨
        ((F.waiting || D.newScopeFallback) = true ∧ ∃ v, v < F.n ∧ fr.fallback.getD v false = true) ∨
        (∃ v ∈ D.newAttests, v < F.n ∧ fr.evaluated.getD v false = true) ∨
        (∃ v ∈ D.newVerdictPayloads, v < F.n ∧ fr.evaluated.getD v false = true) ∨
        (∃ m ∈ D.newVerdictNamedCells, m < F.n ∧ fr.named.getD m false = true) ∨
        (∃ s ∈ D.newSeals, s < F.n ∧ fr.judges.getD s false = true) := by
      -- Unfold execTouchesWith cleanly
      have hcov_neg : fr.covered = false ↔ ∃ x, x < F.n ∧ fr.guard.getD x false = true ∧ (F.cell x).isLocal = false := by
        rw [← Bool.not_eq_true (execFrame F d g).covered, hcov_iff]
        constructor
        · intro hno
          by_cases hex : ∃ x, x < F.n ∧ fr.guard.getD x false = true ∧ (F.cell x).isLocal = false
          · exact hex
          · exfalso; apply hno
            intro y hy hgy
            cases hloc : (F.cell y).isLocal
            · exact absurd ⟨y, hy, hgy, hloc⟩ hex
            · rfl
        · rintro ⟨x, hx, hgx, hloc⟩ hall
          have hl := hall x hx hgx
          rw [hl] at hloc; contradiction
      have hfbk_any : ((List.range F.n).any fun v => fr.fallback.getD v false) = true ↔
          ∃ v, v < F.n ∧ fr.fallback.getD v false = true := by
        simp [List.any_eq_true, List.mem_range]
      have hev_any : ∀ (xs : List Nat), xs.any (fun t => fr.guard.getD t false) = true ↔
          ∃ t ∈ xs, t < F.n ∧ fr.guard.getD t false = true := fun xs => by
        simp only [List.any_eq_true]
        exact ⟨fun ⟨t, ht, hgt⟩ => ⟨t, ht, getD_lt_of_true hgrd_sz hgt, hgt⟩,
               fun ⟨t, ht, _, hgt⟩ => ⟨t, ht, hgt⟩⟩
      have heval_any : ∀ (xs : List Nat), xs.any (fun v => fr.evaluated.getD v false) = true ↔
          ∃ v ∈ xs, v < F.n ∧ fr.evaluated.getD v false = true := fun xs => by
        simp only [List.any_eq_true]
        exact ⟨fun ⟨v, hv', hve⟩ => ⟨v, hv', getD_lt_of_true hev_sz hve, hve⟩,
               fun ⟨v, hv', _, hve⟩ => ⟨v, hv', hve⟩⟩
      have hnamed_any : ∀ (xs : List Nat), xs.any (fun m => fr.named.getD m false) = true ↔
          ∃ m ∈ xs, m < F.n ∧ fr.named.getD m false = true := fun xs => by
        simp only [List.any_eq_true]
        exact ⟨fun ⟨m, hm', hnm⟩ => ⟨m, hm', getD_lt_of_true hnmd_sz hnm, hnm⟩,
               fun ⟨m, hm', _, hnm⟩ => ⟨m, hm', hnm⟩⟩
      have hwatch_any : D.newSeals.any (fun x => fr.watch.getD x false) = true ↔
          (∃ s ∈ D.newSeals, s < F.n ∧ fr.judges.getD s false = true) ∨
          (∃ x, x < F.n ∧ fr.guard.getD x false = true ∧
            ∃ s ∈ D.newSeals, s < F.n ∧ (x ∈ (F.cell s).evict ∨ (x = s ∧ (F.cell s).isLatching = true))) := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨s, hs, hws⟩
          have hslt := getD_lt_of_true hwtc_sz hws
          rw [hwtc_iff s hslt] at hws
          rcases hws with hj | hsrc | ⟨hgr, hlat⟩
          · exact Or.inl ⟨s, hs, hslt, hj⟩
          · rw [hsrc_iff s hslt] at hsrc
            rcases hsrc with ⟨v, hvp, a, r, x, hva, har, hrx, hxev⟩
            have hxlt := hv.evict s x hslt hxev
            exact Or.inr ⟨x, hxlt, (hgrd_iff x hxlt).mpr ⟨v, hvp, a, r, hva, har, hrx⟩, s, hs, hslt, Or.inl hxev⟩
          · exact Or.inr ⟨s, hslt, hgr, s, hs, hslt, Or.inr ⟨rfl, hlat⟩⟩
        · rintro (⟨s, hs, hslt, hj⟩ | ⟨x, hxlt, hgr, s, hs, hslt, hxev | ⟨rfl, hlat⟩⟩)
          · exact ⟨s, hs, (hwtc_iff s hslt).mpr (Or.inl hj)⟩
          · refine ⟨s, hs, (hwtc_iff s hslt).mpr (Or.inr (Or.inl ?_))⟩
            rw [hsrc_iff s hslt]
            rcases (hgrd_iff x hxlt).mp hgr with ⟨v, hvp, a, r, hva, har, hrx⟩
            exact ⟨v, hvp, a, r, x, hva, har, hrx, hxev⟩
          · exact ⟨x, hs, (hwtc_iff x hslt).mpr (Or.inr (Or.inr ⟨hgr, hlat⟩))⟩
      dsimp only [execTouchesWith]
      rw [show execFrameWith F ix d g = fr from rfl, hrules_f]
      by_cases hcov : fr.covered = true
      · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hwf_cond :
            (((List.range F.n).any fun v => fr.fallback.getD v false) && (F.waiting || D.newScopeFallback)) = true
        · rw [if_pos hwf_cond]
          simp only [true_iff]
          simp only [Bool.and_eq_true, hfbk_any] at hwf_cond
          exact Or.inr (Or.inl ⟨hwf_cond.2, hwf_cond.1⟩)
        · rw [if_neg hwf_cond]
          simp only [Bool.and_eq_true, Bool.or_eq_true, hfbk_any, not_and] at hwf_cond
          simp only [Bool.or_eq_true, hev_any, heval_any, hnamed_any, hwatch_any]
          constructor
          · rintro ((((hev | hat) | hpl) | hnm) | (hjd | ⟨x, hx, hgr, hs⟩))
            · rcases hev with ⟨x, hxmem, hxlt, hgr⟩
              exact Or.inl ⟨x, hxlt, hgr, (hgs2_iff x hxlt).mpr (Or.inr (Or.inl hxmem))⟩
            · exact Or.inr (Or.inr (Or.inl hat))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hpl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hjd))))
            · exact Or.inl ⟨x, hx, hgr, (hgs2_iff x hx).mpr (Or.inr (Or.inr hs))⟩
          · rintro (⟨x, hx, hgr, hgs⟩ | ⟨hwf, hfb⟩ | hat | hpl | hnm | hjd)
            · rcases (hgs2_iff x hx).mp hgs with hloc | hevm | hs
              · have := hcov_iff.mp hcov x hx hgr; rw [this] at hloc; contradiction
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hevm, hx, hgr⟩)))
              · exact Or.inr (Or.inr ⟨x, hx, hgr, hs⟩)
            · exact absurd hwf (hwf_cond hfb)
            · exact Or.inl (Or.inl (Or.inl (Or.inr hat)))
            · exact Or.inl (Or.inl (Or.inr hpl))
            · exact Or.inl (Or.inr hnm)
            · exact Or.inr (Or.inl hjd)
      · have hcovf : fr.covered = false := Bool.eq_false_iff.mpr hcov
        rcases hcov_neg.mp hcovf with ⟨x, hx, hgr, hloc⟩
        simp only [hcovf, Bool.not_false, ↓reduceIte, true_iff]
        exact Or.inl ⟨x, hx, hgr, (hgs2_iff x hx).mpr (Or.inl hloc)⟩
    rw [htouch_iff]
    -- Now connect `∃ v < F.n, ev5[v] ∧ isEval v ∧ reach` directly with `fr` fields via `execFrame_fields_iff`!
    constructor
    · rintro ⟨_, v, hvlt, hvev5, hve, hdv⟩
      have hp : v < F.n ∧ (if g then RTC (RawEvalRel F) d v else v = d) := by
        refine ⟨hvlt, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hdv ⊢; exact hdv.symm
        · simp only [↓reduceIte] at hdv ⊢; exact (rtc_eval_iff_raw F heval v).mp hdv
      rcases (hev5_iff v hvlt).mp ⟨hvev5, hve⟩ with ⟨_, hfg | ⟨hwf, hnp⟩ | hat | hpl | ⟨m, hm, hnm⟩ | ⟨s, hs, hjs⟩⟩
      · rcases hfg with ⟨a, r, x, hva, har, hrx, hxlt, hgx⟩
        exact Or.inl ⟨x, hxlt, (hgrd_iff x hxlt).mpr ⟨v, hp, a, r, hva, har, hrx⟩, hgx⟩
      · exact Or.inr (Or.inl ⟨hwf, v, hvlt, (hfbk_iff v hvlt).mpr ⟨hp, hnp⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨v, hat, hvlt, (execFrame_ev_iff F hv hd g hvlt).mpr hp.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hpl, hvlt, (execFrame_ev_iff F hv hd g hvlt).mpr hp.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, hnm.1, (hnmd_iff m hnm.1).mpr ⟨v, hp, hnm⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, hjs.1, (hjdg_iff s hjs.1).mpr ⟨v, hp, hjs⟩⟩))))
    · rintro (⟨x, hx, hgr, hgx⟩ | ⟨hwf, v, hvlt, hfb⟩ | ⟨v, hat, hvlt, hevv⟩ |
              ⟨v, hpl, hvlt, hevv⟩ | ⟨m, hm, hmlt, hnm⟩ | ⟨s, hs, hslt, hjs⟩)
      · rcases (hgrd_iff x hx).mp hgr with ⟨v, hp, a, r, hva, har, hrx⟩
        have hve := eval_of_frame_prop F heval g hp.2
        refine ⟨heval, v, hp.1, ((hev5_iff v hp.1).mpr ⟨hve, Or.inl ⟨a, r, x, hva, har, hrx, hx, hgx⟩⟩).1, hve, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hp.2.symm
        · simp only [↓reduceIte] at hp ⊢; exact (rtc_eval_iff_raw F heval v).mpr hp.2
      · rcases (hfbk_iff v hvlt).mp hfb with ⟨hp, hnp⟩
        have hve := eval_of_frame_prop F heval g hp.2
        refine ⟨heval, v, hvlt, ((hev5_iff v hvlt).mpr ⟨hve, Or.inr (Or.inl ⟨hwf, hnp⟩)⟩).1, hve, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hp.2.symm
        · simp only [↓reduceIte] at hp ⊢; exact (rtc_eval_iff_raw F heval v).mpr hp.2
      · have hp2 := (execFrame_ev_iff F hv hd g hvlt).mp hevv
        have hve := eval_of_frame_prop F heval g hp2
        refine ⟨heval, v, hvlt, ((hev5_iff v hvlt).mpr ⟨hve, Or.inr (Or.inr (Or.inl hat))⟩).1, hve, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp2 ⊢; exact hp2.symm
        · simp only [↓reduceIte] at hp2 ⊢; exact (rtc_eval_iff_raw F heval v).mpr hp2
      · have hp2 := (execFrame_ev_iff F hv hd g hvlt).mp hevv
        have hve := eval_of_frame_prop F heval g hp2
        refine ⟨heval, v, hvlt, ((hev5_iff v hvlt).mpr ⟨hve, Or.inr (Or.inr (Or.inr (Or.inl hpl)))⟩).1, hve, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp2 ⊢; exact hp2.symm
        · simp only [↓reduceIte] at hp2 ⊢; exact (rtc_eval_iff_raw F heval v).mpr hp2
      · rcases (hnmd_iff m hmlt).mp hnm with ⟨v, hp, hnmrel⟩
        have hve := eval_of_frame_prop F heval g hp.2
        refine ⟨heval, v, hp.1,
          ((hev5_iff v hp.1).mpr ⟨hve, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, hnmrel⟩))))⟩).1, hve, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hp.2.symm
        · simp only [↓reduceIte] at hp ⊢; exact (rtc_eval_iff_raw F heval v).mpr hp.2
      · rcases (hjdg_iff s hslt).mp hjs with ⟨v, hp, hjdrel⟩
        have hve := eval_of_frame_prop F heval g hp.2
        refine ⟨heval, v, hp.1,
          ((hev5_iff v hp.1).mpr ⟨hve, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, hjdrel⟩))))⟩).1, hve, ?_⟩
        cases g
        · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hp.2.symm
        · simp only [↓reduceIte] at hp ⊢; exact (rtc_eval_iff_raw F heval v).mpr hp.2

end Vars1.Exec
