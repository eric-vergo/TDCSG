/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianRealizationCost
public import TDCSG.CriticalRadius.ThresholdContacts
import TDCSG.Family.RepeatWord

/-!
# Minimum radius for prescribed mechanical spellings

Pull all prefix tests at the four branch endpoints back to the base of the phase
segment. The resulting finite set depends only on the spelling lists and order.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Metric Continuation

variable {n : ℕ} {a r : ℝ} {c h : ℂ} {w : Bool → List Letter}

/-- Each successive centre pulled back through all preceding rotations. -/
noncomputable def prefixTests (n : ℕ) : List Letter → Set ℂ
  | [] => ∅
  | l :: u => insert l.center ((Family.inverseLetter l).glob n '' prefixTests n u)

theorem finite_prefixTests (n : ℕ) (u : List Letter) : (prefixTests n u).Finite := by
  induction u with
  | nil => exact finite_empty
  | cons l u ih => exact (ih.image _).insert _

theorem wordCost_le_iff_prefixTests (hr : 0 ≤ r) (u : List Letter) (y : ℂ) :
    wordCost n u y ≤ r ↔ prefixTests n u ⊆ closedBall y r := by
  induction u generalizing y with
  | nil => simp [prefixTests, hr]
  | cons l u ih =>
    rw [wordCost_cons, max_le_iff, ih, prefixTests, insert_subset_iff, mem_closedBall,
      dist_comm l.center, image_subset_iff]
    refine and_congr_right fun _ ↦ ?_
    apply Iff.of_eq
    congr 1
    ext x
    have undo : (Family.inverseLetter l).glob n (l.glob n y) = y :=
      Family.globalWord_reverse_inverse n [l] y
    have he := ((disks n).isometry (Family.inverseLetter l)).dist_eq x (l.glob n y)
    change dist ((Family.inverseLetter l).glob n x) ((Family.inverseLetter l).glob n _) = _ at he
    rw [undo] at he
    simp only [mem_preimage, mem_closedBall, he]

private theorem center_mem (n : ℕ) (l : Letter) : l.center ∈ cyclotomicField n := by
  cases l <;> simp [Letter.center, leftCenter, rightCenter]

private theorem glob_mem (hn : n ≠ 0) (l : Letter) (hc : c ∈ cyclotomicField n) :
    l.glob n c ∈ cyclotomicField n := by
  have hpow : l.factor n ^ n = 1 := by
    have h₁ := (isPrimitiveRoot_factor hn).pow_eq_one
    have h₂ := (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
    cases l <;> first | exact h₁ | exact h₂
  exact add_mem (center_mem _ _) (mul_mem (CyclotomicSize.of_pow_eq_one hn hpow).mem_field
    (sub_mem hc (center_mem _ _)))

theorem prefixTests_subset (hn : n ≠ 0) (u : List Letter) :
    prefixTests n u ⊆ cyclotomicField n := by
  induction u with
  | nil => exact empty_subset _
  | cons l u ih =>
    rw [prefixTests, insert_subset_iff, image_subset_iff]
    exact ⟨center_mem _ _, fun _ hx ↦ glob_mem hn _ (ih hx)⟩

private theorem offset_mem (hn : n ≠ 0) (u : List Letter) :
    globalWord n u 0 ∈ cyclotomicField n := by
  suffices ∀ y ∈ cyclotomicField n, globalWord n u y ∈ cyclotomicField n from
    this 0 (zero_mem _)
  induction u with
  | nil => exact fun _ hy ↦ hy
  | cons l u ih => exact fun _ hy ↦ ih _ (glob_mem hn l hy)

/-- The first displacement minus the second gives the length vector.
The common endpoint is offset by the negative of the second displacement. -/
theorem placement_offsets
    (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) :
    globalWord n (w false) 0 - globalWord n (w true) 0 = h ∧
      -globalWord n (w true) 0 = (1 - a) • h := by
  simp only [hw, zero_add, ↓reduceIte, sub_smul, one_smul]
  exact ⟨sub_sub_cancel _ _, neg_sub _ _⟩

/-- The two branch endpoints per word, expressed as tests on the same base.
No phase or slope parameter is used to construct these tests. -/
noncomputable def placementTests (n : ℕ) (w : Bool → List Letter) : Set ℂ :=
  let v := globalWord n (w true) 0
  let d := globalWord n (w false) 0 - v
  (prefixTests n (w false) ∪ (fun y ↦ y - -v) '' prefixTests n (w false)) ∪
    ((fun y ↦ y - -v) '' prefixTests n (w true) ∪ (fun y ↦ y - d) '' prefixTests n (w true))

theorem finite_placementTests (n : ℕ) (w : Bool → List Letter) :
    (placementTests n w).Finite := by
  have hf := finite_prefixTests n (w false)
  have ht := finite_prefixTests n (w true)
  exact (hf.union (hf.image _)).union ((ht.image _).union (ht.image _))

theorem placementTests_subset (hn : n ≠ 0) (w : Bool → List Letter) :
    placementTests n w ⊆ cyclotomicField n := by
  have hv := offset_mem hn (w true)
  have hd := sub_mem (offset_mem hn (w false)) hv
  have shifted (b : Bool) {v : ℂ} (hm : v ∈ cyclotomicField n) :
      (fun y ↦ y - v) '' prefixTests n (w b) ⊆ cyclotomicField n :=
    image_subset_iff.mpr fun _ hy ↦ sub_mem (prefixTests_subset hn _ hy) hm
  exact union_subset (union_subset (prefixTests_subset hn _) (shifted false (neg_mem hv)))
    (union_subset (shifted true (neg_mem hv)) (shifted true hd))

/-- All four branch costs become a single enclosing disk condition. -/
theorem selectedCost_le_iff_placementTests (hr : 0 ≤ r)
    (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) :
    selectedCost n w a c h ≤ r ↔ placementTests n w ⊆ closedBall c r := by
  have shift (s : Set ℂ) (v : ℂ) :
      (fun y ↦ y - v) '' s ⊆ closedBall c r ↔ s ⊆ closedBall (c + v) r := by
    rw [image_subset_iff]
    have he : (fun y ↦ y - v) ⁻¹' closedBall c r = closedBall (c + v) r := by
      ext y
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm]
    rw [he]
  simp only [selectedCost, placementTests, max_le_iff, union_subset_iff, shift,
    (placement_offsets hw).1, (placement_offsets hw).2, wordCost_le_iff_prefixTests hr]

private theorem enclosing {S : Set ℂ} (hf : S.Finite) (hne : S.Nonempty)
    (hm : S ⊆ cyclotomicField n) :
    ∃ c ∈ cyclotomicField n, ∃ R : ℝ, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField n ∧
      S ⊆ closedBall c R ∧ IsLeast {r : ℝ | ∃ y, S ⊆ closedBall y r} R := by
  classical
  have ht := hf.toFinset_nonempty.mpr hne
  let f : ℂ → ℝ := fun y ↦ hf.toFinset.sup' ht fun p ↦ dist p y
  have hc : Continuous f :=
    Continuous.finset_sup'_apply (f := fun p y : ℂ ↦ dist p y) ht
      fun _ _ ↦ continuous_const.dist continuous_id
  have he (y : ℂ) (r : ℝ) : f y ≤ r ↔ S ⊆ closedBall y r := by
    simp only [f, Finset.sup'_le_iff, hf.mem_toFinset, subset_def, mem_closedBall]
  obtain ⟨p, hp⟩ := hne
  have hy (y : ℂ) : y ∈ closedBall p (f y) := by
    rw [mem_closedBall, dist_comm]
    exact mem_closedBall.mp ((he y _).mp le_rfl hp)
  obtain ⟨c, _, hmin⟩ := (isCompact_closedBall p (f p)).exists_isMinOn ⟨p, hy p⟩ hc.continuousOn
  have hsub := (he c _).mp le_rfl
  have hl : IsLeast {r : ℝ | ∃ y, S ⊆ closedBall y r} (f c) := by
    refine ⟨⟨c, hsub⟩, ?_⟩
    rintro r ⟨y, h⟩
    refine le_trans ?_ ((he y _).mpr h)
    rcases le_total (f y) (f p) with e | e
    · exact hmin (closedBall_subset_closedBall e (hy y))
    · exact (hmin (hy p)).trans e
  obtain ⟨z, ⟨hz, hdist⟩, hfield⟩ :=
    exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius hf.isCompact hsub hm hl
  refine ⟨c, hfield, f c, isAlgebraic_of_isLeast_enclosing_radius hf.isCompact hsub hl
    (fun _ h ↦ isAlgebraic_of_mem_cyclotomicField (hm h.1)), ?_, hsub, hl⟩
  have hd := sub_mem (hm hz) hfield
  rw [← mem_sphere.mp hdist, dist_eq_norm, ← Complex.mul_conj']
  exact mul_mem hd (conj_mem_cyclotomicField hd)

private theorem selected_nonneg (n : ℕ) (w : Bool → List Letter) (a : ℝ) (c h : ℂ) :
    0 ≤ selectedCost n w a c h :=
  le_max_of_le_left (le_max_of_le_left (wordCost_nonneg _ _ _))

/-- The cost minimum for the two fixed spellings. No irrationality assumption
is needed for minimizing the four endpoint tests themselves. -/
theorem minimum_selectedCost (hn : n ≠ 0) (hp : 0 < a) (hh : h ≠ 0)
    (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) :
    ∃ c ∈ cyclotomicField n, ∃ R : ℝ, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField n ∧
      selectedCost n w a c h = R ∧ IsLeast (range (fun y ↦ selectedCost n w a y h)) R := by
  have hne : (placementTests n w).Nonempty := by
    have he := hw false 0
    cases e : w false with
    | nil =>
      simp only [e, globalWord, zero_add, Bool.false_eq_true, ↓reduceIte] at he
      exact (smul_ne_zero hp.ne' hh he.symm).elim
    | cons l u => exact ⟨l.center, Or.inl (Or.inl (by simp [e, prefixTests]))⟩
  obtain ⟨c, hc, R, hR, hs, hsub, hl⟩ :=
    enclosing (finite_placementTests n w) hne (placementTests_subset hn w)
  obtain ⟨p, hp⟩ := hne
  have hr := dist_nonneg.trans (mem_closedBall.mp (hsub hp))
  have lower (y) : R ≤ selectedCost n w a y h :=
    hl.2 ⟨y, (selectedCost_le_iff_placementTests (selected_nonneg _ _ _ _ _) hw).mp le_rfl⟩
  have eq := le_antisymm ((selectedCost_le_iff_placementTests hr hw).mpr hsub) (lower c)
  refine ⟨c, hc, R, hR, hs, eq, ⟨c, eq⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact lower y

/-- All phases have the same attained threshold, optimized over every possible
trajectory with the prescribed spelling lists. -/
theorem minimum_tracks (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hh : h ≠ 0) (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) :
    ∃ c ∈ cyclotomicField n, ∃ R : ℝ, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField n ∧
      selectedCost n w a c h = R ∧ IsLeast (range (fun y ↦ selectedCost n w a y h)) R ∧
      ∀ x r, 0 ≤ r → (R ≤ r ↔ ∃ z, Tracks n r w (bit a x) z) := by
  obtain ⟨c, hc, R, hR, hs, he, hl⟩ := minimum_selectedCost hn hp hh hw
  refine ⟨c, hc, R, hR, hs, he, hl, fun x r hr ↦ ⟨fun hle ↦ ?_, ?_⟩⟩
  · exact ⟨fun i ↦ c + site h a x i, (tracks_iff_selectedCost hn ha hp ho hr w _).mpr
      ⟨c, h, hh, hw, he.trans_le hle, fun _ ↦ rfl⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, k, _, hk, hy, _⟩ := (tracks_iff_selectedCost hn ha hp ho hr w z).mp hz
    have ek : k = h := (placement_offsets hk).1.symm.trans (placement_offsets hw).1
    subst k
    exact (hl.2 ⟨y, rfl⟩).trans hy

/-- Even keeping both global actions fixed, different spellings have unbounded
optimal costs. An excursion and its reversal leave the action unchanged. -/
theorem unbounded_placement (hn : n ≠ 0) (hp : 0 < a) (hh : h ≠ 0)
    (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) (B : ℝ) :
    ∃ v : Bool → List Letter, (∀ b y, globalWord n (v b) y = globalWord n (w b) y) ∧
      ∃ R > B, IsAlgebraic ℚ R ∧ IsLeast (range (fun y ↦ selectedCost n v a y h)) R := by
  let d := a • h
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (smul_ne_zero hp.ne' hh)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / ‖d‖)
  have step (y) : globalWord n (w false) y = y + d := hw false y
  have ne : w false ≠ [] := by
    intro e
    exact (norm_pos_iff.mp hd) (by simpa [e, globalWord] using (step 0).symm)
  obtain ⟨l, u, hu⟩ := List.exists_cons_of_ne_nil ne
  let W (i) := (List.replicate i (w false)).flatten
  have succ (i) : W (i + 1) = w false ++ W i := by simp [W, List.replicate_succ]
  let t := W (k + 1)
  let v : Bool → List Letter := fun b ↦ (t ++ t.reverse.map Family.inverseLetter) ++ w b
  have he (b y) : globalWord n (v b) y = globalWord n (w b) y := by
    unfold v
    rw [Family.globalWord_append, Family.globalWord_append,
      Family.globalWord_reverse_inverse]
  obtain ⟨c, _, R, hR, _, eq, hl⟩ :=
    minimum_selectedCost hn hp hh (fun b y ↦ (he b y).trans (hw b y))
  refine ⟨v, he, R, ?_, hR, hl⟩
  have hr := (selected_nonneg _ _ _ _ _).trans eq.le
  have valid := (wordCost_le_iff hr).mp (max_le_iff.mp (max_le_iff.mp eq.le).1).1
  have hv : WordValid n R (W (k + 1)) c c :=
    ((Family.wordValid_append_iff _ _ _).mp ((Family.wordValid_append_iff _ _ _).mp valid).1).1
  have first {y} (hy : WordValid n R (w false) y y) : dist y l.center ≤ R := by
    rw [hu] at hy
    exact mem_closedBall.mp hy.1
  have last (i) {y} (hy : WordValid n R (W (i + 1)) y y) :
      dist (y + (i : ℂ) * d) l.center ≤ R := by
    induction i generalizing y with
    | zero =>
      rw [succ, Family.wordValid_append_iff] at hy
      simpa using first hy.1
    | succ i ih =>
      rw [succ, Family.wordValid_append_iff, step] at hy
      convert ih hy.2 using 2
      push_cast
      ring
  have e := last k hv
  rw [succ, Family.wordValid_append_iff] at hv
  have bound := (dist_triangle_right _ _ _).trans (add_le_add (first hv.1) e)
  rw [dist_self_add_right, norm_mul, Complex.norm_natCast] at bound
  linarith [(div_lt_iff₀ hd).mp hk]

end TDCSG.CriticalRadius.Sturmian
