/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter
open scoped goldenRatio

namespace TDCSG.StarExceptionalOrbitReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5

variable {r : ℝ} {x : ℂ} {i : Fin 5}

-- A finite list works for the full collection of infinite closed orbits.
theorem finite_physical (hr : R < r) :
    {S | ∃ x, (O r r x).Infinite ∧ S = O r r x ∧
      ∃ i, ¬ IsRepetitive (sample x i r)}.Finite := by
  apply (finite_exceptionalOrbits hr).subset
  rintro _ ⟨x, h, rfl, hi⟩
  exact ⟨x, (infinite_orbit_iff_seedThreshold_le five_radii).mp h, rfl, hi⟩

-- One positive occurrence pins the alignment across all seeds, and
-- distinguishes failure from every repetitive chart at the same radius.
theorem single_hit (hr : R < r) (hx : T x ≤ r) (hi : ¬ IsRepetitive (sample x i r)) :
    ∃ A : Set Label, A.Finite ∧ A.Nonempty ∧
      ∀ y, T y ≤ r → ∀ j v, v ∈ labelOccurrences A (sample y j r) →
        (fun z ↦ z + v) '' sample x i r = sample y j r ∧ O r r x = O r r y ∧
        ¬ IsRepetitive (sample y j r) := by
  obtain ⟨B, hb, h₀⟩ := exists_orbitMarker hr hx hi
  refine ⟨B, hb.finite, hb.nonempty, fun y hy j v hv ↦ ?_⟩
  have he := hb.decode hr hx hy h₀ hv
  rw [sub_zero] at he
  refine ⟨he.1, he.2, ?_⟩
  exact not_repetitive_of_finite_labelOccurrences hb.finite ⟨v, hv⟩
    (hb.occurrences_subsingleton hr hy j).finite

-- A hit is unique at the given radius and recurs with bounded gaps
-- in every eligible chart at every larger radius.
theorem unique_then_dense (hr : R < r) :
    ∃ M : Set (Set Label), M.Finite ∧
      (∀ x, T x ≤ r → ∀ i, ¬ IsRepetitive (sample x i r) ↔
        ∃ A ∈ M, ∃! t, t ∈ labelOccurrences A (sample x i r)) ∧
      ∀ s > r, ∀ y, T y ≤ s → ∀ j, ∀ A ∈ M,
        RelativelyDense (labelOccurrences A (sample y j s)) := by
  obtain ⟨M, hf, hm, test⟩ := exists_orbitMarker_menu hr
  refine ⟨M, hf, fun x hx i ↦ ?_, fun s hs y hy j A h ↦ ?_⟩
  · rw [test x hx i]
    constructor
    · rintro ⟨A, h, t, ht⟩
      exact ⟨A, h, t, ht, fun _ hu ↦ (hm A h).occurrences_subsingleton hr hx i hu ht⟩
    · rintro ⟨A, h, t, ht, -⟩
      exact ⟨A, h, t, ht⟩
  · exact relativelyDense_labelOccurrences (hr.trans hs) hy j (hm A h).finite
      (hm A h).weight_zero (hm A h).minimum.1 hs

-- A triangle is already a marker at a different radius, where no pair
-- can serve. The dictionary bound is allowed to depend on the radius.
theorem triangle_control :
    OrbitMarker StarTriangle.radius StarTriangle.triangle ∧
    ∀ A, OrbitMarker StarTriangle.radius A → 3 ≤ A.ncard := by
  open StarTriangle in
    exact ⟨⟨triangle_finite, ⟨0, by simp [triangle]⟩, triangle_weights, triangle_minimum,
      ⟨seed, (placement_iff _).mpr rfl, fun p hp ↦ (placement_iff p).mp hp⟩⟩,
      fun A h ↦ least_size.2 ⟨A, h.finite, rfl, h.weight_zero, h.minimum⟩⟩

-- A family of algebraic radii excluded by the second embedding.
theorem golden_fraction (k n : ℕ) (hn : 2 ≤ n) : ¬ Exceptional (φ ^ k / n) := by
  have h : ∃ a : Label, ‖proj a‖ = (φ - 1) ^ k ∧ ‖internal a‖ = φ ^ k := by
    induction k with
    | zero => exact ⟨basis 0, by simp, by simp [internal_basis]⟩
    | succ k ih =>
      obtain ⟨a, hp, hi⟩ := ih
      exact ⟨goldenStep a, by rw [norm_proj_goldenStep, hp, pow_succ'],
        by rw [norm_internal_goldenStep, hi, pow_succ']⟩
  obtain ⟨a, hp, hi⟩ := h
  obtain ⟨b, -, hb, hb'⟩ := Walls.StarMeter.exchange a
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have he : ‖proj b‖ = n * (φ ^ k / n) := by rw [hb, hi, mul_div_cancel₀ _ hn₀.ne']
  intro hx
  have hle := hx.one_le_mul (conjugateRadius_of_label (by omega) he)
  rw [hb', Complex.norm_conj, hp, div_mul_div_comm, ← mul_pow,
    show φ * (φ - 1) = 1 by linear_combination Real.goldenRatio_sq, one_pow,
    le_div_iff₀ (by positivity)] at hle
  nlinarith

-- Algebraic radii in the rotation field where all eligible charts repeat
-- meet every open interval above criticality.
theorem golden_fraction_between {a b : ℝ} (ha : R ≤ a) (hab : a < b) :
    ∃ r ∈ Ioo a b, (r : ℂ) ∈ cyclotomicField 5 ∧ IsAlgebraic ℚ r ∧
      (∃ k n : ℕ, 2 ≤ n ∧ r = φ ^ k / n) ∧
      ∀ x, T x ≤ r → ∀ i, IsRepetitive (sample x i r) := by
  have ha₀ := (zero_lt_one.trans_le (one_le_criticalRadius five_radii)).trans_le ha
  have hb := ha₀.trans hab
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max b (a * b / (b - a))) Real.one_lt_goldenRatio
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hk
  let n := ⌊φ ^ k / b⌋₊ + 1
  have h : 1 ≤ φ ^ k / b := (le_div_iff₀ hb).mpr (by simpa using h₁.le)
  have hn : 2 ≤ n := Nat.succ_le_succ (Nat.le_floor (by simpa using h))
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : φ ^ k / n < b := by
    rw [div_lt_iff₀ hn₀, mul_comm, ← div_lt_iff₀ hb]
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (φ ^ k / b)
  have hl : a < φ ^ k / n := by
    have he : (n : ℝ) ≤ φ ^ k / b + 1 := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (zero_le_one.trans h)) _
    have hgap : φ ^ k / b + 1 < φ ^ k / a := by
      rw [div_lt_iff₀ (sub_pos.mpr hab)] at h₂
      field_simp
      nlinarith
    rw [lt_div_iff₀ hn₀, mul_comm]
    exact (lt_div_iff₀ ha₀).mp (he.trans_lt hgap)
  have hζ : zeta ∈ cyclotomicField 5 := by
    simpa [dir] using Exterior.proj_mem_cyclotomicField (basis 1)
  have hφ : (φ : ℂ) ∈ cyclotomicField 5 := by
    rw [← neg_mem_iff, ← zeta_sq_add_zeta_cube]
    exact add_mem (pow_mem hζ _) (pow_mem hζ _)
  have hK : ((φ ^ k / n : ℝ) : ℂ) ∈ cyclotomicField 5 := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    exact (cyclotomicField 5).div_mem (pow_mem hφ _) (natCast_mem _ _)
  have hA : IsAlgebraic ℚ (φ ^ k / n) :=
    (isAlgebraic_algHom_iff Complex.ofRealHom.toRatAlgHom Complex.ofReal_injective).mp
      (isAlgebraic_of_mem_cyclotomicField hK)
  refine ⟨_, ⟨hl, hu⟩, hK, hA, ⟨k, n, hn, rfl⟩, fun x hx i ↦ ?_⟩
  exact by_contra fun hi ↦ golden_fraction k n hn ⟨ha.trans_lt hl, x, hx, i, hi⟩

-- At four every chart, including all five tags, has the same two-site test.
theorem pair_test (hx : T x ≤ 4) (i : Fin 5) :
    (∃ t, t ∈ sample x i 4 ∧ t - internal cosetOffset ∈ sample x i 4) ↔
      O 4 4 x = O 4 4 5 :=
  (Four.not_repetitive_iff_pair hx).symm.trans (Four.not_repetitive_iff_orbit hx i)

-- Strictly eligible seeds can still fail in every chart.
theorem strict_seed_failure :
    ∃ x : ℂ, T x < 4 ∧ ∀ i, ¬ IsRepetitive (sample x i 4) := by
  obtain ⟨x, hx, hi, -⟩ := strict_component critical_lt_four threshold_five.le
  have ht := (Walls.FiniteCut.infinite_strictOrbit_five_iff critical_lt_four).mp hi
  exact ⟨x, ht, fun i ↦ (Four.not_repetitive_iff_orbit ht.le i).mpr (orbit_eq_of_mem hx)⟩

-- A chart recentered at three is repetitive. Its orbit differs from the
-- exceptional orbit, so every other chart of that same seed repeats too.
theorem three_control : T 3 ≤ 4 ∧ O 4 4 3 ≠ O 4 4 5 ∧ ∀ i, IsRepetitive (sample 3 i 4) := by
  have ht : T 3 ≤ 4 := by
    change (3 : ℂ) ∈ closedSublevel 4
    have hs : Supercritical.necklaceRadius 5 ≤ 4 := by
      rw [Supercritical.necklaceRadius_five]
      have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩
      linarith
    rw [(closedSublevel_eq_closedUnion_iff critical_lt_four.le).mpr hs]
    right
    rw [rightDisk, Metric.mem_closedBall, dist_eq_norm, rightCenter,
      show (3 : ℂ) - 1 = 2 by norm_num]
    norm_num
  have he : O 4 4 3 ≠ O 4 4 5 := fun h ↦ (Four.not_repetitive_iff_orbit ht 0).mpr h
    ((repetitive_iff_joint critical_lt_four ht 0).mpr
      (Four.joint_of_three (a := 0) (map_zero _) (Or.inl (by simp))))
  exact ⟨ht, he, fun i ↦ by_contra fun h ↦ he ((Four.not_repetitive_iff_orbit ht i).mp h)⟩

#print axioms ConjugateRadius.norm
#print axioms conjugateRadius_of_label
#print axioms conjugateRadius_natCast
#print axioms ConjugateRadius.chord
#print axioms finite_contactOffsets
#print axioms finite_minimizers
#print axioms minimizing_offset
#print axioms Exceptional.exists_conjugateRadius
#print axioms Exceptional.one_le_mul
#print axioms translates_shift
#print axioms exceptionalClasses_subset
#print axioms finite_exceptionalClasses
#print axioms finite_exceptionalOrbits
#print axioms exists_orbitMarker
#print axioms OrbitMarker.decode
#print axioms OrbitMarker.occurrences_subsingleton
#print axioms exists_orbitMarker_menu
#print axioms bounded_unique_pattern
#print axioms Four.contact_direction
#print axioms Four.radius_two
#print axioms Four.joint_of_three
#print axioms Four.not_repetitive_iff_tip
#print axioms Four.not_repetitive_iff_pair
#print axioms Four.not_repetitive_iff_orbit
#print axioms Four.exceptionalOrbits_eq
#print axioms Four.exceptionalClasses_eq
#print axioms finite_physical
#print axioms single_hit
#print axioms unique_then_dense
#print axioms triangle_control
#print axioms golden_fraction
#print axioms golden_fraction_between
#print axioms pair_test
#print axioms strict_seed_failure
#print axioms three_control

end TDCSG.StarExceptionalOrbitReview
