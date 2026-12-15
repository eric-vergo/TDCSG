/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# A coefficient certificate for the principal readings at levels 105 and 22

For the principal level $n$, the period numerator $A_n$ omits the common factor $r$.
The difference of readings vanishes when $P = A_{105}(1-X^{22})-A_{22}(1-X^{105})$
does. The substitution $X=1/(1+t)$ maps the open weight interval to positive $t$.
The signs after multiplication by $(1+t)^{124}$ give a Descartes bound of two.
-/

namespace PrimeReadingsReview

open Finset Polynomial TDCSG.Continuation.ExceptionalReading

/-- Coefficient of the period numerator for a principal row. -/
def periodCoeff (n i : ℕ) : ℤ :=
  if i < n ∧ (i + 1).Coprime n then 1 else 0

/-- Coefficient of the principal comparison with denominators cleared. -/
def comparisonCoeff (i : ℕ) : ℤ :=
  periodCoeff 105 i - (if 22 ≤ i then periodCoeff 105 (i - 22) else 0) -
    periodCoeff 22 i + (if 105 ≤ i then periodCoeff 22 (i - 105) else 0)

/-- The degree-126 and degree-125 terms cancel. The degree-124 term remains. -/
theorem comparison_leading :
    comparisonCoeff 126 = 0 ∧ comparisonCoeff 125 = 0 ∧ comparisonCoeff 124 = -1 := by
  decide

/-- Coefficient of $t^j$ in the transformed comparison. -/
def transformedCoeff (j : ℕ) : ℤ :=
  ((List.range 125).map fun i ↦ comparisonCoeff i * (Nat.fast_choose (124 - i) j : ℤ)).sum

/-- The ascending coefficient signs are zero, three positives, eleven negatives,
109 positives, and zero. -/
theorem transformed_signs :
    (List.range 125).map (fun j ↦ SignType.sign (transformedCoeff j)) =
      [0] ++ List.replicate 3 1 ++ List.replicate 11 (-1) ++ List.replicate 109 1 ++ [0] := by
  decide +kernel

/-- Numerator evaluation over the rationals, for checking bracket signs. -/
def comparisonValue (r : ℚ) : ℚ :=
  ((List.range 125).map fun i ↦ (comparisonCoeff i : ℚ) * r ^ i).sum

/-- The first bracket also closes at 0.89. The original bracket ends at 0.90. -/
theorem comparison_signs :
    0 < comparisonValue (88 / 100) ∧ comparisonValue (89 / 100) < 0 ∧
      comparisonValue (90 / 100) < 0 ∧ comparisonValue (97 / 100) < 0 ∧
      0 < comparisonValue (98 / 100) := by
  decide +kernel

noncomputable section

set_option maxRecDepth 1024

/-- The finite comparison in the weight variable. -/
def comparisonPolynomial : ℝ[X] :=
  ∑ i ∈ range 125, C (comparisonCoeff i : ℝ) * X ^ i

/-- The reciprocal substitution clears powers of its denominator term by term. -/
def transformedPolynomial : ℝ[X] :=
  ∑ i ∈ range 125, C (comparisonCoeff i : ℝ) * (1 + X) ^ (124 - i)

private theorem range_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem transformedPolynomial_coeff (j : ℕ) :
    transformedPolynomial.coeff j = (transformedCoeff j : ℝ) := by
  rw [transformedCoeff, range_sum, Int.cast_sum]
  simp only [transformedPolynomial, finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow,
    Nat.choose_eq_descFactorial_div_factorial, Nat.fast_choose, Int.cast_mul, Int.cast_natCast]

theorem transformedPolynomial_eval {t : ℝ} (ht : 0 < t) :
    transformedPolynomial.eval t = (1 + t) ^ 124 * comparisonPolynomial.eval (1 / (1 + t)) := by
  simp only [transformedPolynomial, comparisonPolynomial, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_add, eval_one, eval_X, mul_sum, one_div]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ 124 := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht' : 1 + t ≠ 0 := by positivity
  have hp : (1 + t) ^ 124 = (1 + t) ^ (124 - i) * (1 + t) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [hp, inv_pow, mul_left_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht'), mul_one]

private theorem comparisonCoeff_zero {i : ℕ} (hi : 124 < i) : comparisonCoeff i = 0 := by
  rcases eq_or_ne i 125 with rfl | h₁
  · exact comparison_leading.2.1
  rcases eq_or_ne i 126 with rfl | h₂
  · exact comparison_leading.1
  have h₃ : 127 ≤ i := by omega
  have h₄ : 105 ≤ i - 22 := by omega
  have h₅ : 22 ≤ i - 105 := by omega
  simp [comparisonCoeff, periodCoeff, show 105 ≤ i by omega, show 22 ≤ i by omega,
    show ¬ i < 105 by omega, show ¬ i < 22 by omega, not_lt.mpr h₄, not_lt.mpr h₅]

private def periodNumerator (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range n, C (periodCoeff n i : ℝ) * X ^ i

private theorem periodNumerator_coeff (n i : ℕ) :
    (periodNumerator n).coeff i = (periodCoeff n i : ℝ) := by
  simp only [periodNumerator, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hi : i < n
  · rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp [hi]
  · rw [sum_eq_zero]
    · simp [periodCoeff, hi]
    · intro j hj
      have hj' : i ≠ j := fun h ↦ hi (h ▸ mem_range.mp hj)
      simp [hj']

private theorem comparisonPolynomial_eq :
    comparisonPolynomial = periodNumerator 105 * (1 - X ^ 22) -
      periodNumerator 22 * (1 - X ^ 105) := by
  ext i
  rw [mul_sub, mul_sub, mul_one, mul_one]
  simp only [coeff_sub, coeff_mul_X_pow', periodNumerator_coeff]
  have hr :
      (periodCoeff 105 i : ℝ) - (if 22 ≤ i then (periodCoeff 105 (i - 22) : ℝ) else 0) -
        ((periodCoeff 22 i : ℝ) -
          (if 105 ≤ i then (periodCoeff 22 (i - 105) : ℝ) else 0)) =
        (comparisonCoeff i : ℝ) := by
    simp only [comparisonCoeff, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_zero]
    ring
  rw [hr]
  simp only [comparisonPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hi : i < 125
  · rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp [hi]
  · rw [comparisonCoeff_zero (by omega), Int.cast_zero]
    apply sum_eq_zero
    intro j hj
    have hj' : i ≠ j := fun h ↦ hi (h ▸ mem_range.mp hj)
    simp [hj']

private theorem periodCoeff_eq_character (n i : ℕ) (hi : i < n) :
    (periodCoeff n i : ℝ) = ((1 : DirichletCharacter ℂ n) (↑(i + 1 : ℕ))).re := by
  have h := ZMod.isUnit_iff_coprime (i + 1) n
  unfold periodCoeff
  by_cases hc : (i + 1).Coprime n
  · rw [ite_eq_left ⟨hi, hc⟩, Int.cast_one, MulChar.one_apply (h.mpr hc), Complex.one_re]
  · rw [ite_eq_right (fun h ↦ hc h.2), Int.cast_zero,
      (1 : DirichletCharacter ℂ n).map_nonunit (mt h.mp hc), Complex.zero_re]

private theorem eval_periodNumerator {n : ℕ} [NeZero n] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r * (periodNumerator n).eval r = (1 - r ^ n) * principal n r := by
  simp only [periodNumerator, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [principal, ← period (1 : DirichletCharacter ℂ n) hr]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [periodCoeff_eq_character n i (mem_range.mp hi)]

theorem comparisonPolynomial_eval_mul {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r * comparisonPolynomial.eval r =
      ((1 - r ^ 105) * (1 - r ^ 22)) * (principal 105 r - principal 22 r) := by
  simp only [comparisonPolynomial_eq, eval_sub, eval_mul, eval_one, eval_pow, eval_X]
  linear_combination (1 - r ^ 22) * eval_periodNumerator (n := 105) hr -
    (1 - r ^ 105) * eval_periodNumerator (n := 22) hr

private theorem denominator_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (1 - r ^ 105) * (1 - r ^ 22) :=
  mul_pos (sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by decide)))
    (sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by decide)))

theorem comparisonPolynomial_eval_eq_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    comparisonPolynomial.eval r = 0 ↔ principal 105 r = principal 22 r := by
  rw [← mul_eq_zero_iff_left hr.1.ne', comparisonPolynomial_eval_mul hr,
    mul_eq_zero_iff_left (denominator_pos hr).ne', sub_eq_zero]

private theorem comparisonPolynomial_eval_ratCast (r : ℚ) :
    comparisonPolynomial.eval (r : ℝ) = (comparisonValue r : ℝ) := by
  rw [comparisonValue, range_sum]
  push_cast
  simp [comparisonPolynomial, eval_finsetSum]

private theorem reading_diff_sign {r : ℚ} (hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (0 < comparisonValue r → 0 < principal 105 r - principal 22 r) ∧
      (comparisonValue r < 0 → principal 105 r - principal 22 r < 0) := by
  have hp := (denominator_pos hr).le
  refine ⟨fun h ↦ pos_of_mul_pos_right ?_ hp, fun h ↦ neg_of_mul_neg_right ?_ hp⟩
  · rw [← comparisonPolynomial_eval_mul hr, comparisonPolynomial_eval_ratCast]
    exact mul_pos hr.1 (Rat.cast_pos.mpr h)
  · rw [← comparisonPolynomial_eval_mul hr, comparisonPolynomial_eval_ratCast]
    exact mul_neg_of_pos_of_neg hr.1 (by exact_mod_cast h)

private theorem transformedPolynomial_coeff_123 : transformedPolynomial.coeff 123 = 1 := by
  rw [transformedPolynomial_coeff, show transformedCoeff 123 = 1 by decide +kernel, Int.cast_one]

private theorem transformedPolynomial_ne_zero : transformedPolynomial ≠ 0 := by
  intro h
  simpa [h] using transformedPolynomial_coeff_123

theorem transformedPolynomial_signVariations : transformedPolynomial.signVariations = 2 := by
  have hd : transformedPolynomial.natDegree = 123 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_
      (transformedPolynomial_coeff_123.symm ▸ one_ne_zero)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [transformedPolynomial_coeff]
    rcases eq_or_ne j 124 with rfl | hj'
    · rw [show transformedCoeff 124 = 0 by decide +kernel, Int.cast_zero]
    have hz : transformedCoeff j = 0 := by
      unfold transformedCoeff
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [Nat.fast_choose, ← Nat.choose_eq_descFactorial_div_factorial,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [hz, Int.cast_zero]
  rw [Polynomial.signVariations, coeffList_of_ne_zero transformedPolynomial_ne_zero, hd]
  have h : ((List.range (123 + 1)).reverse.map transformedPolynomial.coeff) =
      ((List.range 124).reverse.map transformedCoeff).map (fun z : ℤ ↦ (z : ℝ)) := by
    rw [List.map_map]
    congr 1
    exact funext transformedPolynomial_coeff
  rw [h, List.signVariations_map sign_intCast]
  decide +kernel

/-- At most two interior ties between the principal rows at levels 105 and 22. -/
theorem ties_at_most_two :
    let s := ties (1 : DirichletCharacter ℂ 105) (1 : DirichletCharacter ℂ 22)
    s.Finite ∧ s.ncard ≤ 2 := by
  classical
  intro s
  let f (r : ℝ) := 1 / r - 1
  let roots := transformedPolynomial.roots.filter (fun t ↦ 0 < t)
  have hmaps : Set.MapsTo f s (roots.toFinset : Set ℝ) := by
    intro r hr
    have hr' := hr.1
    have h : comparisonPolynomial.eval r = 0 :=
      (comparisonPolynomial_eval_eq_zero hr').mpr hr.2
    have hp : 0 < f r := sub_pos.mpr ((lt_div_iff₀ hr'.1).mpr (by simpa using hr'.2))
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_filter,
      mem_roots transformedPolynomial_ne_zero, IsRoot.def]
    refine ⟨?_, hp⟩
    rw [transformedPolynomial_eval hp, show 1 / (1 + f r) = r by
      simp only [f]
      ring_nf
      simp]
    rw [h, mul_zero]
  have hinj : Set.InjOn f s := by
    intro x _ y _ h
    simpa only [f, sub_left_inj, one_div, inv_inj] using h
  refine ⟨Set.Finite.of_injOn hmaps hinj roots.toFinset.finite_toSet, ?_⟩
  apply (Set.ncard_le_ncard_of_injOn f hmaps hinj roots.toFinset.finite_toSet).trans
  rw [Set.ncard_coe_finset]
  apply roots.toFinset_card_le.trans
  simpa only [roots, ← Multiset.countP_eq_card_filter, transformedPolynomial_signVariations]
    using transformedPolynomial.roots_countP_pos_le_signVariations

/-- Independent sign changes in the narrowed first bracket and the original second bracket. -/
theorem brackets :
    ∃ u ∈ Set.Ioo (88 / 100 : ℝ) (89 / 100), ∃ v ∈ Set.Ioo (97 / 100 : ℝ) (98 / 100),
      principal 105 u = principal 22 u ∧ principal 105 v = principal 22 v := by
  obtain ⟨h₁, h₂, _, h₃, h₄⟩ := comparison_signs
  have h₁' := (reading_diff_sign (by norm_num : ((88 / 100 : ℚ) : ℝ) ∈ Set.Ioo 0 1)).1 h₁
  have h₂' := (reading_diff_sign (by norm_num : ((89 / 100 : ℚ) : ℝ) ∈ Set.Ioo 0 1)).2 h₂
  have h₃' := (reading_diff_sign (by norm_num : ((97 / 100 : ℚ) : ℝ) ∈ Set.Ioo 0 1)).2 h₃
  have h₄' := (reading_diff_sign (by norm_num : ((98 / 100 : ℚ) : ℝ) ∈ Set.Ioo 0 1)).1 h₄
  push_cast at h₁' h₂' h₃' h₄'
  have hc {x y : ℝ} := crossing (x := x) (y := y) (n := 105) (m := 22) (by decide) (by decide)
  obtain ⟨u, hu, he⟩ := hc (by norm_num) (by norm_num) (by norm_num)
    (mul_neg_of_pos_of_neg h₁' h₂')
  obtain ⟨v, hv, hf⟩ := hc (by norm_num) (by norm_num) (by norm_num)
    (mul_neg_of_neg_of_pos h₃' h₄')
  exact ⟨u, hu, v, hv, he, hf⟩

/-- There are exactly two distinct interior ties between the two principal rows. -/
theorem ties_exactly_two :
    (ties (1 : DirichletCharacter ℂ 105) (1 : DirichletCharacter ℂ 22)).ncard = 2 := by
  obtain ⟨hf, hle⟩ := ties_at_most_two
  obtain ⟨u, hu, v, hv, heu, hev⟩ := brackets
  have huv : u < v := hu.2.trans ((by norm_num : (89 / 100 : ℝ) < 97 / 100).trans hv.1)
  have hu' : u ∈ ties (1 : DirichletCharacter ℂ 105) (1 : DirichletCharacter ℂ 22) :=
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, heu⟩
  have hv' : v ∈ ties (1 : DirichletCharacter ℂ 105) (1 : DirichletCharacter ℂ 22) :=
    ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hev⟩
  have hs := Set.ncard_le_ncard (Set.insert_subset hu' (Set.singleton_subset_iff.mpr hv')) hf
  rw [Set.ncard_pair huv.ne] at hs
  exact le_antisymm hle hs

#print axioms comparison_leading
#print axioms transformed_signs
#print axioms comparison_signs
#print axioms transformedPolynomial_coeff
#print axioms transformedPolynomial_eval
#print axioms comparisonPolynomial_eval_eq_zero
#print axioms ties_at_most_two
#print axioms ties_exactly_two

end

end PrimeReadingsReview
