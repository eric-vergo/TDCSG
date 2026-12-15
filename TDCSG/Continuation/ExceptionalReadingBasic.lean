/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FullTrace
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Exceptional real geometric weights

Cross-multiplying the two period formulas gives a polynomial over the real algebraic
numbers of degree strictly below the sum of the levels. Half weight tests that it is nonzero.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.ExceptionalReading

open ComplexConjugate Finset Polynomial RealThermal.Half ThermalCover

variable {N M : ℕ} {r : ℝ}

/-- Real part of the ordinary generating function, starting with the term of index one. -/
def reading (χ : DirichletCharacter ℂ N) (r : ℝ) : ℝ :=
  (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (r : ℂ) ^ (i + 1)).re

/-- Interior ties between two rows. -/
def ties (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) : Set ℝ :=
  {r | r ∈ Set.Ioo (0 : ℝ) 1 ∧ reading χ r = reading ψ r}

/-- Distinct rows even after one global choice of conjugation. -/
def Inequivalent (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) : Prop :=
  ¬ ((∀ i : ℕ, χ i = ψ i) ∨ ∀ i : ℕ, χ i = conj (ψ i))

variable [NeZero N] [NeZero M] (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)

theorem reading_eq (hr : r ∈ Set.Ioo (0 : ℝ) 1) : reading χ r = (kernel χ r).re := by
  have hn : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  rw [reading, (hasSum_kernel χ hn).tsum_eq]

theorem period (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r * ∑ i ∈ range N, (χ (↑(i + 1 : ℕ))).re * r ^ i = (1 - r ^ N) * reading χ r := by
  have hn : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have he := congrArg Complex.re (RationalRow.period_kernel χ (dvd_refl N) hn)
  rw [reading_eq χ hr]
  simpa only [RationalRow.block, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Complex.re_sum] using he


/-- Each real digit lies in the field of real algebraic numbers. -/
def entry (i : ℕ) : algebraicClosure ℚ ℝ := by
  refine ⟨(χ i).re, mem_algebraicClosure_iff.mpr ?_⟩
  obtain ⟨K, _, h, _⟩ := ReadingNorm.exists_digit_field χ χ
  let z : K := ⟨_, h i⟩
  apply IsIntegral.isAlgebraic
  apply IsIntegral.tower_bot_of_field (B := ℂ)
  exact (IsIntegral.of_finite ℚ z).map K.val

/-- Period numerator with the common initial factor removed. -/
def numerator : (algebraicClosure ℚ ℝ)[X] :=
  ∑ i ∈ range N, C (entry χ (i + 1)) * X ^ i

private theorem eval_numerator (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r * aeval r (numerator χ) = (1 - r ^ N) * reading χ r := by
  rw [← period χ hr, numerator, map_sum]
  simp only [map_mul, map_pow, aeval_C, aeval_X]
  rfl

private theorem degree_numerator : (numerator χ).natDegree ≤ N - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.le_sub_one_of_lt (mem_range.mp hi)

/-- A single polynomial whose interior real roots are exactly the ties. -/
def comparison : (algebraicClosure ℚ ℝ)[X] :=
  numerator χ * (1 - X ^ M) - numerator ψ * (1 - X ^ N)

theorem degree_comparison : (comparison χ ψ).natDegree < N + M := by
  have hd (n : ℕ) : (1 - X ^ n : (algebraicClosure ℚ ℝ)[X]).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    simp
  have hn := NeZero.pos N
  have hm := NeZero.pos M
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (degree_numerator χ) (hd M))) (by omega)
  · exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (degree_numerator ψ) (hd N))) (by omega)

theorem comparison_eq_zero (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    aeval r (comparison χ ψ) = 0 ↔ reading χ r = reading ψ r := by
  have he : r * aeval r (comparison χ ψ) =
      ((1 - r ^ N) * (1 - r ^ M)) * (reading χ r - reading ψ r) := by
    simp only [comparison, map_sub, map_mul, map_one, map_pow, aeval_X]
    linear_combination (1 - r ^ M) * eval_numerator χ hr - (1 - r ^ N) * eval_numerator ψ hr
  have hn := sub_ne_zero.mpr (pow_lt_one₀ hr.1.le hr.2 (NeZero.ne N)).ne'
  have hm := sub_ne_zero.mpr (pow_lt_one₀ hr.1.le hr.2 (NeZero.ne M)).ne'
  rw [← mul_eq_zero_iff_left hr.1.ne', he, mul_eq_zero_iff_left (mul_ne_zero hn hm),
    sub_eq_zero]

variable {χ ψ}

theorem no_rational (h : Inequivalent χ ψ) {q : ℚ} : (q : ℝ) ∉ ties χ ψ := by
  rintro ⟨⟨h₀, h₁⟩, he⟩
  apply h
  apply (FullTrace.rational_series_eq_iff χ ψ (Rat.cast_pos.mp h₀) (by exact_mod_cast h₁)).mp
  simpa only [reading, Complex.ofReal_ratCast] using he

theorem comparison_ne_zero (h : Inequivalent χ ψ) : comparison χ ψ ≠ 0 := by
  intro he
  apply no_rational h (q := 1 / 2)
  have hr : ((1 / 2 : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  exact ⟨hr, (comparison_eq_zero χ ψ hr).mp (by rw [he, map_zero])⟩

/-- Every exceptional argument for inequivalent rows is an algebraic irrational. -/
theorem algebraic_irrational (h : Inequivalent χ ψ) (hr : r ∈ ties χ ψ) :
    IsAlgebraic ℚ r ∧ Irrational r := by
  have ha : IsAlgebraic (algebraicClosure ℚ ℝ) r :=
    ⟨_, comparison_ne_zero h, (comparison_eq_zero χ ψ hr.1).mpr hr.2⟩
  refine ⟨ha.restrictScalars ℚ, ?_⟩
  rintro ⟨q, rfl⟩
  exact no_rational h hr

/-- The bound counts distinct weights. It uses the two periods separately. -/
theorem finite_ties (h : Inequivalent χ ψ) :
    (ties χ ψ).Finite ∧ (ties χ ψ).ncard < N + M := by
  classical
  let f := algebraMap (algebraicClosure ℚ ℝ) ℝ
  let p := (comparison χ ψ).map f
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr (comparison_ne_zero h)
  have hs : ties χ ψ ⊆ (p.roots.toFinset : Set ℝ) := by
    intro r hr
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_map_algebraMap]
    exact (comparison_eq_zero χ ψ hr.1).mpr hr.2
  refine ⟨p.roots.toFinset.finite_toSet.subset hs, lt_of_le_of_lt (Set.ncard_le_ncard hs) ?_⟩
  rw [Set.ncard_coe_finset]
  exact lt_of_le_of_lt (p.roots.toFinset_card_le.trans (card_roots' p))
    (lt_of_le_of_lt natDegree_map_le (degree_comparison χ ψ))

end TDCSG.Continuation.ExceptionalReading
