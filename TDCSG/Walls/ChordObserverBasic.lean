/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumObserver
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Finite moments of the squared-distance histogram

All pair averages include the diagonal and both orientations. The second Chebyshev mode
measures radius variation and the second complex moment of a centered RMS-one configuration.
-/

@[expose] public section

namespace TDCSG.Walls.ChordObserver

open Finset Polynomial Polynomial.Chebyshev
open scoped BigOperators ComplexConjugate
open Continuation.MultiplicativeSpectrum (chordMode pairDistance reading)

noncomputable section

variable {N : ℕ}

/-- A centered configuration whose mean squared radius is one. -/
def Normalized (X : Fin N → ℂ) : Prop :=
  (𝔼 i, X i) = 0 ∧ (𝔼 i, Complex.normSq (X i)) = 1

/-- The complex power moment of the sites. -/
def siteMoment (X : Fin N → ℂ) (k : ℕ) : ℂ := 𝔼 i, X i ^ k

/-- The variance of the squared radius for an RMS-one configuration. -/
def radiusVariance (X : Fin N → ℂ) : ℝ := 𝔼 i, (Complex.normSq (X i) - 1) ^ 2

/-- The mean of the `k`th Chebyshev mode of the ordered squared distances. -/
def chordAverage (X : Fin N → ℂ) (k : ℕ) : ℝ :=
  𝔼 ij : Fin N × Fin N, (T ℝ k).eval (1 - pairDistance X ij / 2)

/-- The entries trace a rotated regular polygon in some order. -/
def Regular (X : Fin N → ℂ) : Prop :=
  ∃ (c ζ : ℂ) (e : Equiv.Perm (Fin N)), ‖c‖ = 1 ∧ IsPrimitiveRoot ζ N ∧
    ∀ i, X i = c * ζ ^ (e i).val

private theorem cast_chordMode (D : ℝ) (k : ℕ) :
    Complex.ofReal ((T ℝ k).eval (1 - D / 2)) = chordMode D k := by
  unfold chordMode
  rw [← Complex.ofRealHom_eq_coe, ← eval₂_at_apply, eval₂_eq_eval_map, map_T]
  simp [Complex.ofRealHom_eq_coe]

/-- The real mode average is also the unweighted reading of the finite spectrum. -/
theorem ofReal_chordAverage (X : Fin N → ℂ) (k : ℕ) :
    (chordAverage X k : ℂ) = reading X (fun _ ↦ 1) k := by
  unfold chordAverage reading
  push_cast
  simp [Fintype.expect_eq_sum_div_card, cast_chordMode, pow_two]

private theorem normSq_sub_complex (z w : ℂ) :
    (Complex.normSq (z - w) : ℂ) =
      Complex.normSq z + Complex.normSq w - (z * conj w + conj z * w) := by
  rw [← Complex.mul_conj, map_sub, ← Complex.mul_conj, ← Complex.mul_conj]
  ring

private theorem expect_conj (f : Fin N → ℂ) :
    (𝔼 i, conj (f i)) = conj (𝔼 i, f i) := by
  simp [Fintype.expect_eq_sum_div_card]

/-- The mean squared chord of a centered RMS-one configuration is two. -/
theorem expect_pairDistance [NeZero N] {X : Fin N → ℂ} (hX : Normalized X) :
    (𝔼 ij, pairDistance X ij) = 2 := by
  apply Complex.ofReal_injective
  have hr : (𝔼 i, (Complex.normSq (X i) : ℂ)) = 1 := by
    simpa using congrArg Complex.ofReal hX.2
  push_cast
  change (𝔼 ij, (pairDistance X ij : ℂ)) = 2
  simp_rw [pairDistance, dist_eq_norm, ← Complex.normSq_eq_norm_sq, normSq_sub_complex]
  rw [← univ_product_univ, expect_product]
  have hconst (c : ℂ) : (𝔼 _i : Fin N, c) = c := Fintype.expect_const c
  norm_num [expect_add_distrib, expect_sub_distrib, hconst, ← Fintype.expect_mul_expect,
    expect_conj, hX.1, hr]

/-- The constant mode is one on every nonempty configuration. -/
@[simp] theorem chordAverage_zero [NeZero N] (X : Fin N → ℂ) : chordAverage X 0 = 1 := by
  simp [chordAverage]

/-- The first mode vanishes after centering and RMS normalization. -/
theorem chordAverage_one [NeZero N] {X : Fin N → ℂ} (hX : Normalized X) :
    chordAverage X 1 = 0 := by
  simp [chordAverage, expect_sub_distrib, ← expect_div, expect_pairDistance hX, expect_const]

/-- The second mode is exactly the squared-radius variance plus the second-moment defect. -/
theorem chordAverage_two [NeZero N] {X : Fin N → ℂ} (hX : Normalized X) :
    chordAverage X 2 = radiusVariance X + Complex.normSq (siteMoment X 2) := by
  apply Complex.ofReal_injective
  let r : Fin N → ℂ := fun i ↦ Complex.normSq (X i)
  let s : Fin N → ℂ := fun i ↦ r i - 1
  have hr : (𝔼 i, r i) = 1 := by simpa [r] using congrArg Complex.ofReal hX.2
  have hs : (𝔼 i, s i) = 0 := by simp [s, expect_sub_distrib, hr, expect_const]
  have hv : (𝔼 i, s i ^ 2) = (radiusVariance X : ℂ) := by
    simp [s, r, radiusVariance]
  rw [← mul_right_inj' (two_ne_zero' ℂ)]
  unfold chordAverage
  push_cast
  change 2 * (𝔼 ij, Complex.ofReal ((T ℝ 2).eval (1 - pairDistance X ij / 2))) = _
  rw [mul_expect]
  have hp (i j : Fin N) :
      2 * Complex.ofReal ((T ℝ 2).eval (1 - pairDistance X (i, j) / 2)) =
      X i ^ 2 * (conj (X j)) ^ 2 + (conj (X i)) ^ 2 * X j ^ 2 +
      (2 * r i) * r j + (s i ^ 2 + s j ^ 2) + (2 * s i) * s j -
      (2 * (s i * X i)) * conj (X j) - (2 * (s i * conj (X i))) * X j -
      X i * (2 * (s j * conj (X j))) - conj (X i) * (2 * (s j * X j)) - 2 := by
    simp only [pairDistance, dist_eq_norm, ← Complex.normSq_eq_norm_sq, T_two, eval_sub,
      eval_mul, eval_ofNat, eval_pow, eval_X, eval_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_div,
      normSq_sub_complex, r, s]
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    ring
  rw [← univ_product_univ, expect_product]
  simp_rw [hp]
  have hconst (c : ℂ) : (𝔼 _i : Fin N, c) = c := Fintype.expect_const c
  simp only [expect_add_distrib, expect_sub_distrib, hconst, ← Fintype.expect_mul_expect]
  simp only [← map_pow, expect_conj, ← mul_expect, hr, mul_one, hv, hs, mul_zero, add_zero,
    hX.1, map_zero, sub_zero, zero_mul, siteMoment]
  rw [← Complex.mul_conj]
  ring

/-- The fourth distance moment records the fourth radial and second complex moments. -/
theorem expect_pairDistance_sq [NeZero N] {X : Fin N → ℂ} (hX : Normalized X) :
    (𝔼 ij, pairDistance X ij ^ 2) =
      2 * (𝔼 i, Complex.normSq (X i) ^ 2) + 4 + 2 * Complex.normSq (siteMoment X 2) := by
  have hmode (D : ℝ) : (T ℝ 2).eval (1 - D / 2) = 1 - 2 * D + D ^ 2 / 2 := by
    simp only [T_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
    ring
  have hd : chordAverage X 2 = (𝔼 ij, pairDistance X ij ^ 2) / 2 - 3 := by
    change (𝔼 ij, (T ℝ 2).eval (1 - pairDistance X ij / 2)) = _
    simp only [hmode, expect_add_distrib, expect_sub_distrib, ← mul_expect, ← expect_div,
      Fintype.expect_one, expect_pairDistance hX]
    ring
  have hr : radiusVariance X = (𝔼 i, Complex.normSq (X i) ^ 2) - 1 := by
    simp only [radiusVariance, sub_sq, expect_add_distrib, expect_sub_distrib, mul_one,
      ← mul_expect, hX.2, one_pow, Fintype.expect_one]
    ring
  linarith [chordAverage_two hX]

/-- The second mode of a normalized configuration is nonnegative. -/
theorem chordAverage_two_nonneg [NeZero N] {X : Fin N → ℂ} (hX : Normalized X) :
    0 ≤ chordAverage X 2 := by
  rw [chordAverage_two hX]
  exact add_nonneg (expect_nonneg fun i _ ↦ sq_nonneg _) (Complex.normSq_nonneg _)

/-- For unit radii, all distance modes are squared complex moments. -/
theorem chordAverage_of_unit [NeZero N] {X : Fin N → ℂ}
    (hX : ∀ i, ‖X i‖ = 1) (k : ℕ) : chordAverage X k = Complex.normSq (siteMoment X k) := by
  have hnorm (i : Fin N) : Complex.normSq (X i) = 1 := by
    simp [Complex.normSq_eq_norm_sq, hX]
  have hmul (i : Fin N) : X i * conj (X i) = 1 := by simp [Complex.mul_conj, hnorm]
  apply Complex.ofReal_injective
  rw [← mul_right_inj' (two_ne_zero' ℂ)]
  unfold chordAverage
  push_cast
  change 2 * (𝔼 ij, Complex.ofReal ((T ℝ k).eval (1 - pairDistance X ij / 2))) = _
  rw [mul_expect]
  have hp (i j : Fin N) :
      2 * chordMode (pairDistance X (i,j)) k =
        X i ^ k * (conj (X j)) ^ k + (conj (X i)) ^ k * X j ^ k := by
    have hprod : (X i * conj (X j)) * (conj (X i) * X j) = 1 := by
      rw [mul_mul_mul_comm, mul_comm (conj (X j)), hmul, hmul, one_mul]
    have he := eq_inv_of_mul_eq_one_right hprod
    have hd : X i * conj (X j) + (X i * conj (X j))⁻¹ = 2 - (pairDistance X (i, j) : ℂ) := by
      rw [← he]
      simp [pairDistance, dist_eq_norm, ← Complex.normSq_eq_norm_sq, normSq_sub_complex, hnorm]
      ring
    rw [Continuation.MultiplicativeSpectrum.two_mul_chordMode
      (left_ne_zero_of_mul (hprod ▸ one_ne_zero)) hd, ← he, mul_pow, mul_pow]
  rw [← univ_product_univ, expect_product]
  simp_rw [cast_chordMode, hp]
  simp only [expect_add_distrib, ← Fintype.expect_mul_expect, ← map_pow, expect_conj]
  rw [← Complex.mul_conj]
  unfold siteMoment
  ring

end

end TDCSG.Walls.ChordObserver
