/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation
import TDCSG.CriticalRadius.Five.Cyclotomic

open Complex TDCSG.Continuation TDCSG.Continuation.ThermalCover
open TDCSG.Continuation.RealThermal.Half.ReadingNorm
open TDCSG.Five
open scoped Polynomial

noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def exponentAt (i : ℕ) : ℕ :=
  match i with
  | 2 | 9 => 1
  | 4 | 7 => 2
  | 3 | 8 => 3
  | 5 | 6 => 4
  | _ => 0

private def exponent (a : ZMod 11) : ℕ := exponentAt a.val

private def weight (a : ZMod 11) : ℂ := if a = 0 then 0 else zeta ^ exponent a

private theorem multiply_exponents : ∀ a b : ZMod 11, a ≠ 0 → b ≠ 0 →
    (exponent a + exponent b) % 5 = exponent (a * b) := by
  decide +kernel

/-- The character taking the primitive fifth root at the unit `2`. -/
private def fifth : DirichletCharacter ℂ 11 where
  toFun := weight
  map_one' := by
    change zeta ^ 0 = 1
    exact pow_zero _
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, weight]
    by_cases hb : b = 0
    · simp [hb, weight]
    simp only [weight, ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb]
    rw [← pow_add, ← zeta_pow_mod (exponent a + exponent b), multiply_exponents a b ha hb]
  map_nonunit' a ha := by
    have h : a = 0 := by simpa [isUnit_iff_ne_zero] using ha
    simp [h, weight]

private theorem fifth_nat (i : ℕ) :
    fifth (i : ℕ) = if i % 11 = 0 then 0 else zeta ^ exponentAt (i % 11) := by
  change weight i = _
  simp only [weight, exponent, ZMod.val_natCast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

example : IsPrimitiveRoot (fifth 2) 5 := by
  change IsPrimitiveRoot (zeta ^ 1) 5
  simpa only [pow_one] using isPrimitiveRoot_zeta

private theorem period_eleven (χ : DirichletCharacter ℂ 11) :
    2047 * (kernel χ (1 / 2)).re =
      ∑ i ∈ Finset.range 11, (χ (i + 1 : ℕ)).re * (2 : ℝ) ^ (10 - i) := by
  have h := RationalRow.period_kernel (z := 1 / 2) χ (dvd_refl 11) (by norm_num)
  have hreal (n : ℕ) : (1 / 2 : ℂ) ^ n = ↑((1 / 2 : ℝ) ^ n) := by push_cast; rfl
  have hr := congrArg Complex.re h
  simp only [RationalRow.block, hreal,
    Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
    Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul,
    sub_zero, Complex.re_sum] at hr
  norm_num [Finset.sum_range_succ] at hr ⊢
  linarith only [hr]

private theorem fifth_gap :
    (kernel fifth (1 / 2)).re - (kernel (fifth ^ 2 : DirichletCharacter ℂ 11) (1 / 2)).re =
      102 * Real.sqrt 5 / 2047 := by
  have h := period_eleven fifth
  have h₂ := period_eleven (fifth ^ 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    MulChar.pow_apply' fifth (by decide : (2 : ℕ) ≠ 0), fifth_nat] at h h₂
  norm_num [exponentAt, ← pow_mul,
    zeta_pow_five, show zeta ^ 6 = zeta by simpa using (zeta_pow_mod 6).symm,
    show zeta ^ 8 = zeta ^ 3 by simpa using (zeta_pow_mod 8).symm,
    re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four] at h h₂
  rw [Real.goldenRatio] at h h₂
  linarith only [h, h₂]

private theorem fifth_degree :
    (minpoly ℚ (↑((kernel fifth (1 / 2)).re -
      (kernel (fifth ^ 2 : DirichletCharacter ℂ 11) (1 / 2)).re) : ℂ)).natDegree = 2 := by
  rw [fifth_gap]
  let q : ℚ := 102 / 2047
  let x : ℝ := 102 * Real.sqrt 5 / 2047
  change (minpoly ℚ (Complex.ofRealHom.toRatAlgHom x)).natDegree = 2
  rw [minpoly.algHom_eq Complex.ofRealHom.toRatAlgHom Complex.ofReal_injective]
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (5 * q ^ 2)
  have hx : x = (q : ℝ) * Real.sqrt 5 := by
    push_cast [x, q]
    ring
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have he : Polynomial.aeval x p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change x ^ 2 - ((5 * q ^ 2 : ℚ) : ℝ) = 0
    rw [hx, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    push_cast
    ring
  apply le_antisymm
  · exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x he) hp.ne_zero).trans_eq
      (Polynomial.natDegree_X_pow_sub_C _)
  · apply (minpoly.two_le_natDegree_iff (show IsIntegral ℚ x from ⟨p, hp, he⟩)).mpr
    rintro ⟨a, ha⟩
    change (a : ℝ) = x at ha
    apply Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    refine ⟨a / q, ?_⟩
    rw [Rat.cast_div, ha, hx, mul_comm]
    exact mul_div_cancel_right₀ _ (by norm_num [q])

example : 1 / (2047 : ℝ) ^ 2 ≤
    |(kernel fifth (1 / 2)).re -
      (kernel (fifth ^ 2 : DirichletCharacter ℂ 11) (1 / 2)).re| := by
  have hne : (kernel fifth (1 / 2)).re ≠
      (kernel (fifth ^ 2 : DirichletCharacter ℂ 11) (1 / 2)).re := by
    apply sub_ne_zero.mp
    rw [fifth_gap]
    positivity
  have h := reading_gap_minpoly fifth (fifth ^ 2) hne
  dsimp only at h
  rw [fifth_degree] at h
  simpa using h

open RealThermal.Half.Twelfth in
example :
    let r := (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
      (kernel (1 : DirichletCharacter ℂ 11) (1 / 2)).re
    (minpoly ℚ (r : ℂ)).natDegree = 1 ∧ |r| = 1 / 2047 := by
  dsimp only
  rw [prime_gap 11 (by decide)]
  refine ⟨minpoly.natDegree_eq_one_iff.mpr ⟨1 / 2047, ?_⟩, ?_⟩ <;> norm_num

#print axioms isIntegral_double_re
#print axioms period_numerator
#print axioms gap_of_dvd
#print axioms reading_gap
#print axioms exists_digit_field
#print axioms reading_gap_minpoly
#print axioms fifth_gap
#print axioms fifth_degree
