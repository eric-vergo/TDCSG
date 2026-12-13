/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk

import TDCSG.CriticalRadius.SevenUpper

/-!
# Integer lower bounds for squared norms of order-seven offsets

The six nonconstant powers of the seventh root form three classes of pairwise inner
products between distinct powers, indexed by exponent differences up to sign.
Rational bounds on these three values give an integer-scaled lower bound for a squared norm.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Real

namespace TDCSG.Seven

open Complex CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)

/-- A lower bound on the squared norm of the offset with coefficients `z`, scaled by
`10000`. Products with the same cosine are grouped before applying its interval bounds. -/
def sevenOffsetNormSqLower (z : Fin 6 → ℤ) : ℤ :=
  10000 * squaredCoefficients z +
    2 * (min (6234 * adjacentProducts z) (6235 * adjacentProducts z) +
      min (-2226 * secondProducts z) (-2225 * secondProducts z) +
      min (-9010 * thirdProducts z) (-9009 * thirdProducts z))
where
  squaredCoefficients (z : Fin 6 → ℤ) : ℤ :=
    z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4 + z 5 * z 5
  adjacentProducts (z : Fin 6 → ℤ) : ℤ :=
    z 0 * z 1 + z 1 * z 2 + z 2 * z 3 + z 3 * z 4 + z 4 * z 5
  secondProducts (z : Fin 6 → ℤ) : ℤ :=
    z 0 * z 2 + z 1 * z 3 + z 2 * z 4 + z 3 * z 5 + z 0 * z 5
  thirdProducts (z : Fin 6 → ℤ) : ℤ :=
    z 0 * z 3 + z 1 * z 4 + z 2 * z 5 + z 0 * z 4 + z 1 * z 5

private theorem re_zeta_sq : (ζ ^ 2).re = (θ ^ 2 - 2) / 2 := by
  have h := Complex.sq_norm_sub_sq_re ζ
  rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv, Coeffs.zeta_re] at h
  rw [pow_two, mul_re, Coeffs.zeta_re]
  linear_combination h

private theorem re_zeta_cube : (ζ ^ 3).re = (1 - θ - θ ^ 2) / 2 := by
  have h := Complex.sq_norm_sub_sq_re ζ
  rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv] at h
  have h₃ : (ζ ^ 3).re = 4 * (ζ).re ^ 3 - 3 * (ζ).re := by
    rw [show ζ ^ 3 = (ζ * ζ) * ζ by ring, mul_re, mul_re, mul_im]
    linear_combination 3 * (ζ).re * h
  rw [h₃, Coeffs.zeta_re]
  linear_combination (1 / 2 : ℝ) * theta_polynomial

private theorem re_zeta_bounds :
    (6234 ≤ 10000 * (ζ).re ∧ 10000 * (ζ).re ≤ 6235) ∧
      (-2226 ≤ 10000 * (ζ ^ 2).re ∧ 10000 * (ζ ^ 2).re ≤ -2225) ∧
      (-9010 ≤ 10000 * (ζ ^ 3).re ∧ 10000 * (ζ ^ 3).re ≤ -9009) := by
  obtain ⟨hlo, hhi⟩ := Coeffs.theta_bounds
  have hθ : 0 ≤ θ := by linarith only [hlo]
  have hsqlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.246979603717467) hlo.le 2
  have hsqhi := pow_le_pow_left₀ hθ hhi.le 2
  rw [Coeffs.zeta_re, re_zeta_sq, re_zeta_cube]
  exact ⟨⟨by linarith only [hlo], by linarith only [hhi]⟩,
    ⟨by linarith only [hsqlo], by linarith only [hsqhi]⟩,
    ⟨by linarith only [hhi, hsqhi], by linarith only [hlo, hsqlo]⟩⟩

private theorem norm_sq_zsmul_sum {ι : Type*} [Fintype ι] (z : ι → ℤ) (w : ι → ℂ) :
    ‖∑ i, z i • w i‖ ^ 2 = ∑ i, ∑ j, (z i : ℝ) * (z j : ℝ) * (w i * conj (w j)).re := by
  calc
    ‖∑ i, z i • w i‖ ^ 2 = ((∑ i, z i • w i) * conj (∑ i, z i • w i)).re := by
      rw [mul_conj, ofReal_re, Complex.sq_norm]
    _ = _ := by
      rw [map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [zsmul_eq_mul, map_mul, map_intCast]
      rw [show (z i : ℂ) * w i * ((z j : ℂ) * conj (w j)) =
        ((z i : ℂ) * (z j : ℂ)) * (w i * conj (w j)) by ring]
      simp [mul_re, mul_im]

private theorem re_zeta_pair (i j : ℕ) :
    (ζ ^ i * conj (ζ ^ j)).re = (ζ ^ ((i + 6 * j) % 7)).re := by
  rw [map_pow, Coeffs.conj_zeta, ← pow_mul, ← pow_add,
    pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide))]

private theorem re_zeta_conj_pow (j : ℕ) : (ζ ^ ((6 * j) % 7)).re = (ζ ^ j).re := by
  rw [← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)),
    pow_mul, ← Coeffs.conj_zeta, ← map_pow, conj_re]

private theorem norm_sq_offset (z : Fin 6 → ℤ) :
    ‖∑ j : Fin 6, z j • ζ ^ ((j : ℕ) + 1)‖ ^ 2 =
      (sevenOffsetNormSqLower.squaredCoefficients z : ℝ) +
        2 * ((sevenOffsetNormSqLower.adjacentProducts z : ℝ) * (ζ).re +
          (sevenOffsetNormSqLower.secondProducts z : ℝ) * (ζ ^ 2).re +
          (sevenOffsetNormSqLower.thirdProducts z : ℝ) * (ζ ^ 3).re) := by
  have h₄ : (ζ ^ 4).re = (ζ ^ 3).re := re_zeta_conj_pow 3
  have h₅ : (ζ ^ 5).re = (ζ ^ 2).re := re_zeta_conj_pow 2
  have h₆ : (ζ ^ 6).re = (ζ).re := by simpa only [pow_one] using re_zeta_conj_pow 1
  rw [norm_sq_zsmul_sum z (fun j : Fin 6 ↦ ζ ^ ((j : ℕ) + 1))]
  simp only [re_zeta_pair, Fin.sum_univ_six,
    sevenOffsetNormSqLower.squaredCoefficients, sevenOffsetNormSqLower.adjacentProducts,
    sevenOffsetNormSqLower.secondProducts, sevenOffsetNormSqLower.thirdProducts,
    Int.cast_add, Int.cast_mul]
  norm_num [h₄, h₅, h₆]
  ring

private theorem min_mul_le_scaled_mul {x l u : ℝ} (hl : l ≤ 10000 * x)
    (hu : 10000 * x ≤ u) (m : ℝ) : min (l * m) (u * m) ≤ 10000 * (m * x) := by
  rcases le_total 0 m with hm | hm
  · calc
      min (l * m) (u * m) ≤ l * m := min_le_left _ _
      _ ≤ (10000 * x) * m := mul_le_mul_of_nonneg_right hl hm
      _ = _ := by ring
  · calc
      min (l * m) (u * m) ≤ u * m := min_le_right _ _
      _ ≤ (10000 * x) * m := mul_le_mul_of_nonpos_right hu hm
      _ = _ := by ring

/-- Dividing the integer estimate by `10000` gives a lower bound for the squared norm
of the offset in the six nonconstant seventh-root powers. -/
theorem sevenOffsetNormSqLower_sound (z : Fin 6 → ℤ) :
    ((sevenOffsetNormSqLower z : ℝ) / 10000) ≤ ‖∑ j : Fin 6, z j • ζ ^ ((j : ℕ) + 1)‖ ^ 2 := by
  obtain ⟨⟨h₁l, h₁u⟩, ⟨h₂l, h₂u⟩, ⟨h₃l, h₃u⟩⟩ := re_zeta_bounds
  have h₁ := min_mul_le_scaled_mul h₁l h₁u (sevenOffsetNormSqLower.adjacentProducts z)
  have h₂ := min_mul_le_scaled_mul h₂l h₂u (sevenOffsetNormSqLower.secondProducts z)
  have h₃ := min_mul_le_scaled_mul h₃l h₃u (sevenOffsetNormSqLower.thirdProducts z)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).2
  rw [norm_sq_offset]
  push_cast [sevenOffsetNormSqLower]
  linarith only [h₁, h₂, h₃]

end TDCSG.Seven

end
