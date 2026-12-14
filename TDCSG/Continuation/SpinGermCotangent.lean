/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.SpinGerm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Finite cotangent form of the marked spin reading

The geometric sum at each site gives the cotangent identity at every nonintegral
complex time, including real times where a convergent thermal series is unavailable.
-/

@[expose] public section

open Filter Topology Finset ZMod Complex
open scoped Real ComplexConjugate

namespace TDCSG.Continuation.SpinGerm

open ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {ε : ℝ}

variable {t : ℂ} {a : ZMod N → ℂ}

/-- A finite geometric expression valid even at the removable points. -/
theorem site_geometric (ε : ℝ) (t : ℂ) (j : ZMod N) :
    (N : ℂ) * site ε t j = 1 - ε * exp (π * I * t) + ε * exp (π * I * t) *
      ∑ n ∈ range N, (stdAddChar (-j) * phase N t) ^ n := by
  let z := stdAddChar (-j) * phase N t
  let A := (ε : ℂ) * exp (π * I * t)
  have hk (k : ZMod N) : stdAddChar (-(k * j)) * mode ε t k =
      (if k = 0 then 1 - A else 0) + A * z ^ k.val := by
    by_cases h : k = 0
    · simp [h, mode]
    unfold z A
    rw [ite_eq_right h, zero_add, mode_eq ε _ h, mul_pow, phase_pow, natCast_zmod_val, mul_neg]
    ring
  have hs : ∑ n ∈ range N, z ^ n = ∑ k : ZMod N, z ^ k.val := by
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ z ^ n)]
    have hv (M : ℕ) [NeZero M] (k : Fin M) : ((finEquiv M).toEquiv k).val = k.val := by
      cases M with
      | zero => exact Fin.elim0 k
      | succ _ => rfl
    exact Fintype.sum_equiv (finEquiv N).toEquiv _ _ (fun k ↦ by rw [hv])
  rw [site, mul_div_cancel₀ _ (NeZero.ne (N : ℂ)), dft_apply, hs]
  simp only [smul_eq_mul, hk, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  rfl

private theorem exp_sine (w : ℂ) :
    exp (w * I) * (1 - exp (-2 * w * I)) = 2 * I * sin w := by
  rw [mul_sub, mul_one, ← exp_add, show w * I + -2 * w * I = -w * I by ring,
    exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  ring

private theorem cot_identity {w z : ℂ} (hz : z = exp (-2 * w * I)) (hne : z ≠ 1) :
    (cot w + I) * (1 - z) = 2 * I := by
  have he := exp_sine w
  rw [← hz] at he
  have hs : sin w ≠ 0 := by
    intro h
    exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.mpr hne.symm) (he.trans (by rw [h, mul_zero]))
  rw [cot, div_add' _ _ _ hs, mul_comm _ (sin w), ← exp_mul_I, div_mul_eq_mul_div, he,
    mul_div_cancel_right₀ _ hs]

/-- Site weights in cotangent form. At integral times use the signed samples instead. -/
theorem site_cotangent (ε : ℝ) (ht : sin (π * t) ≠ 0) (j : ZMod N) :
    (N : ℂ) * site ε t j = 1 - ε * cos (π * t) +
      ε * sin (π * t) * cot (π * (j.val + t) / N) := by
  let z := stdAddChar (-j) * phase N t
  have hz : z = exp (-2 * (π * (j.val + t) / N) * I) := by
    unfold z
    rw [AddChar.map_neg_eq_inv, ← natCast_zmod_val j, stdAddChar_apply, toCircle_natCast,
      ← exp_neg, phase, ← exp_add, natCast_zmod_val]
    congr 1
    ring
  have he : exp (π * t * I) * (1 - z ^ N) = 2 * I * sin (π * t) := by
    have hn : (N : ℂ) ≠ 0 := NeZero.ne _
    unfold z
    rw [mul_pow, phase_pow_order, one_mul, phase, ← exp_nat_mul, mul_div_cancel₀ _ hn,
      show (-2 * π * I * t : ℂ) = -2 * (π * t) * I by ring]
    exact exp_sine _
  have hne : z ≠ 1 := by
    intro h
    apply mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) I_ne_zero) ht
    simpa [h] using he.symm
  have hg : exp (π * t * I) * ∑ n ∈ range N, z ^ n =
      sin (π * t) * (cot (π * (j.val + t) / N) + I) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne.symm)
    rw [mul_assoc, geom_sum_mul_neg, he, mul_assoc (sin _), cot_identity hz hne, mul_comm (sin _)]
  rw [site_geometric, mul_right_comm (π : ℂ) I t, mul_assoc (ε : ℂ) (exp _) (∑ _ ∈ _, _),
    hg, exp_mul_I]
  ring

/-- The constant part cancels for a centered mark. -/
theorem readout_cotangent (ha : residue a 0 = 0) (ε : ℝ) (ht : sin (π * t) ≠ 0) :
    readout a ε t = ε * sin (π * t) / N * ∑ j, a j * cot (π * (j.val + t) / N) := by
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have hs : ∑ j, a j = 0 := by
    simpa [residue, invDFT_apply, hn] using ha
  apply mul_left_cancel₀ hn
  rw [readout, ← mul_assoc (N : ℂ), mul_div_cancel₀ _ hn, mul_sum]
  simp_rw [mul_left_comm (N : ℂ) (a _), site_cotangent ε ht, mul_add,
    mul_left_comm (a _) ((ε : ℂ) * sin _)]
  rw [sum_add_distrib, ← sum_mul, hs, zero_mul, zero_add, ← mul_sum]

/-- The lower imaginary ray avoids all the exceptional times. -/
theorem sin_imaginary_ne_zero {u : ℝ} (hu : 0 < u) : sin (π * (-I * u)) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, he⟩
  have hi := congrArg Complex.im he
  exact hu.ne' (by simpa using hi)

private theorem lower_sine (u : ℝ) : sin (π * (-I * u)) = -I * sinh (π * u) := by
  rw [show (π : ℂ) * (-I * u) = -(π * u * I) by ring, sin_neg, sin_mul_I]
  ring

/-- The normalized marked observation on the lower imaginary ray. -/
theorem imaginary_cotangent {u : ℝ} (ha : residue a 0 = 0) (hε : ε ≠ 0) (hu : 0 < u) :
    readout a ε (-I * u) / (2 * ε * sinh (π * u)) =
      -I / (2 * N) * ∑ j, a j * cot (π * (j.val + -I * u) / N) := by
  have hs := sin_imaginary_ne_zero hu
  rw [readout_cotangent ha ε hs, lower_sine]
  rw [lower_sine] at hs
  have hh := right_ne_zero_of_mul hs
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have he := ofReal_ne_zero.mpr hε
  field_simp

/-- The two finite expressions for the function to be integrated in the Mellin argument. -/
theorem kernel_cotangent {χ : DirichletCharacter ℂ N} {u : ℝ} (hN : 1 < N)
    (hχ : χ.IsPrimitive) (hu : 0 < u) :
    residue χ (-1) * kernel (χ⁻¹ : DirichletCharacter ℂ N) (exp (-2 * π * u / N)) =
      -I / (2 * N) * ∑ j, χ j * cot (π * (j.val + -I * u) / N) := by
  rw [← imaginary_cotangent (centered hN hχ) one_ne_zero hu,
    ← imaginary_kernel hN hχ one_ne_zero hu, ← div_div, mul_div_cancel₀ _ (scale_ne_zero hχ)]

end

end TDCSG.Continuation.SpinGerm
