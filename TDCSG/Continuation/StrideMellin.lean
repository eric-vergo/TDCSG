/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StrideMellinEquation
public import TDCSG.Continuation.StrideMellinLocal

/-!
# From uncentered spin readings to matrix Dirichlet series

Use `calibration` for the finite measured row and `matrix_mellin` for its
subtracted integral. Use `maximal_residue`, `det_maximal`, `local_factor` and
`euler_product` for the stable extension.
-/

@[expose] public section

noncomputable section

open Complex Finset
open scoped Real

namespace TDCSG.Continuation.StrideMellin

open StableStride

variable {N : ℕ} [NeZero N]

/-- Recover the lower imaginary cotangent sum, retaining the mean term of the spin reading. -/
theorem calibration (a : ZMod N → ℂ) {ε u : ℝ} (hε : ε ≠ 0) (hu : 0 < u) :
    reading a u = π * (SpinGerm.readout a ε (-I * u) -
      (1 - ε * cos (π * (-I * u))) * ((∑ j, a j) / N)) / (ε * sin (π * (-I * u))) := by
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have hs := SpinGerm.sin_imaginary_ne_zero hu
  have he := ofReal_ne_zero.mpr hε
  have ha (j : ZMod N) :
      π * (j.val + -I * u) / N = (π : ℂ) * (((j.val : ℂ) - I * u) / N) := by ring
  have h := sum_congr (s₁ := univ) rfl fun j _ ↦
    congrArg (fun z ↦ a j * z) (SpinGerm.site_cotangent ε hs j)
  simp only [ha] at h
  simp only [mul_left_comm (a _) (N : ℂ), mul_add, mul_left_comm (a _) ((ε : ℂ) * sin _),
    sum_add_distrib, ← sum_mul, ← mul_sum] at h
  rw [reading, SpinGerm.readout, eq_div_iff (mul_ne_zero he hs)]
  apply mul_left_cancel₀ hn
  rw [← mul_assoc (N : ℂ), ← mul_assoc (N : ℂ) ((π : ℂ) / N), mul_div_cancel₀ _ hn,
    mul_left_comm (N : ℂ) (π : ℂ),
    mul_sub, h, mul_left_comm (N : ℂ), mul_div_cancel₀ _ hn]
  ring

/-- At maximal rank the mean to remove is exactly the uniform projection. -/
theorem maximal_calibration (v : Space (ZMod N)) (x : (ZMod N)ˣ)
    {ε u : ℝ} (hε : ε ≠ 0) (hu : 0 < u) :
    let a (j : ZMod N) := action (ZMod N) j v x
    reading a u = π * (SpinGerm.readout a ε (-I * u) -
      (1 - ε * cos (π * (-I * u))) * a 0) / (ε * sin (π * (-I * u))) := by
  have he := congrArg (fun T : Module.End ℂ (Space (ZMod N)) ↦ T v x)
    (sum_operators (action_extends (ZMod N)))
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, principal, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at he
  dsimp only
  rw [calibration _ hε hu, he, mul_div_cancel_left₀ _ (NeZero.ne (N : ℂ))]

end TDCSG.Continuation.StrideMellin
