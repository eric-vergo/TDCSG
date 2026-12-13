/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorCuts
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A transverse translation in two frames

A nonzero word translation provides a shift avoiding one line in the source frame
and another in the image frame, whenever the order exceeds two.
-/

@[expose] public section

open TDCSG.Family

namespace TDCSG.Exterior

private theorem rotate_nonreal {n : ℕ} (hn : 2 < n) {z : ℂ} (hz : z ≠ 0) (h : z.im = 0) :
    (z * star (zeta n)).im ≠ 0 := by
  have hi : (zeta n).im ≠ 0 := by
    intro hr
    have hp : IsPrimitiveRoot (zeta n) n := Complex.isPrimitiveRoot_exp n (by omega)
    have hsq : zeta n ^ 2 = 1 := by
      have hnorm : ‖zeta n‖ = 1 := Letter.norm_factor n .aInv
      simpa [sq, Complex.conj_eq_iff_im.mpr hr, Complex.normSq_eq_norm_sq, hnorm] using
        Complex.mul_conj (zeta n)
    exact hn.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_pow_eq_one _ hsq))
  have hre : z.re ≠ 0 := fun he ↦ hz (Complex.ext he h)
  simpa [Complex.mul_im, h, Complex.star_def] using mul_ne_zero hre (neg_ne_zero.mpr hi)

/-- Choose a word translation transverse to the directions of two escape rays,
the second measured after multiplication by the slope `s`. -/
theorem transverse_shift {n : ℕ} {d e s : ℂ} (hn : 2 < n) (hd : d ≠ 0) (he : e ≠ 0)
    (hs : s ≠ 0) {w : List Letter} (hw : ∀ z, globalWord n w z = z + d) :
    ∃ c : ℂ, (d * star c).im ≠ 0 ∧ (e * star (s * c)).im ≠ 0 ∧
      ∃ u : List Letter, ∀ z, globalWord n u z = z + c := by
  let u := Letter.a :: (w ++ [Letter.aInv])
  have hu (z : ℂ) : globalWord n u z = z + zeta n * d := by
    have h : zeta n * Letter.factor n .a = 1 := by
      simp [zeta, Letter.factor, ← Complex.exp_add]
    rw [show u = Letter.a :: (w ++ [Letter.aInv]) from rfl, globalWord, globalWord_append,
      hw, globalWord, globalWord, Letter.glob, Letter.glob]
    change leftCenter + zeta n * (leftCenter + Letter.factor n .a * (z - leftCenter) + d -
      leftCenter) = _
    linear_combination (z - leftCenter) * h
  have hr : (d * star d).im = 0 := by simp [Complex.mul_conj]
  have h₁ : (d * star (zeta n * d)).im ≠ 0 := by
    rw [star_mul, ← mul_assoc]
    exact rotate_nonreal hn (mul_ne_zero hd (star_ne_zero.mpr hd)) hr
  by_cases h₂ : (e * star (s * (zeta n * d))).im = 0
  · have h₃ : (e * star (s * d)).im ≠ 0 := by
      intro h
      have hne := rotate_nonreal hn (mul_ne_zero he (star_ne_zero.mpr (mul_ne_zero hs hd))) h
      rw [mul_left_comm s, star_mul, ← mul_assoc] at h₂
      exact hne h₂
    refine ⟨zeta n * d + d, ?_, ?_, u ++ w, fun z ↦ ?_⟩
    · rwa [star_add, mul_add, Complex.add_im, hr, add_zero]
    · rwa [mul_add, star_add, mul_add, Complex.add_im, h₂, zero_add]
    · rw [globalWord_append, hu, hw, add_assoc]
  · exact ⟨_, h₁, h₂, u, hu⟩

end TDCSG.Exterior

end
