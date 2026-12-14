/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.CotangentSpectrumRational

/-!
# Gluing two ordinary half-plane formulas

The lower cotangent identities on the overlap suffice. Neither a periodic
continuation nor a pre-existing Dirichlet functional equation is needed.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.Continuation.StrideMellin

open CotangentSpectrum ThermalCover

variable {N : ℕ} [NeZero N] {s : ℂ}

open scoped Classical in
/-- The trigonometric denominator of the ordinary reflection identity. -/
def parityFactor (χ : DirichletCharacter ℂ N) (s : ℂ) :=
  if χ.Even then 2 * cos (π * (s / 2)) else 2 * sin (π * (s / 2))

open scoped Classical in
/-- The reflected ordinary formula on the open half-plane to the left of one. -/
def reflected (χ : DirichletCharacter ℂ N) (w : ℂ) :=
  parityFactor χ (1 - w) * (residue χ (-1) * (decay N : ℂ)⁻¹ ^ (1 - w) *
    Gamma (1 - w) * ordinaryL χ⁻¹ (1 - w)) / (if χ.Even then 1 else -I)

/-- Use the ordinary series on its right half-plane and reflection elsewhere. -/
def glued (χ : DirichletCharacter ℂ N) (w : ℂ) :=
  if 0 < w.re then ordinaryL χ w else reflected χ w

omit [NeZero N] in
theorem parity_differentiable (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (parityFactor χ) := by
  classical
  unfold parityFactor
  by_cases he : χ.Even <;> simp only [he, ↓reduceIte] <;> fun_prop

omit [NeZero N] in
private theorem parity_ne_zero (χ : DirichletCharacter ℂ N) (hs : 0 < s.re) (ht : s.re < 1) :
    parityFactor χ s ≠ 0 := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  classical
  unfold parityFactor
  split <;> apply mul_ne_zero two_ne_zero
  · rw [Ne, cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    have he : s = 2 * k + 1 := mul_left_cancel₀ hp (by linear_combination 2 * hk)
    rw [he] at hs ht
    simp only [add_re, mul_re, re_ofNat, intCast_re, im_ofNat, zero_mul, sub_zero, one_re] at hs ht
    rcases lt_or_ge k 0 with h | h
    · linarith [show (k : ℝ) ≤ -1 by exact_mod_cast (show k ≤ -1 by omega)]
    linarith [show (0 : ℝ) ≤ k by exact_mod_cast h]
  · rw [Ne, sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have he : s = 2 * k := mul_left_cancel₀ hp (by linear_combination 2 * hk)
    rw [he] at hs ht
    simp only [mul_re, re_ofNat, intCast_re, im_ofNat, zero_mul, sub_zero] at hs ht
    rcases le_or_gt k 0 with h | h
    · linarith [show (k : ℝ) ≤ 0 by exact_mod_cast h]
    linarith [show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)]

/-- On the left half-plane the glued function agrees with the reflected ordinary formula. -/
theorem glued_left (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (ht : s.re < 1) : glued χ s = reflected χ s := by
  classical
  rw [glued]
  split_ifs with hs
  · have hz : 0 < (1 - s).re := by simpa only [sub_re, one_re] using sub_pos.mpr ht
    have hz' : (1 - s).re < 1 := by simp only [sub_re, one_re]; linarith
    have hp := parity_ne_zero χ hz hz'
    unfold reflected
    by_cases he : χ.Even
    · simp only [parityFactor, he, ↓reduceIte] at hp ⊢
      rw [functional_equation_even_ordinary χ hN hχ he hz hz', sub_sub_cancel, div_one,
        mul_inv_cancel_left₀ hp]
    simp only [parityFactor, he, ↓reduceIte] at hp ⊢
    rw [functional_equation_odd_ordinary χ hN hχ (χ.even_or_odd.resolve_left he) hz hz',
      sub_sub_cancel, ← mul_assoc, mul_div_cancel₀ _ hp,
      mul_div_cancel_left₀ _ (neg_ne_zero.mpr I_ne_zero)]
  rfl

/-- Entire continuation obtained directly by gluing ordinary partial-sum limits. -/
theorem glued_entire (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive) :
    Differentiable ℂ (glued χ) := by
  intro w
  by_cases hw : 0 < w.re
  · apply (ordinaryL_analyticOn χ (primitive_ne_one hN hχ) w hw).differentiableAt
      |>.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem hw] with z hz
    exact ite_eq_left hz
  have hw' : w.re < 1 := by linarith
  have hpos : 0 < (1 - w).re := by simpa only [sub_re, one_re] using sub_pos.mpr hw'
  suffices DifferentiableAt ℂ (reflected χ) w by
    apply this.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_re continuous_const).eventually_mem hw'] with z hz
    exact glued_left χ hN hχ hz
  have hΓ := differentiableAt_Gamma (1 - w) (fun n hn ↦ by
    rw [hn, neg_re, natCast_re] at hpos
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hpos)
  have hpow : Differentiable ℂ (fun z : ℂ ↦ (decay N : ℂ)⁻¹ ^ z) := fun _ ↦
    differentiableAt_id.const_cpow (.inl (inv_ne_zero (ofReal_ne_zero.mpr (decay_pos N).ne')))
  have hL := (ordinaryL_analyticOn _ (primitive_ne_one hN hχ.inv) _ hpos).differentiableAt
  have ht : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z) w :=
    (differentiableAt_const _).sub differentiableAt_id
  exact (((parity_differentiable χ (1 - w)).comp w ht).mul
    ((((differentiableAt_const _).mul ((hpow _).comp w ht)).mul (hΓ.comp w ht)).mul
      (hL.comp w ht))).div_const _

end TDCSG.Continuation.StrideMellin
