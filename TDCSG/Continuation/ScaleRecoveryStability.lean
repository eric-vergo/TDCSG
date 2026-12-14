/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ScaleRecovery

/-!
# Stability of the width and folded cut

A global secant bound for the hyperbolic cosine transports errors from the
moment coordinate to the physical width and the squared folded displacement.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Continuation.ScaleRecovery

open ReciprocalGrid

noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L W p s : ℝ}

private theorem cosh_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sinh (y / 2) * |x - y| ≤ |cosh x - cosh y| := by
  have he : cosh x - cosh y = 2 * sinh ((x + y) / 2) * sinh ((x - y) / 2) := by
    nth_rw 1 [show x = (x + y) / 2 + (x - y) / 2 by ring]
    nth_rw 3 [show y = (x + y) / 2 - (x - y) / 2 by ring]
    rw [cosh_add, cosh_sub]
    ring
  have hs := sinh_le_sinh.mpr (show y / 2 ≤ (x + y) / 2 by linarith)
  have ht := self_le_sinh_iff.mpr (show 0 ≤ |x - y| / 2 by positivity)
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ 2 * sinh ((x + y) / 2) by positivity),
    abs_sinh, abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
  calc
    sinh (y / 2) * |x - y| = (2 * sinh (y / 2)) * (|x - y| / 2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) ht
      (by positivity) (by positivity)

/-- Width stability loses a factor of the sampling step and a hyperbolic sine
at half the target scaled width. -/
theorem width_distance_bound (hL : 0 ≤ L) (hW : 0 < W) (hp : 0 < p) :
    |L - W| ≤ |denominator L p - denominator W p| / (p * sinh (W * p / 2)) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h := cosh_gap (mul_nonneg hL hp.le) (mul_nonneg hW.le hp.le)
  rw [← sub_mul, abs_mul, abs_of_pos hp] at h
  exact (show |L - W| * (p * sinh (W * p / 2)) =
    sinh (W * p / 2) * (|L - W| * p) by ring) ▸ h

private theorem fold_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fold t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

private theorem coord_fold (L p t : ℝ) : coord L p t = cosh (fold t * L * p) := by
  unfold coord fold
  rcases le_total 0 (1 - 2 * t) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, neg_mul, cosh_neg]

/-- After estimating the width, control the folded law's mean squared distance
to a nonmidpoint cut by the second centered moment about the target coordinate. -/
theorem folded_distance_bound (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hW : 0 < W) (hp : 0 < p) (hs : 0 < fold s) :
    let d := W * p * sinh (fold s * W * p / 2)
    (∫ t, (fold t - fold s) ^ 2 ∂μ) ≤
      (2 / d ^ 2) * (∫ t, (coord L p t - coord W p s) ^ 2 ∂μ) +
      2 * (|L - W| / W) ^ 2 := by
  intro d
  let β := p * sinh (fold s * W * p / 2)
  have hβ : 0 < β := by unfold β; positivity
  have hd : 0 < d := by unfold d; positivity
  have hreld : d = W * β := by unfold d β; ring
  have hpoint {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |fold t - fold s| ≤ |coord L p t - coord W p s| / d + |L - W| / W := by
    have h₀ := cosh_gap (x := fold t * L * p) (y := fold s * W * p)
      (by have := (fold_mem_Icc ht).1; positivity) (by positivity)
    rw [← coord_fold, ← coord_fold, ← sub_mul, abs_mul, abs_of_pos hp] at h₀
    have hh : |fold t * L - fold s * W| ≤ |coord L p t - coord W p s| / β := by
      apply (le_div_iff₀ hβ).mpr
      convert h₀ using 1
      unfold β
      ring
    have hv : |fold t * (W - L)| ≤ |L - W| := by
      rw [abs_mul, abs_of_nonneg (fold_mem_Icc ht).1, abs_sub_comm W L]
      exact mul_le_of_le_one_left (abs_nonneg _) (fold_mem_Icc ht).2
    rw [hreld, mul_comm W β, ← div_div, ← add_div]
    apply (le_div_iff₀ hW).mpr
    calc
      |fold t - fold s| * W = |(fold t - fold s) * W| := by rw [abs_mul, abs_of_pos hW]
      _ = |(fold t * L - fold s * W) + fold t * (W - L)| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hh hv)
  have hi₁ : Integrable (fun t ↦ (fold t - fold s) ^ 2) μ := by
    apply coord_integrable hμ
    unfold fold
    fun_prop
  have hi₂ : Integrable (fun t ↦ (coord L p t - coord W p s) ^ 2) μ := by
    apply coord_integrable hμ
    unfold coord
    fun_prop
  have hi₃ : Integrable (fun t ↦ (2 / d ^ 2) * (coord L p t - coord W p s) ^ 2 +
      2 * (|L - W| / W) ^ 2) μ := (hi₂.const_mul _).add (integrable_const _)
  have hconst : (∫ _ : ℝ, 2 * (|L - W| / W) ^ 2 ∂μ) = 2 * (|L - W| / W) ^ 2 := by simp
  rw [← integral_const_mul, ← hconst, ← integral_add (hi₂.const_mul _) (integrable_const _)]
  apply integral_mono_ae hi₁ hi₃
  filter_upwards [hμ] with t ht
  have h := sq_le_sq₀ (abs_nonneg (fold t - fold s))
    (by positivity : 0 ≤ |coord L p t - coord W p s| / d + |L - W| / W)
    |>.mpr (hpoint ht)
  rw [sq_abs] at h
  have he := sq_nonneg (|coord L p t - coord W p s| / d - |L - W| / W)
  have hbound : (|coord L p t - coord W p s| / d + |L - W| / W) ^ 2 ≤
      (2 / d ^ 2) * (coord L p t - coord W p s) ^ 2 + 2 * (|L - W| / W) ^ 2 := by
    rw [show (2 / d ^ 2) * (coord L p t - coord W p s) ^ 2 =
      2 * (|coord L p t - coord W p s| / d) ^ 2 by rw [div_pow, sq_abs]; ring]
    nlinarith only [he]
  exact h.trans hbound

end

end TDCSG.Continuation.ScaleRecovery
