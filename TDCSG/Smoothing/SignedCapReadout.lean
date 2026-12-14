/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.EdgeRecovery

/-!
# Blind recovery from support readings

The support of a translated picture has an exact first harmonic, so the frame from
radial recovery needs just one application. The mean magnitude of the localized
signal controls the bias, even for arbitrary translations.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.EdgeRecovery

namespace TDCSG.Smoothing.SignedCap

variable {ι : Type*} [Fintype ι] (F : Frame ι)

/-- Estimate the arbitrary slow center by the first harmonic. -/
def first (H : ι → ℝ) : ℝ × ℝ :=
  (2 * mean F.weight (fun i ↦ H i * F.x i), 2 * mean F.weight (fun i ↦ H i * F.y i))

/-- Remove the estimated center and baseline from directional support. -/
def residual (H : ι → ℝ) (i : ι) : ℝ :=
  H i - mean F.weight H - ((first F H).1 * F.x i + (first F H).2 * F.y i)

/-- Uniform errors for a support signal `B` observed within `e` above a translated disk.
The residual bound can be used directly with `EdgeRecovery.peak_estimate`. -/
theorem readout (H B : ι → ℝ) (z : ℝ × ℝ) (r e : ℝ)
    (he : ∀ i, |H i - (r + z.1 * F.x i + z.2 * F.y i) - B i| ≤ e) :
    let M := mean F.weight (fun i ↦ |B i|) + e
    |mean F.weight H - r| ≤ M ∧ centerError (first F H) z ≤ 4 * M ∧
      ∀ i, |residual F H i - B i| ≤ 5 * M + e := by
  let M := mean F.weight (fun i ↦ |B i|) + e
  let w := (z.1 / 2, z.2 / 2)
  have hm : mean F.weight (fun i ↦ |H i - F.affine r (0, 0) w i|) ≤ M := by
    calc
      _ ≤ mean F.weight (fun i ↦ |B i| + e) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (F.weight_nonneg i)
        dsimp only
        rw [show H i - F.affine r (0, 0) w i =
            B i + (H i - (r + z.1 * F.x i + z.2 * F.y i) - B i) by
          simp only [Frame.affine, w]; ring]
        exact (abs_add_le ..).trans (add_le_add le_rfl (he i))
      _ = M := by
        have hw : ∑ i, F.weight i = 1 := by simpa [mean] using F.mass
        simp only [M, mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  have hr := (F.baseline_error H (0, 0) w r).trans hm
  have hc : centerError (first F H) z ≤ 4 * M := by
    have hu := F.update_error (fun _ ↦ H) (0, 0) w r
    rw [show centerError (first F H) z =
        2 * centerError (F.update (fun _ ↦ H) (0, 0)) w by
      simp only [centerError, first, Frame.update, w, zero_add, mul_add]
      have h (x y : ℝ) : |2 * x - y| = 2 * |x - y / 2| := by
        rw [show 2 * x - y = 2 * (x - y / 2) by ring, abs_mul, abs_of_pos (by norm_num :
          (0 : ℝ) < 2)]
      rw [h, h]]
    linarith
  refine ⟨hr, hc, fun i ↦ ?_⟩
  have hx := mul_le_mul_of_nonneg_left (F.abs_x_le i) (abs_nonneg ((first F H).1 - z.1))
  have hy := mul_le_mul_of_nonneg_left (F.abs_y_le i) (abs_nonneg ((first F H).2 - z.2))
  rw [show residual F H i - B i =
      H i - (r + z.1 * F.x i + z.2 * F.y i) - B i - (mean F.weight H - r) -
        ((first F H).1 - z.1) * F.x i - ((first F H).2 - z.2) * F.y i by
    unfold residual; ring]
  apply (abs_sub ..).trans
  apply (add_le_add (abs_sub ..) le_rfl).trans
  apply (add_le_add (add_le_add (abs_sub ..) le_rfl) le_rfl).trans
  rw [abs_mul, abs_mul]
  unfold centerError at hc
  change _ ≤ 5 * M + e
  linarith only [he i, hr, hc, hx, hy]

end TDCSG.Smoothing.SignedCap
