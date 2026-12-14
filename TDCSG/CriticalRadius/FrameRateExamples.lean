/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameRate
import TDCSG.Supercritical.SevenExact

/-!
# Equal-order thresholds and examples of the frame modulus
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.CriticalRadius.FrameRate

/-- At equal orders the shared-test paths and the original active paths agree. -/
theorem frames_equal {n : ℕ} (hn : n ≠ 0) (p : ℂ) (r : ℝ) :
    frames n n (closedBall p r) = reachableFrames n r p := by
  have hN : n.lcm n ≠ 0 := by simpa
  ext f
  change (∃ i, Path n n (closedBall p r) i f) ↔ ReachableFrame n r p f
  constructor
  · rintro ⟨i, hi⟩
    induction hi with
    | one => exact .one
    | @step i j u b c h ht ha ih =>
      have hmem : u * p + b ∈ closedBall c r := by
        rw [mem_closedBall, dist_affine_eq_dist_pullback
          (norm_eq_one_of_pow_eq_one (h.bounds hN).1 hN), dist_comm]
        exact mem_closedBall.mp ha
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .step ih (by simp) hmem
      · exact .step ih (by simp) hmem
  intro hf
  induction hf with
  | one => exact ⟨0, .one⟩
  | @step u b c h hc ha ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 1, hi.step (j := n) (c := c) ?_ ?_⟩
    · simpa [Turn] using hc
    rw [mem_closedBall, dist_comm, ← dist_affine_eq_dist_pullback
      (norm_eq_one_of_pow_eq_one (h.pow_fst_eq_one hn) hn)]
    exact mem_closedBall.mp ha

/-- The frame index agrees exactly, including at the first index. -/
theorem threshold_equal {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    threshold n n k = frameThreshold n k := by
  unfold threshold frameThreshold
  congr 1
  ext r
  simp only [radii, frameThresholdRadii, mem_ofPred_eq, frames_equal hn,
    ← ENat.natCast_add_one_le_iff, ← Nat.cast_succ]

/-- A bound on the original sevenfold threshold using the upper bound two. -/
theorem seven (k : ℕ) (hk : coefficient 7 2 < (k : ℝ) + 2) :
    0 < criticalRadius 7 - frameThreshold 7 k ∧
    criticalRadius 7 - frameThreshold 7 k ≤
      4 * (coefficient 7 2 / ((k : ℝ) + 2)) ^ (1 / 16 : ℝ) := by
  have he : exponent (Nat.lcm 7 7) = 16 := by decide
  have h := upper_modulus (k := k) seven_admissible le_rfl firstRadius_seven_lt_two.le
    (by simpa using hk)
  rw [he, firstRadius_eq_criticalRadius, threshold_equal (by decide)] at h
  norm_num at h ⊢
  exact h

/-- A genuinely mixed example at one seed. -/
theorem five_ten {k : ℕ} {p : ℂ} {r L : ℝ} (hr : r ≤ 2) (hL : 1 ≤ L)
    (hk : coefficient 10 2 * L ^ 8 < (k : ℝ))
    (hframes : (k : ℕ∞) ≤ (frames 5 10 (closedBall p r)).encard) :
    (orbit 5 10 (r + 3 / L) (r + 3 / L) p).Infinite := by
  refine infinite_of_count_lt (by unfold Admissible; decide) hr le_rfl hL ?_ hframes
  rw [show Nat.lcm 5 10 = 10 by decide, show exponent 10 = 8 by decide]
  exact hk

end TDCSG.CriticalRadius.FrameRate

end
