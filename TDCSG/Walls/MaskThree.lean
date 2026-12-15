/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskPowerBound
public import TDCSG.Walls.MaskThreeWalk

/-!
# A cubic inverse estimate for a dominant tap

When one tap dominates in modulus, the triangle inequality gives a two-step
walk on the absolute values of the signal. This applies at equality in the
dominance condition and allows zero subordinate weights.
-/

namespace TDCSG.Walls.MaskThree

/-- A dominant tap gives a cubic pointwise bound. The two subordinate taps
may share a position, as long as neither shares the dominant position. -/
public theorem dominant {a b d u v w : ℂ} (hab : a ≠ b) (had : a ≠ d)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hdom : ‖v‖ + ‖w‖ ≤ ‖u‖)
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖c x‖ ^ 3 ≤ 4802 * ε * M ^ 2 := by
  have hε := (norm_nonneg _).trans (he x)
  by_cases hu : u = 0
  · rw [hu, norm_zero, zero_mul]
    positivity
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpq : ‖v‖ / ‖u‖ + ‖w‖ / ‖u‖ ≤ 1 := by
    rw [← add_div, div_le_iff₀ hu', one_mul]
    exact hdom
  have hpoint (z : ℂ) :
      ‖c z‖ ≤ ε / ‖u‖ + ‖v‖ / ‖u‖ * ‖c (z + (a - b))‖ +
        ‖w‖ / ‖u‖ * ‖c (z + (a - d))‖ := by
    have hr : ‖u * c z + v * c (z + (a - b)) + w * c (z + (a - d))‖ ≤ ε := by
      simpa only [add_sub_cancel_right, add_sub_assoc] using he (z + a)
    have ht : ‖u‖ * ‖c z‖ ≤ ε + ‖v‖ * ‖c (z + (a - b))‖ +
        ‖w‖ * ‖c (z + (a - d))‖ := by
      rw [← norm_mul, show u * c z =
        (u * c z + v * c (z + (a - b)) + w * c (z + (a - d))) -
          (v * c (z + (a - b)) + w * c (z + (a - d))) by ring]
      have hh := norm_add_le (v * c (z + (a - b))) (w * c (z + (a - d)))
      rw [norm_mul, norm_mul] at hh
      exact (norm_sub_le ..).trans (by linarith only [hr, hh])
    apply le_of_mul_le_mul_left _ hu'
    convert ht using 1
    field_simp
  have h := walk_bound (sub_ne_zero.mpr hab) (sub_ne_zero.mpr had) hc.norm
    (fun _ ↦ norm_nonneg _) hm (by positivity) (by positivity) (by positivity) hpq hpoint x
  calc
    _ ≤ ‖u‖ * (4802 * (ε / ‖u‖) * M ^ 2) := mul_le_mul_of_nonneg_left h hu'.le
    _ = _ := by field_simp

/-- The cubic estimate in the finite-mask notation, with any tap selected on
the left once one of the taps dominates the sum of the other two moduli. -/
public theorem dominant_bound {a b d : ℂ} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hdom : ‖w b‖ + ‖w d‖ ≤ ‖w a‖)
    (he : ∀ z, ‖MaskPower.mask {a, b, d} w c z‖ ≤ ε) {t : ℂ} (ht : t ∈ ({a, b, d} : Finset ℂ))
    (x : ℂ) : ‖w t‖ * ‖c x‖ ^ 3 ≤ 4802 * ε * M ^ 2 := by
  classical
  have hwa : ‖w t‖ ≤ ‖w a‖ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rfl
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hdom
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hdom
  refine (mul_le_mul_of_nonneg_right hwa (by positivity)).trans
    (dominant hab had hc hm hdom (fun z ↦ ?_) x)
  have ha : a ∉ ({b, d} : Finset ℂ) := by simp [hab, had]
  simpa only [MaskPower.mask, Finset.sum_insert ha, Finset.sum_pair hbd, add_assoc] using he z

end TDCSG.Walls.MaskThree
