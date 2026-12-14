/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SignedCap

/-!
# Localization, limiting extrema and sampling of caps

The scaled variable is `c = R * (1 - h)`. Its two distinguished values are one for
the radial fold and two for unconstrained forward support.
-/

@[expose] public noncomputable section

open Real Set

namespace TDCSG.Smoothing.SignedCap

variable {R d α κ h c D a b L x y z E : ℝ}

/-- Outside compact intervals of positive `c`, the scaled loss in abscissa diverges
when `k` stays in a compact interval of positive numbers. -/
theorem coord_loss (hα : 0 < α) (hR : 0 < R)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hk : κ ∈ Ioo (0 : ℝ) 1) :
    let c := R * (1 - h)
    let k := R * (1 - κ)
    c - k - k * log (c / k) ≤
      2 * α * R * (coord R d α κ κ - coord R d α κ h) := by
  have hp := hk.1
  have he := log_le_sub_one_of_pos (div_pos hh.1 hp)
  rw [log_div hh.1.ne' hp.ne'] at he
  have ht : (log h - log κ + 1) * κ ≤ h := by
    apply (le_div_iff₀ hp).mp
    linarith
  dsimp
  rw [mul_div_mul_left _ _ hR.ne',
    log_div (sub_pos.mpr hh.2).ne' (sub_pos.mpr hk.2).ne']
  unfold coord
  field_simp
  linarith

/-- Scaled collinear gap. -/
def fold (c : ℝ) := c - log c

/-- Scaled forward objective, multiplied by the limiting rate. -/
def gain (D c : ℝ) := log c - (fold c - D)

/-- The radial transition occurs at one. -/
theorem fold_min (hc : 0 < c) (hne : c ≠ 1) : 1 < fold c := by
  unfold fold
  linarith [log_lt_sub_one_of_pos hc hne]

/-- Strict increase on the outer branch. -/
theorem fold_lt (ha : 1 ≤ a) (hc : a < c) : fold a < fold c := by
  have hp : 0 < a := by linarith
  have hq := hp.trans hc
  have he := log_lt_sub_one_of_pos (div_pos hq hp)
    (mt (div_eq_one_iff_eq hp.ne').mp hc.ne')
  rw [log_div hq.ne' hp.ne'] at he
  have ht : c / a - 1 ≤ c - a := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  unfold fold
  linarith

/-- A distinct threshold at `fold 2` controls two-point support. -/
theorem gain_max (hc : 0 < c) (hne : c ≠ 2) : gain D c < gain D 2 := by
  have he := log_lt_sub_one_of_pos (div_pos hc (by norm_num : (0 : ℝ) < 2))
    (mt (div_eq_one_iff_eq (by norm_num : (2 : ℝ) ≠ 0)).mp hne)
  rw [log_div hc.ne' (by norm_num)] at he
  unfold gain fold
  linarith

/-- Once `2` is infeasible on the outer branch, the earliest feasible value wins. -/
theorem gain_lt (ha : 2 ≤ a) (hc : a < c) : gain D c < gain D a := by
  have hp : 0 < a := by linarith
  have hq := hp.trans hc
  have he := log_lt_sub_one_of_pos (div_pos hq hp)
    (mt (div_eq_one_iff_eq hp.ne').mp hc.ne')
  rw [log_div hq.ne' hp.ne'] at he
  have ht : c / a - 1 ≤ (c - a) / 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  unfold gain fold
  linarith

/-- Exact optimization of the quartic at the support threshold.
The tilt is `2 * α * a ^ 3`. -/
theorem quartic_max (hα : 0 < α) (hne : z ≠ a) :
    2 * (2 * α * a ^ 3) * z - α * z ^ 4 < 3 * α * a ^ 4 := by
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hq : 0 < (z + a) ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (z + 2 * a)]
  linarith only [mul_pos (mul_pos hα hp) hq]

/-- Support comparison from above. The candidate has radius at least `a` and angular
displacement `z` in a chart with cosine loss at least `b * z ^ 2`. -/
theorem support_upper (ha : 0 < a) (hb : 0 < b) (hx : a ≤ x)
    (hr : x ≤ y + E + L * z) (hc : b * z ^ 2 ≤ 1 - cos D) :
    x * cos D ≤ y + E + L ^ 2 / (4 * a * b) := by
  have ht := mul_le_mul hx hc (by positivity) (ha.le.trans hx)
  have hu : L * z - a * (b * z ^ 2) ≤ L ^ 2 / (4 * a * b) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (L - 2 * a * b * z)]
  linarith

/-- A sample within the angular mesh supplies the lower comparison. -/
theorem support_lower (hx : 0 ≤ x) (ha : x ≤ a) (hr : y - E - L * z ≤ x)
    (hc : 1 - cos D ≤ b * z ^ 2) :
    y - E - L * z - a * (b * z ^ 2) ≤ x * cos D := by
  linarith only [hr, mul_le_mul ha hc (sub_nonneg.mpr (cos_le_one D)) (hx.trans ha)]

end TDCSG.Smoothing.SignedCap
