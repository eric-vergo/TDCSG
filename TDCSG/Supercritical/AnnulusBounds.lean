/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.EightCoverExact
public import TDCSG.Supercritical.TwelveCoverExact
import TDCSG.CriticalRadius.SevenUpper

/-!
# Angular and radial bounds for transfer between annuli

The two disk centres are distance two apart. The inner radius is `a`.
The intermediate radius `K` bounds the offset of lines that will cross
the annulus strictly inside the disk after a change of centre.
-/

public section

open scoped Real

namespace TDCSG.Supercritical.Annulus

/-- Sufficient bounds for the two point transfers and the line transfer. -/
structure Bounds (n : ℕ) (s a K : ℝ) : Prop where
  hn : 3 ≤ n
  hn7 : 7 ≤ n
  ha : 0 < a
  ha1 : a < 1
  hK : 1 < K
  hKs : K < s
  hs : s ≤ 2
  hKcos : K < s * Real.cos (π / n)
  ha148 : a < 1.48
  h148 : 1.48 ^ 2 + a ^ 2 < s ^ 2
  hinner : a ^ 2 + 4 - 4 * a * Real.cos (π / n) < s ^ 2
  houter : 1 < K * Real.cos (2 * (π / n))
  htwo : 8 - 8 * Real.cos (2 * (π / n)) < K ^ 2
  hsin : a < 2 * Real.sin (π / n)
  hgap : a < Real.sin (2 * (π / n))
  hoff : a + 2 * Real.sin (2 * (π / n)) < K
  hpoint : (a + 2 * Real.sin (2 * (π / n))) ^ 2 + 0.52 ^ 2 < s ^ 2

variable {n : ℕ} {s a K : ℝ}

theorem angle_bounds (hn : 7 ≤ n) : 0 < π / (n : ℝ) ∧ 2 * (π / (n : ℝ)) ≤ π / 2 := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have h := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 7) hn'
  exact ⟨by positivity, by linarith [Real.pi_pos]⟩

theorem cos_lower (hn : 7 ≤ n) : 0.9 < Real.cos (π / n) := by
  have h := Seven.Coeffs.theta_bounds.1
  change 1.246979603717467 < 2 * Real.cos (2 * π / 7) at h
  rw [show 2 * π / 7 = 2 * (π / 7) by ring, Real.cos_two_mul] at h
  have hc : 0 < Real.cos (π / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact lt_of_lt_of_le ((sq_lt_sq₀ (by norm_num) hc.le).mp (by linarith only [h]))
    (Real.cos_le_cos_of_nonneg_of_le_pi (angle_bounds hn).1.le (by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)))

theorem cos_double_lower (hn : 7 ≤ n) : 0.62 < Real.cos (2 * (π / n)) := by
  rw [Real.cos_two_mul]
  nlinarith [cos_lower hn]

private theorem sin_double_pos (hn : 7 ≤ n) : 0 < Real.sin (2 * (π / n)) := by
  obtain ⟨h, h'⟩ := angle_bounds hn
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private theorem make_bounds (hn : 7 ≤ n) (ha : 0 < a) (ha' : a < 1)
    (hK : 1 < K) (hKs : K < s) (hs : s ≤ 2)
    (hKcos : K < s * Real.cos (π / n))
    (h148 : 1.48 ^ 2 + a ^ 2 < s ^ 2)
    (hinner : a ^ 2 + 4 - 4 * a * Real.cos (π / n) < s ^ 2)
    (houter : 1 < K * Real.cos (2 * (π / n)))
    (htwo : 8 - 8 * Real.cos (2 * (π / n)) < K ^ 2)
    (hgap : a < Real.sin (2 * (π / n)))
    (hoff : a + 2 * Real.sin (2 * (π / n)) < K)
    (hpoint : (a + 2 * Real.sin (2 * (π / n))) ^ 2 + 0.52 ^ 2 < s ^ 2) :
    Bounds n s a K := by
  refine ⟨by omega, hn, ha, ha', hK, hKs, hs, hKcos, by linarith, h148, hinner,
    houter, htwo, ?_, hgap, hoff, hpoint⟩
  obtain ⟨h, h'⟩ := angle_bounds hn
  have hpos : 0 < Real.sin (π / n) := Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])
  rw [Real.sin_two_mul] at hgap
  nlinarith [Real.cos_le_one (π / n)]

/-- At order eight these bounds include the overlap threshold itself. -/
theorem bounds_eight_of_le (h : overlapSuperRadius 8 8 ≤ s) (h2 : s ≤ 2) :
    Bounds 8 s 0.15 1.70 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlo : 1.414 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hhi : √2 ≤ 1.4143 := by nlinarith
  rw [overlapSuperRadius_eight] at h
  have hs : 1.874 ≤ s := le_trans (b := √(12 - 6 * √2)) (by
    nlinarith [Real.sq_sqrt (show 0 ≤ 12 - 6 * √2 by linarith), Real.sqrt_nonneg (12 - 6 * √2)]) h
  have hc : 0.923 ≤ Real.cos (π / 8) := by
    rw [Real.cos_pi_div_eight]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 + √2 by positivity), Real.sqrt_nonneg (2 + √2)]
  rw [Real.cos_pi_div_eight] at hc
  apply make_bounds (by decide) (by norm_num) (by norm_num) (by norm_num) (by linarith) h2
  all_goals norm_num [show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  all_goals nlinarith

theorem bounds_eight (h : overlapSuperRadius 8 8 < s) (h2 : s ≤ 2) :
    Bounds 8 s 0.15 1.70 := bounds_eight_of_le h.le h2

/-- At order twelve the small margins already hold at the overlap threshold. -/
theorem bounds_twelve_of_le (h : overlapSuperRadius 12 12 ≤ s) (h2 : s ≤ 2) :
    Bounds 12 s 0.465 1.50 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hlo : 1.732 ≤ √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : √3 ≤ 1.732051 := by nlinarith
  rw [overlapSuperRadius_twelve] at h
  have hs : 1.559 ≤ s := le_trans (b := √(44 - 24 * √3)) (by
    nlinarith [Real.sq_sqrt (show 0 ≤ 44 - 24 * √3 by linarith), Real.sqrt_nonneg (44 - 24 * √3)]) h
  have hc : 0.965 ≤ Real.cos (π / 12) := by
    have hs' := Real.cos_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, Real.cos_pi_div_six] at hs'
    have hpos : 0 < Real.cos (π / 12) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith
  apply make_bounds (by decide) (by norm_num) (by norm_num) (by norm_num) (by linarith) h2
  all_goals norm_num [show 2 * (π / 12) = π / 6 by ring, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  all_goals nlinarith

theorem bounds_twelve (h : overlapSuperRadius 12 12 < s) (h2 : s ≤ 2) :
    Bounds 12 s 0.465 1.50 := bounds_twelve_of_le h.le h2

/-- At radius two different orders can use the same inner and intermediate radii. -/
theorem bounds_two (hn : 7 ≤ n) (ha : 0 < a) (ha' : a ≤ 0.01)
    (hα : a ≤ Real.sin (π / n)) : Bounds n 2 a 1.78 := by
  obtain ⟨h, h'⟩ := angle_bounds hn
  have hgap : a < Real.sin (2 * (π / n)) :=
    lt_of_le_of_lt hα (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h' (by linarith))
  have hc := cos_double_lower hn
  have hs : Real.sin (2 * (π / n)) < 0.79 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * (π / n))]
  apply make_bounds hn ha (by linarith) (by norm_num) (by norm_num) le_rfl
  all_goals nlinarith [cos_lower hn]

end TDCSG.Supercritical.Annulus
