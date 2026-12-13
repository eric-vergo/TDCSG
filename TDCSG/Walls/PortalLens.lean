/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five

/-!
# Quantitative localization in the critical lens

For a neighbouring fifth root `u`, the right tip of the critical lens is
`1 + (1 / 2 - (φ - 1) / 2) * u`. The squared distance of a lens point from
this tip is at most twice its real-coordinate deficit. Thus a crossing with
another available step and a sufficiently small deficit must be near one
of the two tips. The other two nontrivial fifth roots are too far left.
-/

@[expose] public section

open Complex TDCSG.CriticalRadius
open scoped Real goldenRatio

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

/-- The extreme point of the lens in directions `1` and `4`. -/
noncomputable def portalTip (j : Fin 5) : ℂ :=
  1 + ((1 / 2 - (φ - 1) / 2 : ℝ) : ℂ) * dir j

private theorem critical_sq : R ^ 2 = 3 + φ := by
  rw [criticalRadius_five, Real.sq_sqrt (by linarith [Real.goldenRatio_pos])]

/-- Keeping the squared remainder in the lens estimate bounds the entire
distance to the tip by the real-coordinate deficit. -/
theorem portalTip_dist_sq_le {v : ℂ} {j : Fin 5} (hj : (dir j).re = (φ - 1) / 2)
    (hv : ‖v‖ ≤ R / 2) (hu : ‖v - dir j‖ ≤ R / 2) :
    ‖v - portalTip j‖ ^ 2 ≤ 2 * ((2 * φ + 1) / 4 - v.re) := by
  let t : ℝ := 1 / 2 - (φ - 1) / 2
  have ht : 0 ≤ t := by unfold t; linarith [Real.goldenRatio_lt_two]
  have hs : 0 ≤ 1 - t := by unfold t; linarith [Real.one_lt_goldenRatio]
  have he : (1 - t) * ‖v‖ ^ 2 + t * ‖v - dir j‖ ^ 2 =
      ‖v - portalTip j‖ ^ 2 + 2 * v.re - 1 - 2 * t * (dir j).re +
        (t - t ^ 2) * ‖dir j‖ ^ 2 := by
    have expand (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      linarith [sq_norm_sub_sq_re z]
    simp only [expand, portalTip, sub_re, sub_im, add_re, add_im, one_re, one_im, mul_re,
      mul_im, ofReal_re, ofReal_im, t]
    ring
  have hbound := add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) hs)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) ht)
  rw [he, norm_dir, hj, ← add_mul, sub_add_cancel, one_mul, div_pow, critical_sq] at hbound
  unfold t at hbound
  nlinarith only [hbound, Real.goldenRatio_sq]

/-- A second neighbour near the extremal real coordinate must be in
direction `1` or `4`, and the vertex must be near its corresponding tip. -/
theorem near_portalTip {ε : ℝ} (hε : 0 < ε) {v : ℂ} {j : Fin 5} (hj : j ≠ 0)
    (hv : ‖v‖ ≤ R / 2) (hu : ‖v - dir j‖ ≤ R / 2)
    (hx : (2 * φ + 1) / 4 - min (1 / 8) (ε ^ 2 / 2) < v.re) :
    (j = 1 ∨ j = 4) ∧ ‖v - portalTip j‖ < ε := by
  have hφ : 3 / 2 < φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hn : (dir j).re ≠ -φ / 2 := by
    intro he
    have hr : R < 3 := by nlinarith [critical_sq, Real.goldenRatio_lt_two]
    have hm := (re_le_norm (v - dir j)).trans hu
    rw [sub_re, he] at hm
    linarith [min_le_left (1 / 8) (ε ^ 2 / 2)]
  refine ⟨?_, ?_⟩
  · fin_cases j
    · exact (hj rfl).elim
    · exact .inl rfl
    · exact (hn re_zeta_sq).elim
    · exact (hn re_zeta_pow_three).elim
    · exact .inr rfl
  · have hsq := portalTip_dist_sq_le ((re_dir_of_ne_zero hj).resolve_right hn) hv hu
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by
      linarith [min_le_right (1 / 8) (ε ^ 2 / 2)])

end TDCSG.Five.Label
