/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Growth

/-!
# A supporting normal gives a jump of the completed word

If a nonzero normal scores the final centre strictly above every earlier
centre, the outward point of its circle passes all earlier tests and is a
discontinuity after the final test.
-/

@[expose] public section

namespace TDCSG.Exterior

/-- The outward radial point clears all earlier disks. -/
theorem jump_of_exposing_normal {n : ℕ} {r : ℝ} {w : List Letter} {l : Letter} {ν : ℂ}
    (hn : 1 < n) (hr : 0 < r) (hν : ν ≠ 0)
    (hw : ∀ c ∈ walls n w, (c * star ν).re < (pull n w l * star ν).re) :
    ∃ x, Active n r w x ∧ dist x (pull n w l) = r ∧
      ¬ ContinuousAt (run n r (w ++ [l])) x := by
  let u := ‖ν‖⁻¹ • ν
  have hp := norm_pos_iff.mpr hν
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  let p := pull n w l
  let x := p + r * u
  have hx : dist x p = r := by simp [x, dist_eq_norm, hu, abs_of_pos hr]
  have hact : Active n r w x := by
    apply active_iff.mpr
    intro c hc
    have hs (z : ℂ) : (z * star u).re = ‖ν‖⁻¹ * (z * star ν).re := by
      simp [u]
      ring
    have hlt : (c * star u).re < (p * star u).re := by
      rw [hs, hs]
      exact mul_lt_mul_of_pos_left (hw c hc) (by positivity)
    have he : (x * star u).re = (p * star u).re + r := by
      change ((p + r * u) * (starRingEnd ℂ) u).re = _
      rw [add_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      simp
    exact lt_of_lt_of_le (by linarith) ((projection_score hu).bound x c)
  exact ⟨x, hact, hx, discontinuous_snoc hn hr hact hx⟩

end TDCSG.Exterior
