/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.HexagonWidth
public import TDCSG.Tensor.Stadium

/-!
# Orbit weights of the fivefold upper corner

The strict sample has a hexagonal convex hull. Its sloping sides have
the pentagon edge length. The closed and hull orbits have the stadium
value by density.
-/

@[expose] public section

open Real MeasureTheory TDCSG.Supercritical TDCSG.Continuation TDCSG.CriticalRadius

namespace TDCSG.Tensor

private theorem hex_edge_norm {z : ℂ} (hr : z.re = hexC) (hi : z.im ^ 2 = hexB ^ 2) :
    ‖z‖ = 2 * tan (π / 5) := by
  have hp : 0 ≤ tan (π / 5) := tan_nonneg_of_nonneg_of_le_pi_div_two
    (by positivity) (by linarith [pi_pos])
  have hc : cos (π / 5) ≠ 0 := by rw [cos_pi_div_five]; positivity
  have ht : 1 + tan (π / 5) ^ 2 = (√5 - 1) ^ 2 := by
    have h : (cos (π / 5))⁻¹ = √5 - 1 := by simpa using necklace_inner_five
    rw [← h, inv_pow, ← inv_one_add_tan_sq hc, inv_inv]
  have he := Complex.sq_norm_sub_sq_re z
  rw [hr, hi, hexC, hexB, hexA, mul_pow, sin_sq_eq_half_sub, cos_two_mul,
    cos_pi_div_five] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Half the perimeter of the strict necklace. -/
theorem delta_necklace :
    delta fiveNecklace_finite.toFinset = 5 - √5 + 4 * tan (π / 5) := by
  let u : ℂ := ⟨hexC, hexB⟩
  let v : ℂ := ⟨hexC, -hexB⟩
  have hu : ‖u‖ = 2 * tan (π / 5) := hex_edge_norm rfl rfl
  have hv : ‖v‖ = 2 * tan (π / 5) := hex_edge_norm rfl (neg_sq _)
  have hc : (∫ t in (0 : ℝ)..π, |cos t|) = 2 := by simpa [proj] using integral_abs_proj 1
  have hw (t : ℝ) : width fiveNecklace_finite.toFinset t =
      2 * hexA * |cos t| + |proj t u| + |proj t v| := by
    simp [width_necklace, proj, u, v, sub_eq_add_neg]
  have h₁ : IntervalIntegrable (fun t ↦ 2 * hexA * |cos t|) volume (0 : ℝ) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ (z : ℂ) : IntervalIntegrable (fun t ↦ |proj t z|) volume (0 : ℝ) π :=
    Continuous.intervalIntegrable (by unfold proj; fun_prop) _ _
  simp_rw [delta, hw]
  rw [intervalIntegral.integral_add (h₁.add (h₂ u)) (h₂ v),
    intervalIntegral.integral_add h₁ (h₂ u), intervalIntegral.integral_const_mul, hc,
    integral_abs_proj, integral_abs_proj, hu, hv, hexA]
  ring

/-- The strict orbit has the hexagon value. -/
theorem orbitWeight_strict_five :
    orbitWeight (strictOrbit 5 (necklaceRadius 5) (necklacePoint 5)) =
      5 - √5 + 4 * tan (π / 5) := by
  rw [five_strictOrbit_corner, ← fiveNecklace_finite.coe_toFinset, orbitWeight_finset,
    delta_necklace]

/-- All three supremal sample weights at the fivefold upper corner. -/
theorem five_weights : FiveWeights :=
  ⟨orbitWeight_strict_five, orbitWeight_closed_five, orbitWeight_hull_five⟩

end TDCSG.Tensor
