/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Perimeter

/-!
# The projections of the fivefold necklace

The left pentagon contributes two lens corners, one axial vertex and two
vertices on the horizontal edges of the convex hull.
-/

@[expose] public section

open Real TDCSG.Supercritical TDCSG.Continuation

namespace TDCSG.Tensor

noncomputable section

local notation "θ" => (π / 5 : ℝ)
local notation "Q" => necklacePoint 5

/-- Half the length of either horizontal side. -/
def hexA : ℝ := (5 - √5) / 2

/-- Height of either upper vertex. -/
def hexB : ℝ := 2 * sin θ

/-- Horizontal displacement along a sloping side. -/
def hexC : ℝ := √5 - hexA

theorem hexA_pos : 0 < hexA := by
  unfold hexA
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem hexB_pos : 0 < hexB :=
  mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))

theorem hexC_pos : 0 < hexC := by
  unfold hexC hexA
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt_nonneg 5]

theorem hex_tan_le : tan θ ≤ hexB := by
  rw [tan_eq_sin_div_cos, div_eq_mul_inv]
  have hi : (cos θ)⁻¹ = √5 - 1 := by simpa using necklace_inner_five
  rw [hi, hexB, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])).le

/-- The five rotations, in clockwise order. -/
def hexVertex (k : Fin 5) : ℂ := (rotation 5 leftCenter)^[k.val] Q

private theorem projected (t : ℝ) (k : Fin 5) (u : ℝ)
    (hu : (1 - 2 * k.val : ℝ) * θ = u) :
    proj t (hexVertex k) =
      (-1 + (√5 - 1) * cos u) * cos t + (√5 - 1) * sin u * sin t := by
  have hi : (cos θ)⁻¹ = √5 - 1 := by simpa using necklace_inner_five
  have hc : (cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [cos_pi_div_five]; positivity)
  have hq : Q - leftCenter = ((cos θ)⁻¹ : ℝ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [necklacePoint, Nat.cast_ofNat, leftCenter, tan_eq_sin_div_cos, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_div, Complex.ofReal_inv]
    field_simp
    ring
  have he : hexVertex k = leftCenter + ((cos θ)⁻¹ : ℝ) * Complex.exp ((u : ℂ) * Complex.I) := by
    rw [hexVertex, iterate_rotation, hq, mul_left_comm, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← hu]
    congr 3
    push_cast
    ring
  rw [he, hi, Complex.exp_ofReal_mul_I, leftCenter]
  simp [proj, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem proj_hex_zero (t : ℝ) : proj t (hexVertex 0) = tan θ * sin t := by
  change proj t Q = _
  simp [necklacePoint, proj, -Complex.ofReal_tan]

theorem proj_hex_one (t : ℝ) : proj t (hexVertex 1) = -(tan θ * sin t) := by
  change proj t ((rotation 5 leftCenter)^[1] Q) = _
  rw [Necklace.necklacePoint_first le_rfl]
  simp [necklacePoint, proj, -Complex.ofReal_tan]

private theorem hex_real : -1 - (√5 - 1) * cos (2 * θ) = -hexA := by
  rw [cos_two_mul, cos_pi_div_five, hexA]
  have h := sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  linear_combination (-(√5 + 1) / 8) * h

private theorem hex_im : (√5 - 1) * sin (2 * θ) = hexB := by
  rw [sin_two_mul, cos_pi_div_five, hexB]
  linear_combination (sin θ / 2) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem proj_hex_two (t : ℝ) :
    proj t (hexVertex 2) = -(hexA * cos t + hexB * sin t) := by
  rw [projected t 2 (2 * θ - π) (by norm_num; ring), cos_sub_pi, sin_sub_pi, mul_neg,
    ← sub_eq_add_neg, hex_real, mul_neg, hex_im]
  ring

theorem proj_hex_three (t : ℝ) : proj t (hexVertex 3) = -(√5 * cos t) := by
  rw [projected t 3 (-π) (by norm_num; ring), cos_neg, sin_neg, cos_pi, sin_pi]
  ring

theorem proj_hex_four (t : ℝ) :
    proj t (hexVertex 4) = -(hexA * cos t - hexB * sin t) := by
  rw [projected t 4 (-(2 * θ + π)) (by norm_num; ring), cos_neg, sin_neg, cos_add_pi,
    sin_add_pi, neg_neg, mul_neg, ← sub_eq_add_neg, hex_real, hex_im]
  ring

end

end TDCSG.Tensor
