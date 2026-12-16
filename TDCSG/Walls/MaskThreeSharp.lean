/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskPowerLower
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Sharpness on unevenly spaced taps -/

namespace TDCSG.Walls.MaskThree

open Finset

private theorem taps_two : MaskPower.taps 2 = ({0, 1, 2} : Finset ℂ) := by
  have ht : range (2 + 1) = ({0, 1, 2} : Finset ℕ) := by decide
  rw [MaskPower.taps, ht]
  simp

private theorem second_difference (c : ℂ → ℂ) (z : ℂ) :
    MaskPower.mask (MaskPower.taps 2) (MaskPower.weight 2) c z =
      c z - 2 * c (z - 1) + c (z - 2) := by
  have ha : (0 : ℂ) ∉ ({1, 2} : Finset ℂ) := by norm_num
  simp only [MaskPower.mask, taps_two, sum_insert ha, sum_pair (by norm_num : (1 : ℂ) ≠ 2),
    MaskPower.weight]
  norm_num [Nat.choose]
  ring

/-- Factoring the mask on positions zero, one and three through a second difference. -/
public theorem skipped_residual {c : ℂ → ℂ} {ε : ℝ}
    (he : ∀ z, ‖MaskPower.mask (MaskPower.taps 2) (MaskPower.weight 2) c z‖ ≤ ε) (z : ℂ) :
    ‖2 * c z - 3 * c (z - 1) + c (z - 3)‖ ≤ 3 * ε := by
  let D := MaskPower.mask (MaskPower.taps 2) (MaskPower.weight 2) c
  have h : 2 * c z - 3 * c (z - 1) + c (z - 3) = 2 * D z + D (z - 1) := by
    simp only [D, second_difference, show z - 1 - 1 = z - 2 by ring,
      show z - 1 - 2 = z - 3 by ring]
    ring
  rw [h]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  unfold D
  linarith only [he z, he (z - 1)]

private theorem skipped_witness {p : ℕ} (hp : p < 3) {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ 0 < ε ∧
      (∀ z, ‖2 * c z - 3 * c (z - 1) + c (z - 3)‖ ≤ 3 * ε) ∧
      K * (4 * ε) < ‖c 0‖ ^ p := by
  obtain ⟨c, ε, hfin, hc, hm, he, hlow⟩ :=
    MaskPower.lower (p := 2) (n := 2) le_rfl (show 0 < 4 * K by positivity)
  have h₀ : 0 ≤ ε := (norm_nonneg _).trans (he 0)
  have hε : 0 < ε := by
    by_contra! h
    have hz : ∀ z, MaskPower.mask (MaskPower.taps 2) (MaskPower.weight 2) c z = 0 := fun z ↦
      norm_le_zero_iff.mp ((he z).trans h)
    obtain ⟨_, hmem, hw, _⟩ := MaskPower.taps_spec 2
    have hc₀ := MaskPower.cancel hmem (by rw [hw]; exact one_ne_zero) hc hz 0
    rw [hc₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hlow
    exact (not_lt_of_ge (by positivity)) hlow
  have hone : ‖c 0‖ ≤ 1 := (hc.norm.le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans hm
  refine ⟨c, ε, hfin, hc, hm, hε, skipped_residual he, ?_⟩
  rw [mul_comm (4 : ℝ) K, mul_assoc] at hlow
  exact hlow.trans_le (pow_le_pow_of_le_one (norm_nonneg _) hone (by omega))

/-- The fixed tap positions 0, 1, 3 and weights 2, -3, 1 defeat every
natural exponent below three, even on finite inputs with mass at most one. -/
public theorem skipped_lower {p : ℕ} (hp : p < 3) {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖2 * c z - 3 * c (z - 1) + c (z - 3)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ p := by
  obtain ⟨c, ε, hfin, hc, hm, hε, he, hlow⟩ := skipped_witness hp hK
  exact ⟨c, 3 * ε, hfin, hc, hm, he,
    (mul_le_mul_of_nonneg_left (by linarith only [hε]) hK.le).trans_lt hlow⟩

/-- Uniform exponents below three fail even when the three magnitudes satisfy
strict triangle inequalities. The positions stay fixed while the weights vary. -/
public theorem strict_triangle_skipped_lower {p : ℕ} (hp : p < 3) {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε η : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ 0 < η ∧ η < 1 ∧
      (∀ z, ‖2 * c z - (3 - (η : ℂ)) * c (z - 1) + c (z - 3)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ p := by
  obtain ⟨c, ε, hfin, hc, hm, hε, he, hlow⟩ := skipped_witness hp hK
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hηε : η ≤ ε := min_le_left ..
  refine ⟨c, 4 * ε, η, hfin, hc, hm, hη, (min_le_right ..).trans_lt ?_, ?_, hlow⟩
  · norm_num
  intro z
  have hz : ‖c (z - 1)‖ ≤ 1 := (hc.norm.le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans hm
  rw [show 2 * c z - (3 - (η : ℂ)) * c (z - 1) + c (z - 3) =
    (2 * c z - 3 * c (z - 1) + c (z - 3)) + (η : ℂ) * c (z - 1) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have hηz := mul_le_of_le_one_right hη.le hz
  linarith only [he z, hηz, hηε]

end TDCSG.Walls.MaskThree
