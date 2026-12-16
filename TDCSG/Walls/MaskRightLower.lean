/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskPowerLower

/-!
# A fixed right isosceles mask with no linear estimate
-/

namespace TDCSG.Walls.MaskRight

open Finset

/-- A fixed mask with moduli `1, 1, √2` at sites `1, 3, 0` has no
linear bound at mass budget one, even for finite signals. -/
public theorem fixed_lower :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ α + β = ((Real.sqrt 2 : ℝ) : ℂ) ∧
      ∀ K : ℝ, 0 < K → ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧
        Summable c ∧ (∑' z, ‖c z‖) ≤ 1 ∧
        (∀ z, ‖α * c (z - 1) + β * c (z - 3) - ((Real.sqrt 2 : ℝ) : ℂ) * c z‖ ≤ ε) ∧
        K * ε < ‖c 0‖ := by
  let s : ℂ := (Real.sqrt 2 : ℝ)
  have hs : ‖s‖ = Real.sqrt 2 := by simp [s, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs' : 0 < Real.sqrt 2 := by positivity
  have hs₀ : s ≠ 0 := norm_pos_iff.mp (hs ▸ hs')
  have hsq : s ^ 2 = 2 := by
    dsimp only [s]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  let α := (1 + Complex.I) / s
  let β := (1 - Complex.I) / s
  have ha : ‖α‖ = 1 := by
    dsimp only [α]
    rw [norm_div, hs, div_eq_one_iff_eq hs'.ne']
    rw [← Real.sqrt_sq (norm_nonneg (1 + Complex.I))]
    congr 1
    norm_num [Complex.sq_norm, Complex.normSq_apply]
  have hb : ‖β‖ = 1 := by
    dsimp only [β]
    rw [norm_div, hs, div_eq_one_iff_eq hs'.ne']
    rw [← Real.sqrt_sq (norm_nonneg (1 - Complex.I))]
    congr 1
    norm_num [Complex.sq_norm, Complex.normSq_apply]
  have hsum : α + β = s := by
    dsimp only [α, β]
    field_simp
    linear_combination -hsq
  refine ⟨α, β, ha, hb, hsum, fun K hK ↦ ?_⟩
  obtain ⟨c, ε, hfin, hc, hm, he, hl⟩ :=
    MaskPower.lower (p := 1) (n := 1) le_rfl (show 0 < K * 4 by positivity)
  have h (z : ℂ) : ‖c z - c (z - 1)‖ ≤ ε := by
    have ht : MaskPower.taps 1 = ({0, 1} : Finset ℂ) := by
      rw [MaskPower.taps, show range (1 + 1) = ({0, 1} : Finset ℕ) by decide]
      simp
    simpa [ht, MaskPower.mask, MaskPower.weight, sub_eq_add_neg] using he z
  refine ⟨c, 4 * ε, hfin, hc, hm, ?_, by simpa only [mul_assoc, pow_one] using hl⟩
  intro z
  change ‖α * c (z - 1) + β * c (z - 3) - s * c z‖ ≤ _
  have hid : α * c (z - 1) + β * c (z - 3) - s * c z =
      -(α * (c z - c (z - 1)) +
        β * ((c z - c (z - 1)) + (c (z - 1) - c (z - 2)) + (c (z - 2) - c (z - 3)))) := by
    linear_combination c z * hsum
  rw [hid, norm_neg]
  have h₁ := h (z - 1)
  have h₂ := h (z - 2)
  rw [show z - 1 - 1 = z - 2 by ring] at h₁
  rw [show z - 2 - 1 = z - 3 by ring] at h₂
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, ha, hb, one_mul, one_mul]
  have hsum' : ‖(c z - c (z - 1)) + (c (z - 1) - c (z - 2)) + (c (z - 2) - c (z - 3))‖ ≤
      ‖c z - c (z - 1)‖ + ‖c (z - 1) - c (z - 2)‖ + ‖c (z - 2) - c (z - 3)‖ :=
    (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  linarith only [h z, h₁, h₂, hsum']

end TDCSG.Walls.MaskRight
