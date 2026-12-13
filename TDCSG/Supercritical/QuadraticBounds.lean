/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.QuadraticLower
public import TDCSG.Supercritical.QuadraticOverlap
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# The inverse-square scale for the first and overlap radii

Both excesses over one have order `1 / (min m n) ^ 2` as the orders tend independently
to infinity. The constants are uniform in the ratio between the orders.
-/

public section

open Asymptotics Filter

namespace TDCSG.Supercritical

/-- Explicit two-sided estimates for the first and overlap thresholds. -/
theorem quadratic_thresholds {m n : ℕ} (hm : 110 ≤ m) (hn : 110 ≤ n) :
    1 + 2 / (min m n : ℕ) ^ 2 < firstRadius m n ∧
    firstRadius m n ≤ overlapSuperRadius m n ∧
    overlapSuperRadius m n ≤ 1 + 20000 / (min m n : ℕ) ^ 2 :=
  ⟨quadratic_lt_firstRadius (by omega) (by omega),
    firstRadius_le_overlapSuperRadius (admissible_of_seven_le (by omega) (by omega)),
    overlapSuperRadius_le_quadratic hm hn⟩

private theorem isTheta_of_threshold_bounds (R : ℕ → ℕ → ℝ)
    (hR : ∀ m n, 110 ≤ m → 110 ≤ n →
      1 + 2 / (min m n : ℕ) ^ 2 < R m n ∧ R m n ≤ 1 + 20000 / (min m n : ℕ) ^ 2) :
    (fun k : ℕ × ℕ ↦ R k.1 k.2 - 1) =Θ[atTop]
      (fun k : ℕ × ℕ ↦ (1 : ℝ) / (min k.1 k.2 : ℕ) ^ 2) := by
  have h : ∀ᶠ k : ℕ × ℕ in atTop,
      2 * ‖(1 : ℝ) / (min k.1 k.2 : ℕ) ^ 2‖ ≤ ‖R k.1 k.2 - 1‖ ∧
      ‖R k.1 k.2 - 1‖ ≤ 20000 * ‖(1 : ℝ) / (min k.1 k.2 : ℕ) ^ 2‖ := by
    filter_upwards [eventually_ge_atTop (110, 110)] with k hk
    obtain ⟨hl, hu⟩ := hR k.1 k.2 hk.1 hk.2
    have hp : 0 ≤ R k.1 k.2 - 1 := by
      linarith [show 0 ≤ (2 : ℝ) / (min k.1 k.2 : ℕ) ^ 2 by positivity]
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (by positivity)]
    simp only [div_eq_mul_inv] at hl hu ⊢
    constructor <;> linarith
  exact ⟨isBigO_iff.mpr ⟨20000, h.mono fun _ hk ↦ hk.2⟩,
    isBigO_iff.mpr ⟨1 / 2, h.mono fun _ hk ↦ by linarith [hk.1]⟩⟩

/-- The first infinite orbit appears at an inverse-square margin above tangency. -/
theorem firstRadius_sub_one_isTheta :
    (fun k : ℕ × ℕ ↦ firstRadius k.1 k.2 - 1) =Θ[atTop]
      (fun k : ℕ × ℕ ↦ (1 : ℝ) / (min k.1 k.2 : ℕ) ^ 2) := by
  apply isTheta_of_threshold_bounds
  intro m n hm hn
  obtain ⟨hl, he, hu⟩ := quadratic_thresholds hm hn
  exact ⟨hl, he.trans hu⟩

/-- Universal infinitude in the overlap has the same inverse-square scale. -/
theorem overlapSuperRadius_sub_one_isTheta :
    (fun k : ℕ × ℕ ↦ overlapSuperRadius k.1 k.2 - 1) =Θ[atTop]
      (fun k : ℕ × ℕ ↦ (1 : ℝ) / (min k.1 k.2 : ℕ) ^ 2) := by
  apply isTheta_of_threshold_bounds
  intro m n hm hn
  obtain ⟨hl, he, hu⟩ := quadratic_thresholds hm hn
  exact ⟨hl.trans_le he, hu⟩

end TDCSG.Supercritical
