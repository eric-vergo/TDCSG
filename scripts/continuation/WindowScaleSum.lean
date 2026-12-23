/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# A transcendental sum of normalized return distances

The index selects scales of an algebraic contraction at order seven.
Each selected endpoint is nonzero and reached by a strict motion of
the same primitive slope.
-/

open TDCSG TDCSG.Continuation TDCSG.CriticalRadius Polynomial

namespace WindowScaleSum

local notation "u" => Letter.factor 7 Letter.a

/-- Use the powers indexed by `5 * 7 ^ j` of a single contraction. -/
theorem reading :
    ∃ c : ℂ, IsAlgebraic ℚ c ∧ 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      ∃ y : ℕ → ℂ, (∀ j, y j = c ^ (5 * 7 ^ j) * (1 - u) ∧ y j ≠ 0 ∧
        ∃ a : Motion 7 2 0 (y j), a.slope = u) ∧
      ∃ t : ℝ, HasSum (fun j ↦ ‖y j‖ / ‖1 - u‖) t ∧ Transcendental ℚ t := by
  obtain ⟨c, ha, hp, hlt, hc⟩ := ReturnGermLimit.seven_scales (s := 2) (by norm_num)
  have hroot := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  have hu : 1 - u ≠ 0 := sub_ne_zero.mpr (hroot.ne_one (by decide)).symm
  refine ⟨c, ha, hp, hlt, fun j ↦ c ^ (5 * 7 ^ j) * (1 - u), fun j ↦
    ⟨rfl, mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hp)) hu, hc _ hroot.pow_eq_one _⟩,
    Mahler.weighted 7 (X ^ 5) ‖c‖, ?_, ?_⟩
  · apply (Mahler.hasSum_weighted (by decide : 2 ≤ 7)
      (r := X ^ 5) (by simp [coeff_X_pow])
      (by simpa [Real.norm_of_nonneg hp.le] using hlt)).congr_fun
    intro j
    simp [norm_pow, norm_ne_zero_iff.mpr hu, mul_comm 5, pow_mul]
  intro h
  have ht := (Mahler.isAlgebraic_weighted_iff_chainTest (by decide : 2 ≤ 7)
    (r := X ^ 5) (by simp [coeff_X_pow]) ⟨hp, hlt⟩ (IntervalWalk.isAlgebraic_norm ha)).mp h
  have he := (Mahler.chainTest_eq_true_iff (by decide : 2 ≤ 7)).mp ht 5 (by decide) (by decide)
  simp [Mahler.chainCoeff_X_pow_of_not_dvd (by decide : ¬ 7 ∣ 5)] at he

#print axioms reading

end WindowScaleSum
