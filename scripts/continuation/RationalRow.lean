/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.RationalRowCollision
import TDCSG.Continuation.DigitNormMixed

/-!
# One rational observation and its controls

Build the two imports and run `lake env lean scripts/continuation/RationalRow.lean`.
-/

open TDCSG.Continuation.DigitNorm TDCSG.Continuation.RationalRow
open TDCSG.Continuation.ThermalCover

noncomputable section

/-- The modulus-one row keeps every coefficient, including every even coefficient. -/
private theorem principal_diff :
    (1 : DirichletCharacter ℂ 1) (↑(2 : ℕ)) ≠ (1 : DirichletCharacter ℂ 2) (↑(2 : ℕ)) := by
  rw [MulChar.one_apply (by decide : IsUnit (↑(2 : ℕ) : ZMod 1)),
    MulChar.map_nonunit _ (by decide : ¬IsUnit (↑(2 : ℕ) : ZMod 2))]
  exact one_ne_zero

example : kernel (1 : DirichletCharacter ℂ 1) (1 / 2) ≠
    kernel (1 : DirichletCharacter ℂ 2) (1 / 2) := by
  intro h
  apply principal_diff
  apply (kernel_eq_iff _ _ (q := 1 / 2) (by norm_num) (by norm_num)).mp _ 2
  simpa using h

example : (∑' n : ℕ, (1 : DirichletCharacter ℂ 1) (↑(n + 1 : ℕ)) * (2 / 3 : ℂ) ^ (n + 1)) ≠
    ∑' n : ℕ, (1 : DirichletCharacter ℂ 2) (↑(n + 1 : ℕ)) * (2 / 3 : ℂ) ^ (n + 1) := by
  intro h
  apply principal_diff
  apply (series_eq_iff _ _ (q := 2 / 3) (by norm_num) (by norm_num)).mp _ 2
  simpa using h

example {q : ℚ} (hq : 0 < q) (hq' : q < 1) :
    kernel (1 : DirichletCharacter ℂ 2) q = kernel (1 : DirichletCharacter ℂ 4) q := by
  apply (kernel_eq_iff _ _ hq hq').mpr
  intro n
  have hu : IsUnit (n : ZMod 4) ↔ IsUnit (n : ZMod 2) := by
    rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_pow_right_iff (by decide : 0 < 2) n 2
  by_cases h : IsUnit (n : ZMod 2)
  · rw [MulChar.one_apply h, MulChar.one_apply (hu.mpr h)]
  rw [MulChar.map_nonunit _ h, MulChar.map_nonunit _ (mt hu.mp h)]

private def alt (i : ZMod 2) : ℂ := if i = 1 then 1 else -1
private def evens (i : ZMod 2) : ℂ := if i = 1 then 0 else 1

/-- Distinct digit rows without the character laws can agree at one half. -/
example : alt 1 ≠ evens 1 ∧ kernel alt (1 / 2) = 1 / 3 ∧ kernel evens (1 / 2) = 1 / 3 := by
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hx := period_kernel alt (dvd_refl 2) hz
  have hy := period_kernel evens (dvd_refl 2) hz
  norm_num [block, Finset.sum_range_succ, alt, evens, show (2 : ZMod 2) = 0 by decide] at hx hy
  refine ⟨by norm_num [alt, evens], ?_, ?_⟩
  · linear_combination -4 / 3 * hx
  · linear_combination -4 / 3 * hy

example : kernel alt (↑(2 / 3 : ℚ)) ≠ kernel evens (↑(2 / 3 : ℚ)) := by
  intro h
  have hx (i : ZMod 2) : Digit (alt i) := by
    unfold alt
    split
    · exact Digit.one
    · exact Digit.one.neg
  have hy (i : ZMod 2) : Digit (evens i) := by
    unfold evens
    split
    · exact Digit.zero
    · exact Digit.one
  have he := digit_kernel alt evens hx hy (by norm_num) (by norm_num) (by norm_num) h 1
  norm_num [alt, evens] at he

example : ∃ t : ℝ, 1 / 2 < t ∧ t < 9 / 10 ∧
    ¬Function.Injective (fun x : DirichletCharacter ℂ 24 ↦ kernel x t) := by
  obtain ⟨x, y, t, ht, ht', hxy, he⟩ := level_collision
  exact ⟨t, ht, ht', fun hinj ↦ hxy (congrArg (fun χ : DirichletCharacter ℂ 24 ↦ χ 5) (hinj he))⟩

#print axioms integral_last
#print axioms block_rigid
#print axioms reflected_rigid
#print axioms mixed_lower_bound
#print axioms half_rigid
#print axioms period_kernel
#print axioms digit_kernel
#print axioms kernel_eq_iff
#print axioms kernel_injective
#print axioms series_eq_iff
#print axioms cubic_collision
#print axioms level_collision

end
