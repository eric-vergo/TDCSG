/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RationalRow
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Real collisions of ordinary character series

The rationality hypothesis cannot simply be omitted. An even and an odd quadratic
character collide at a real cubic root. A second pair collides within level 24.
-/

@[expose] public section

namespace TDCSG.Continuation.RationalRow

open ThermalCover

noncomputable section

private def three : DirichletCharacter ℤ 3 where
  toFun i := if i.val = 1 then 1 else if i.val = 2 then -1 else 0
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

private def liftSign {N : ℕ} (χ : DirichletCharacter ℤ N) : DirichletCharacter ℂ N :=
  χ.ringHomComp (Int.castRingHom ℂ)

private theorem row_sign {N : ℕ} (χ : DirichletCharacter ℤ N) (i : ℕ) :
    row (liftSign χ) i = (χ (↑(i + 1 : ℕ)) : ℂ) := rfl

private theorem three_block (z : ℂ) : block (row (liftSign three)) z 3 = 1 - z := by
  simp only [block, Finset.sum_range_succ, Finset.sum_range_zero, row_sign]
  rw [show three (↑(0 + 1 : ℕ)) = 1 from rfl, show three (↑(1 + 1 : ℕ)) = -1 from rfl,
    show three (↑(2 + 1 : ℕ)) = 0 from rfl]
  norm_num
  ring

private theorem eight_block (z : ℂ) :
    block (row (liftSign ZMod.χ₈)) z 8 = (1 - z ^ 2) * (1 - z ^ 4) := by
  simp only [block, Finset.sum_range_succ, Finset.sum_range_zero, row_sign,
    ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num
  ring

private theorem denom_ne_zero {z : ℂ} (hz : ‖z‖ < 1) {N : ℕ} [NeZero N] :
    1 - z ^ N ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have ht := congrArg norm h
  rw [norm_one, norm_pow] at ht
  exact (pow_lt_one₀ (norm_nonneg z) hz (NeZero.ne N)).ne ht.symm

/-- The moduli eight and three give different rows with equal values at a cubic root. -/
theorem cubic_collision :
    ∃ (x : DirichletCharacter ℂ 8) (y : DirichletCharacter ℂ 3) (t : ℝ),
      1 / 2 < t ∧ t < 1 ∧ 1 - t ^ 2 - 2 * t ^ 3 = 0 ∧ x 2 ≠ y 2 ∧ kernel x t = kernel y t := by
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Ioo' (a := (1 / 2 : ℝ)) (b := 1)
    (f := fun t ↦ 1 - t ^ 2 - 2 * t ^ 3) (by norm_num) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Ioo _ _ from by norm_num)
  refine ⟨liftSign ZMod.χ₈, liftSign three, t, ht, ht', he, ?_, ?_⟩
  · change ((0 : ℤ) : ℂ) ≠ ((-1 : ℤ) : ℂ)
    norm_num
  have hz : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hc : 1 - (t : ℂ) ^ 2 - 2 * t ^ 3 = 0 := by exact_mod_cast he
  apply mul_left_cancel₀ (mul_ne_zero (denom_ne_zero (N := 3) hz) (denom_ne_zero (N := 8) hz))
  rw [mul_assoc, ← period_kernel _ (dvd_refl 8) hz, mul_comm (1 - (t : ℂ) ^ 3) (1 - (t : ℂ) ^ 8),
    mul_assoc, ← period_kernel _ (dvd_refl 3) hz]
  change _ * (_ * block (row (liftSign ZMod.χ₈)) _ 8) =
    _ * (_ * block (row (liftSign three)) _ 3)
  rw [eight_block, three_block]
  linear_combination (t : ℂ) ^ 2 * (1 - t) * (1 - t ^ 4) * hc

private def first (i : ℕ) : ℤ :=
  if i = 1 ∨ i = 5 ∨ i = 19 ∨ i = 23 then 1
  else if i = 7 ∨ i = 11 ∨ i = 13 ∨ i = 17 then -1 else 0

private def second (i : ℕ) : ℤ :=
  if i = 1 ∨ i = 7 ∨ i = 13 ∨ i = 19 then 1
  else if i = 5 ∨ i = 11 ∨ i = 17 ∨ i = 23 then -1 else 0

private def firstChar : DirichletCharacter ℤ 24 where
  toFun i := first i.val
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

private def secondChar : DirichletCharacter ℤ 24 where
  toFun i := second i.val
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

private theorem difference_block (z : ℂ) :
    block (row (liftSign firstChar)) z 24 - block (row (liftSign secondChar)) z 24 =
    2 * z ^ 4 * (1 - z ^ 2 - z ^ 8 + z ^ 18) := by
  have h₁ (i : ℕ) : firstChar i = first (i % 24) := by
    change first (i : ZMod 24).val = _
    rw [ZMod.val_natCast]
  have h₂ (i : ℕ) : secondChar i = second (i % 24) := by
    change second (i : ZMod 24).val = _
    rw [ZMod.val_natCast]
  simp only [block, Finset.sum_range_succ, Finset.sum_range_zero, row_sign, h₁, h₂]
  norm_num [first, second]
  ring

/-- Two different characters of level 24 agree at a real point in the open disk. -/
theorem level_collision :
    ∃ (x y : DirichletCharacter ℂ 24) (t : ℝ),
      1 / 2 < t ∧ t < 9 / 10 ∧ x 5 ≠ y 5 ∧ kernel x t = kernel y t := by
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Ioo' (a := (1 / 2 : ℝ)) (b := 9 / 10)
    (f := fun t ↦ 1 - t ^ 2 - t ^ 8 + t ^ 18) (by norm_num) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Ioo _ _ from by norm_num)
  refine ⟨liftSign firstChar, liftSign secondChar, t, ht, ht', ?_, ?_⟩
  · change ((1 : ℤ) : ℂ) ≠ ((-1 : ℤ) : ℂ)
    norm_num
  have hz : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hc : 1 - (t : ℂ) ^ 2 - t ^ 8 + t ^ 18 = 0 := by exact_mod_cast he
  have hb := difference_block t
  rw [hc, mul_zero, sub_eq_zero] at hb
  apply mul_left_cancel₀ (denom_ne_zero (N := 24) hz)
  rw [← period_kernel _ (dvd_refl 24) hz, ← period_kernel _ (dvd_refl 24) hz]
  exact congrArg ((t : ℂ) * ·) hb

end

end TDCSG.Continuation.RationalRow
