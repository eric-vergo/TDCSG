/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.SpinOdds

/-!
# Exterior spin odds, downstream checks

Run `lake env lean scripts/walls/SpinOdds.lean`.
-/

open TDCSG TDCSG.Exterior TDCSG.Exterior.SpinOdds TDCSG.Continuation.ThermalCover ZMod
open scoped Real

noncomputable section

private theorem left_positive : Positive .aInv := .inl rfl

example :
    let z := point Letter.a.center 1 1 1
    run 5 1 [.a] z = z ∧ carry 5 1 [.a] z 1 = 1 := by
  exact inactive 5 1 (l := .a) (distance _ norm_one zero_le_one norm_one).le

example :
    let z := point Letter.aInv.center 1 2 1
    let w := List.replicate 5 Letter.aInv
    Active 5 1 w z ∧ run 5 1 w z = z ∧ carry 5 1 w z 1 = -1 := by
  simpa [left_positive.turn, point] using
    repeat_step 5 .aInv norm_one norm_one zero_le_one (by norm_num : (1 : ℝ) < 2) 5

example : half 5 .a ^ 4 = -half 5 .aInv :=
  left_positive.inverse_sign (N := 5)

example (t : unitInterval) (x : ℂ) :
    arc x (π / 5) t ^ 10 = arc (x ^ 10) (2 * π) t ∧
    arc x (-(π / 5)) t ^ 10 = arc (x ^ 10) (-(2 * π)) t := by
  constructor
  · simpa [angleStep] using winding (N := 5) .aInv x 1 t
  · simpa [angleStep] using winding (N := 5) .a x 1 t

example (x : ℂ) (hx : ‖x‖ < 1) :
    Reads five x (purePhases 10) ∧ ¬ Reads five x (purePhases 5) := by
  rw [degree five_primitive ⟨2, rfl⟩ hx, degree five_primitive ⟨2, rfl⟩ hx]
  decide

example (x : ℂ) (hx : ‖x‖ < 1) :
    Reads five x ((fun j ↦ -stdAddChar j) '' ({1, 3, 7, 9} : Set (ZMod 10))) ∧
    ¬ Reads five x ((fun j ↦ -stdAddChar j) '' ({2, 4, 8, 0} : Set (ZMod 10))) := by
  rw [five_slots hx, five_slots hx]
  decide

example (x : ℂ) (hx : ‖x‖ < 1) (s : ℂ) :
    germ 10 x (twist (doubled five) 5) ≠ s • germ 10 x (doubled five) := by
  intro he
  exact (by decide : (5 : ZMod 10) ≠ 0)
    ((spin_projective five ⟨2, rfl⟩ hx 5 s).mp he).1

example (x : ℂ) (hx : ‖x‖ < 1) :
    (∑ j : ZMod 5, weight j * poisson x (chord j)) / 10 =
    ∑ j ∈ support five, -residue five j * fermi (half 5 .aInv ^ (slot (-j)).val * x) := by
  rw [← synthesis left_positive, show (five : ZMod 5 → ℂ) = row from rfl]
  simpa only [Nat.cast_ofNat, show (2 : ℂ) * 5 = 10 by norm_num] using
    chord_kernel (N := 5) (by decide) hx

example (x : ℂ) (hx : ‖x‖ < 1) {χ : DirichletCharacter ℂ 7} (hχ : χ.IsPrimitive) :
    Reads χ x ((fun j ↦ -stdAddChar j) '' ({1, 3, 5, 9, 11, 13} : Set (ZMod 14))) := by
  rw [reads_primitive hχ ⟨3, rfl⟩ hx]
  decide

#print axioms point_eq_iff
#print axioms marked_unique
#print axioms half_inv
#print axioms inactive
#print axioms repeat_step
#print axioms Positive.turn
#print axioms Positive.period
#print axioms Positive.inverse_sign
#print axioms interpolation
#print axioms winding
#print axioms marked_word
#print axioms reads_primitive
#print axioms degree
#print axioms synthesis
#print axioms trace_character
#print axioms kernel_doubled
#print axioms spin_projective
#print axioms chord_run
#print axioms chord_kernel
#print axioms five_primitive
#print axioms detects_five
#print axioms five_slots
#print axioms five_trace
