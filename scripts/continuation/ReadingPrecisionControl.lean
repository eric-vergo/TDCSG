/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Continuation.ReadingPrecision

/-!
# Two character readings closer than the best level-one comparison

Run `lake env lean scripts/continuation/ReadingPrecisionControl.lean`.
-/

open TDCSG.Continuation.ThermalCover TDCSG.Continuation.RationalRow
open TDCSG.Continuation.RealThermal.Half.Twelfth

namespace ReadingPrecisionControl

/-- With levels capped at four, the closest reading below the reference is at distance 1/7. -/
theorem reference_min :
    IsLeast {x : ℝ | ∃ (n : ℕ) (_ : NeZero n), 1 < n ∧ n ≤ 4 ∧
      ∃ χ : DirichletCharacter ℂ n, x = (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
        (kernel χ (1 / 2)).re} (1 / 7) := by
  rw [show (7 : ℝ) = 2 ^ 3 - 1 by norm_num]
  apply prime_reference_min 3 4 (by decide) (by decide)
  intro q hq hb
  interval_cases q <;> first | decide | contradiction

private def three : DirichletCharacter ℤ 3 where
  toFun i := if i.val = 1 then 1 else if i.val = 2 then -1 else 0
  map_one' := rfl
  map_mul' := by decide +kernel
  map_nonunit' := by decide +kernel

private def four : DirichletCharacter ℤ 4 where
  toFun i := if i.val = 1 then 1 else if i.val = 3 then -1 else 0
  map_one' := rfl
  map_mul' := by decide +kernel
  map_nonunit' := by decide +kernel

private noncomputable def liftInt {N : ℕ} (χ : DirichletCharacter ℤ N) :
    DirichletCharacter ℂ N :=
  χ.ringHomComp (Int.castRingHom ℂ)

/-- The nonprincipal rows at levels three and four give a smaller positive gap. -/
theorem closer_pair :
    ∃ (χ : DirichletCharacter ℂ 3) (ψ : DirichletCharacter ℂ 4),
      Allowed (fun i : ℕ ↦ χ i) ∧ Allowed (fun i : ℕ ↦ ψ i) ∧
      (kernel ψ (1 / 2)).re - (kernel χ (1 / 2)).re = 4 / 35 ∧ (4 / 35 : ℝ) ∈ Set.Ioo 0 (1 / 7) := by
  refine ⟨liftInt three, liftInt four, allowed_of_totient_dvd _ (by decide +kernel),
    allowed_of_totient_dvd _ (by decide +kernel), ?_, by norm_num [Set.mem_Ioo]⟩
  have cast {N : ℕ} (χ : DirichletCharacter ℤ N) (i : ℕ) :
      liftInt χ (↑(i + 1 : ℕ)) = (χ (↑(i + 1 : ℕ)) : ℂ) := rfl
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have ht := period_kernel (liftInt three) (dvd_refl 3) hz
  have hf := period_kernel (liftInt four) (dvd_refl 4) hz
  simp only [block, Finset.sum_range_succ, Finset.sum_range_zero, cast] at ht hf
  rw [show three (↑(0 + 1 : ℕ)) = 1 from rfl, show three (↑(1 + 1 : ℕ)) = -1 from rfl,
    show three (↑(2 + 1 : ℕ)) = 0 from rfl] at ht
  rw [show four (↑(0 + 1 : ℕ)) = 1 from rfl, show four (↑(1 + 1 : ℕ)) = 0 from rfl,
    show four (↑(2 + 1 : ℕ)) = -1 from rfl, show four (↑(3 + 1 : ℕ)) = 0 from rfl] at hf
  have hd : kernel (liftInt four) (1 / 2) - kernel (liftInt three) (1 / 2) = 4 / 35 := by
    norm_num at ht hf
    linear_combination 8 / 7 * ht - 16 / 15 * hf
  rw [← Complex.sub_re, hd]
  norm_num

#print axioms reference_min
#print axioms closer_pair

end ReadingPrecisionControl
