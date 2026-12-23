/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Continuation.RealThermal

/-!
# Exact readings with and without the odd gate

Run `lake env lean scripts/continuation/RealThermal.lean` after building
`TDCSG.Continuation.RealThermal`.
-/

open Complex ComplexConjugate
open TDCSG.Continuation TDCSG.Continuation.ThermalCover TDCSG.Continuation.RealThermal

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def value (j : ZMod 5) : ℂ :=
  if j.val = 0 then 0 else if j.val = 1 then 1 else if j.val = 2 then I
  else if j.val = 3 then -I else -1

private def quartic : DirichletCharacter ℂ 5 where
  toFun := value
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp +decide [value, I_mul_I]
  map_nonunit' a ha := by
    have h : a = 0 := by simpa [isUnit_iff_ne_zero] using ha
    simp [h, value]

private def lifted : DirichletCharacter ℂ 10 :=
  quartic.changeLevel (by decide : 5 ∣ 10)

private theorem at_three : lifted (↑(3 : ℕ)) = -I := by
  change quartic.changeLevel (dvd_mul_right 5 2) (↑(3 : ℕ)) = -I
  rw [raised, ite_eq_left (by decide : Odd 3)]
  rfl

/-- The two characters at level ten disagree at three, and their real readings agree. -/
example : lifted (↑(3 : ℕ)) ≠ (lifted.ringHomComp conj) (↑(3 : ℕ)) ∧
    (kernel lifted (1 / 2)).re = (kernel (lifted.ringHomComp conj) (1 / 2)).re := by
  constructor
  · change lifted (↑(3 : ℕ)) ≠ conj (lifted (↑(3 : ℕ)))
    rw [at_three]
    intro h
    norm_num at h
    have := congrArg Complex.im h
    norm_num at this
  have he := (kernel_eq_iff lifted (lifted.ringHomComp conj) (q := 1 / 2)
    (by norm_num) (by norm_num) (.inr (by decide))).mpr
      (.inr fun i ↦ (starRingEnd_self_apply (lifted i)).symm)
  simpa using he

/-- Direct finite arithmetic gives the gated value of the quartic at one half. -/
example : gated quartic (1 / 2) = 170 / 341 := by
  have hm : gated quartic (1 / 2) = (kernel lifted (1 / 2)).re := by
    rw [gated_eq, (hasSum_kernel _ (by norm_num : ‖(↑(1 / 2 : ℚ) : ℂ)‖ < 1)).tsum_eq]
    norm_num [lifted]
  rw [hm]
  have hs := RationalRow.period_kernel lifted (dvd_refl 10) (z := 1 / 2) (by norm_num)
  have hl (i : ℕ) : lifted i = if Odd i then quartic i else 0 := raised quartic i
  have ht (i : ℕ) : quartic i = value i := rfl
  simp only [RationalRow.block, Finset.sum_range_succ, Finset.sum_range_zero, hl, ht, value,
    ZMod.val_natCast] at hs
  norm_num [Nat.odd_iff] at hs
  have he : kernel lifted (1 / 2) = (170 - 40 * I) / 341 := by
    linear_combination -1024 / 1023 * hs
  rw [he]
  norm_num

private theorem apart {q : ℚ} (hq : 0 < q) (hu : q < 1) (hd : 3 ≤ q.den) :
    (kernel quartic q).re ≠ (kernel (1 : DirichletCharacter ℂ 5) q).re := by
  intro h
  have ht : quartic (↑(2 : ℕ)) = I := rfl
  have hp : (1 : DirichletCharacter ℂ 5) (↑(2 : ℕ)) = 1 := MulChar.one_apply (by decide)
  rcases (kernel_eq_iff _ _ hq hu (.inl hd)).mp h with he | he <;>
    have hh := congrArg Complex.im (he 2) <;> rw [ht, hp] at hh <;> norm_num at hh

example : (kernel quartic (3 / 4)).re ≠ (kernel (1 : DirichletCharacter ℂ 5) (3 / 4)).re := by
  simpa using apart (q := 3 / 4) (by norm_num) (by norm_num) (by norm_num)

example : (kernel quartic (1 / 4)).re ≠ (kernel (1 : DirichletCharacter ℂ 5) (1 / 4)).re := by
  simpa using apart (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)

example : gated quartic (1 / 2) ≠ gated (1 : DirichletCharacter ℂ 1) (1 / 2) := by
  intro h
  have ht : quartic (↑(2 : ℕ)) = I := rfl
  have hp : (1 : DirichletCharacter ℂ 1) (↑(2 : ℕ)) = 1 := MulChar.one_apply (by decide)
  rcases (gated_odd_iff _ _ (by decide) (by decide) (by norm_num) (by norm_num)).mp h with
    he | he <;>
    have hh := congrArg Complex.im (he 2) <;> rw [ht, hp] at hh <;> norm_num at hh

/-- The full reading distinguishes principal rows with different last entries. -/
example : (kernel (1 : DirichletCharacter ℂ 1) (↑(2 / 3 : ℚ))).re ≠
    (kernel (1 : DirichletCharacter ℂ 2) (↑(2 / 3 : ℚ))).re := by
  intro h
  have hp : (1 : DirichletCharacter ℂ 1) (↑(2 : ℕ)) = 1 := MulChar.one_apply (by decide)
  have hz : (1 : DirichletCharacter ℂ 2) (↑(2 : ℕ)) = 0 := MulChar.map_nonunit _ (by decide)
  rcases (kernel_eq_iff _ _ (q := 2 / 3) (by norm_num) (by norm_num)
    (.inl (by norm_num))).mp h with he | he <;>
    have hh := he 2 <;> rw [hp, hz] at hh <;> norm_num at hh

/-- Unknown modulus parity loses the distinction between levels one and two. -/
example {q : ℚ} (hq : 0 < q) (hu : q < 1) :
    gated (1 : DirichletCharacter ℂ 1) q = gated (1 : DirichletCharacter ℂ 2) q := by
  apply (gated_eq_iff _ _ hq hu).mpr
  left
  intro i hi
  rw [MulChar.one_apply, MulChar.one_apply] <;> rw [ZMod.isUnit_iff_coprime]
  · exact hi.coprime_two_right
  simp

#print axioms small
#print axioms Carry.trit
#print axioms same
#print axioms Mixed.skip
#print axioms Mixed.quarter
#print axioms Mixed.odd_quarter
#print axioms three_fourths
#print axioms RealThermal.block_rigid
#print axioms orientation
#print axioms kernel_eq_iff
#print axioms series_eq_iff
#print axioms gated_eq_iff
#print axioms gated_odd_iff

end
