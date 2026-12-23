/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.SpinClock

/-!
# Downstream tests of the signed clock

Run `lake env lean --run scripts/physics/SpinClock.lean` after building the imported module.
The executable checks the exact modular labels independently of the complex proofs.
-/

open TDCSG TDCSG.Family TDCSG.Physics TDCSG.Suspension TDCSG.Continuation
open TDCSG.Physics.SpinClock Metric Matrix
open scoped ComplexOrder

noncomputable section

-- A forward rim circuit and a backward step in the same signed frame.
example (a : ℂ) : (spinBundlePerm 0 (encode 5 1) ^ (5 : ℤ)) (frame 0 1 1 (0 : ZMod 5) a) =
    frame 0 1 1 (0 : ZMod 5) (-a) := by
  rw [transport (by decide) (by norm_num) (by simp)]
  norm_num
  rfl

example (a : ℂ) : (spinBundlePerm 0 (encode 5 1))⁻¹ (frame 0 1 1 (0 : ZMod 5) a) =
    frame 0 1 1 (1 : ZMod 5) (-a) := by
  simpa using transport (N := 5) (r := 1) (z := 1) (c := 0)
    (by decide) (by norm_num) (by simp) (-1) 0 a

-- Outside the closed disk there is no sign.
example (v : SpinFiber) :
    (spinBundlePerm 0 (encode 5 1) ^ 5) (2, v) = (2, v) := by
  have hp := congrArg Prod.snd (spinLiftGenerator_pow (n := 5) (r := 1)
    (by decide) (by norm_num) 0)
  change spinBundlePerm 0 (encode 5 1) ^ 5 = _ at hp
  rw [hp, signPerm_apply]
  simp [mem_closedBall]

-- No all-negative frame at even order.
example : ¬∃ g : ZMod 6 → ℂ, g 0 = 1 ∧ (∀ j, g j ^ 2 = ZMod.stdAddChar j) ∧
    ∀ j, g (j - 1) = -Family.phase (encode 6 1) * g j := by
  rw [exists_sheet_iff 6 (by norm_num)]
  decide

-- The actual short branch at x = 0 has negative sign under the tie convention.
example : liftedWord 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase 0) 1)
    (fiveChord.point (fiveChord.phase 0)) 0 0 = -1 := by
  rw [five_lifted_path (by simp : (0 : ℝ) ∈ Set.Ico 0 1) 1, Matrix.smul_apply, smul_eq_mul]
  have hf : ⌊alpha⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩
  simp [fiveSign, hf, affineFrame]

example (t : ℂ) : SpinGerm.site (1 / 4) (t + 1) (-1 : ZMod 5) - (5 : ℂ)⁻¹ =
    -(SpinGerm.site (1 / 4) t (0 : ZMod 5) - (5 : ℂ)⁻¹) := by
  simpa using site_shift (1 / 4) (0 : ZMod 5) t 1

-- The pentagon at maximum visibility has one exactly dark label after one turn.
example : SpinGerm.site (1 / 4) 1 (-1 : ZMod 5) = 0 := by
  have he := SpinGerm.site_int (1 / 4) 1 (-1 : ZMod 5)
  norm_num at he
  exact he

private def five : Design 2 (Fin 1 ⊕ Fin 2) :=
  rectangle (by decide) (by decide) (by decide) (by decide)

example : Prepares 5 (1 / 4) (Fin 1 ⊕ Fin 2) true :=
  five.prepares rfl (by decide) (by norm_num) true

example (t : ℝ) (j : ZMod 5) :
    star (five.state 5 t) ⬝ᵥ (five.effect (-1 / 4) j *ᵥ five.state 5 t) =
      SpinGerm.site (-1 / 4) t j :=
  five.born rfl (by decide) ..

example (j : ZMod 5) : (five.effect (1 / 4) j).PosSemidef :=
  five.positive (by norm_num) j

example : ¬Prepares 5 (1 / 4) (Fin 2) false := by
  intro h
  have := h.lower (by decide) (by norm_num)
  norm_num at this

example (d : ℕ) : (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
    Fintype.card V ≤ d ∧ Prepares 7 (1 / 6) V true) ↔ 4 ≤ d := by
  rw [sharp (M := 3) rfl (by decide) (by norm_num) (by norm_num)]
  constructor
  · intro h
    by_contra! hl
    interval_cases d <;> norm_num at h
  · intro h
    exact le_trans (by decide : 4 * 3 ≤ 4 ^ 2) (Nat.pow_le_pow_left h _)

example (μ : Fin 2 → ℂ) (hμ : ∀ v, μ v ≠ 0) (c : Fin 2 × Fin 2 → ℂ) :
    ¬∀ n : ℕ, n < 9 → SpinGerm.site (1 / 4) n (3 : ZMod 5) = record μ c n := by
  intro h
  have := dimension (by decide) (by norm_num : (1 / 4 : ℝ) ≠ 0) (3 : ZMod 5) μ hμ c
    (by simpa using h)
  norm_num at this

#print axioms sheet_sq
#print axioms exists_sheet_iff
#print axioms sheet_unique
#print axioms vertex_injective
#print axioms transport
#print axioms integer_sample
#print axioms return_profile
#print axioms least_frequency
#print axioms dimension
#print axioms full_dimension
#print axioms mixed
#print axioms synthesis
#print axioms balanced
#print axioms rectangle
#print axioms Design.positive
#print axioms Design.complete
#print axioms Design.covariance
#print axioms Design.unit
#print axioms Design.born
#print axioms sharp

end

/-- Enumerate every edge of the balanced rectangle. Check gap order, degree support,
the sign of the detector character and the integer sample period. -/
private def checkOrder (m : ℕ) : Bool := Id.run do
  let n := 2 * m + 1
  let d := Nat.sqrt (4 * m - 1) + 1
  let x := d / 2
  let y := d - x
  unless (d - 1) ^ 2 < 4 * m ∧ m ≤ x * y do return false
  let mut rows := Array.replicate x false
  let mut cols := Array.replicate y false
  for i in [:m] do
    let r := i % x
    let l := i / x
    let a := 2 * (x - 1 - r)
    let b := 2 * (x * (l + 1)) - 1
    unless b = a + 2 * i + 1 ∧ ((m + 1) * (b - a) + (m - i)) % n = 0 do
      return false
    unless ((b - a) * n) % (2 * n) = n do return false
    rows := rows.set! r true
    cols := cols.set! l true
  return rows.all id && cols.all id

def main : IO Unit := do
  for m in [1:513] do
    unless checkOrder m do throw <| IO.userError s!"Failed at N = {2 * m + 1}"
  IO.println "Passed all 512 odd orders from 3 through 1025 and 131328 retained edges."
