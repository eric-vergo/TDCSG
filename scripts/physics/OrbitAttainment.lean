/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.OrbitAttainment
import TDCSG.Physics.SingleSwapExamples
import TDCSG.Physics.CrossCellRecovery

/-! # Replay the orbit formula, including the two degeneracies and the flag boundary -/

open TDCSG.Physics PairedLoss
open scoped Matrix ComplexConjugate

namespace OrbitAttainmentCheck

private def pack {X : Type} (R : X → X) (r : Bool) (x : X) := if r then R x else x

private theorem check {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (lost : Bool → X → Bool) (R : X → X) (n : ℕ)
    (inv : ∀ x, R (R x) = x) (swap : ∀ x, lost true (R x) = lost false x)
    (count : orbitBound lost R = n)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0) :
    IsGreatest {k | attainable lost (pack R) a k} n :=
  count ▸ isGreatest_orbitBound lost (pack R) R inv swap inv Function.injective_id a ha hn

/-- Rebuild the three sharp 27-row dimensions directly from the erased cells. -/
theorem cores (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0) :
    IsGreatest {k | attainable Examples.lost Examples.kept a k} 9 ∧
    IsGreatest {k | attainable Examples.lost SingleSwap.kept a k} 10 ∧
    IsGreatest {k | attainable Examples.lost Examples.keptMiddle a k} 10 := by
  exact ⟨check Examples.lost Examples.reflect 9 (by decide) (by decide) (by decide) a ha hn,
    check Examples.lost SingleSwap.unswap 10 (by decide) (by decide) (by decide) a ha hn,
    check Examples.lost Examples.reflectMiddle 10 (by decide) (by decide) (by decide) a ha hn⟩

private def swapLast := Equiv.swap (6 : Fin 8) 7

private def uneven (b r : Bool) (x : Fin 8) : Bool :=
  (decide (x = 5 ∨ (if r then swapLast x else x) = 7)) != b

/-- Five orbits on one diagonal, one on the other, and one off-diagonal pair.
The larger diagonal by itself beats the mixed construction for either labeling. -/
theorem asymmetric (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (hn : ∀ r, a r ≠ 0) (b : Bool) :
    IsGreatest {k | attainable (uneven b) (pack swapLast) a k} 5 := by
  cases b
  · exact check _ _ _ (by decide) (by decide) (by decide) a ha hn
  · exact check _ _ _ (by decide) (by decide) (by decide) a ha hn

private def flip (x : Bool × Fin 3) := (!x.1, x.2)

private def off (r : Bool) (x : Bool × Fin 3) := x.1 != r

/-- Both diagonals are empty. -/
example (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0) :
    IsGreatest {k | attainable off (pack flip) a k} 3 :=
  check off flip 3 (by decide) (by decide) (by decide) a ha hn

example (a : Bool → ℂ) :
    attainable (X := Fin 0) (fun _ _ ↦ false) (fun _ ↦ id) a 0 :=
  (attainable_zero_iff ..).mpr inferInstance

example (a : Bool → ℂ) :
    ¬attainable (X := Fin 0) (fun _ _ ↦ false) (fun _ _ ↦ ()) a 0 :=
  fun h ↦ (attainable_zero_iff ..).mp h |>.false ()

example : orbitBound (X := Fin 0) (fun _ _ ↦ false) id = 0 := by decide

/-- One reflected pair and any two nonorthogonal pure flags. -/
theorem partialFlag (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0)
    (v : Bool → Bool → ℂ) (unit : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (overlap : ∑ z, conj (v false z) * v true z ≠ 0) :
    flagAttainable (fun _ _ ↦ false) (pack Bool.not) a v 1 ∧
      ¬flagAttainable (fun _ _ ↦ false) (pack Bool.not) a v 2 := by
  have h := @flagAttainable_iff_le_orbitBound Bool Bool _ _ _ _ (fun _ _ ↦ false)
    (pack Bool.not) Bool.not Bool.not_not (fun _ ↦ rfl) Bool.not_not Function.injective_id
    a ha Bool _ _ hn v unit overlap
  exact ⟨(h (k := 1) (by decide)).mpr (by decide),
    fun h₂ ↦ (by decide : ¬2 ≤ orbitBound (fun _ _ ↦ false) Bool.not)
      ((h (k := 2) (by decide)).mp h₂)⟩

/-- Basis flags transmit the whole two-dimensional cell. -/
theorem supplied (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Bool ⊕ (Bool × Bool) → Matrix Bool (Bool × Bool) ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
        FlagExact (fun _ _ ↦ false) (pack Bool.not) a (fun r z ↦ if z = r then 1 else 0)
          (fun _ : Unit ↦ RouteOverlap.write id) decode := by
  obtain ⟨decode, complete, exact⟩ :=
    CrossCell.exact_of_supplied_route (fun _ _ ↦ false) (pack Bool.not) id
      Function.injective_id (fun _ ↦ false) (fun _ _ ↦ rfl)
      (fun r ↦ by cases r <;> decide) a ha
  exact ⟨decode, complete, (flagExact_basis_iff ..).mpr exact⟩

/-- Zero amplitude on the second route removes every restriction from
its permutation. Taking the swap on two labels beats the orbit count. -/
theorem oneRoute (R : Fin 2 → Fin 2) :
    CrossCell.Exact (fun _ _ ↦ false) (pack R)
      (fun r ↦ if r then 0 else 1) (fun _ : Unit ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ : Unit ↦ 1) := by
  intro i j u w
  simp [Fintype.sum_prod_type, pack, LossCirculation.lossBranch]
  split_ifs <;> grind

example : orbitBound (fun _ _ ↦ false) (Equiv.swap (0 : Fin 2) 1) = 1 := by decide

/-- Two distinct complex flags with overlap of magnitude three fifths. -/
theorem complexFlag (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0) :
    let v : Bool → Bool → ℂ := fun r z ↦ if r then
      (if z then 4 / 5 else 3 * Complex.I / 5) else if z then 0 else 1
    ¬flagAttainable Examples.lost Examples.kept a v 10 := by
  intro v
  have unit (r : Bool) : ∑ z, conj (v r z) * v r z = 1 := by
    cases r
    · simp [v]
    · norm_num [v, Fintype.sum_bool, map_ofNat]
      linear_combination (-9 / 25 : ℂ) * Complex.I_sq
  have overlap : ∑ z, conj (v false z) * v true z ≠ 0 := by
    norm_num [v, Fintype.sum_bool]
  intro h
  have hle := (flagAttainable_iff_le_orbitBound Examples.lost Examples.kept Examples.reflect
    (by intro x; exact (by decide : ∀ x, Examples.reflect (Examples.reflect x) = x) x)
    (by decide) (by decide) Function.injective_id a ha hn v unit overlap (k := 10)
    (by decide)).mp h
  exact (by decide : ¬10 ≤ orbitBound Examples.lost Examples.reflect) hle

#print axioms card_le_orbitBound
#print axioms attainable_of_diagonal
#print axioms attainable_of_matching
#print axioms attainable_iff_le_orbitBound
#print axioms isGreatest_orbitBound
#print axioms attainable_zero_iff
#print axioms orbitBound_eq_zero_iff
#print axioms Split.table
#print axioms Split.impossible
#print axioms Split.sharp
#print axioms FlagExact.scalar
#print axioms FlagExact.card_le_orbitBound
#print axioms flagAttainable_iff_le_orbitBound
#print axioms cores
#print axioms asymmetric
#print axioms partialFlag
#print axioms supplied
#print axioms oneRoute
#print axioms complexFlag

end OrbitAttainmentCheck
