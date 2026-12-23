/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/

module

public import TDCSG.Tiling
public import TDCSG.Tensor

public section

open TDCSG TDCSG.CriticalRadius.Sturmian TDCSG.Five TDCSG.Supercritical
open TDCSG.Physics.Code TDCSG.Tiling TDCSG.Tiling.Distance
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace StarCapacityChecks

/-- Both menus have eight distinct words on four sites. Their optimal
dimensions under the same known singleton loss model differ. -/
theorem matched_four :
    Function.Injective (StarTable.row 3) ∧
    Function.Injective (PatternSynthesis.row (m := 4)) ∧
    IsGreatest {k : ℕ | 0 < k ∧ StarCapacity.Achievable 3 k} 1 ∧
    IsGreatest {k : ℕ | 0 < k ∧
      ∃ V : Fin k → (Fin 4 → Bool) → ℂ,
        IsCode V ∧ PatternCapacity.Supported V ∧ ∀ j, Recoverable V {j}} 2 :=
  ⟨StarTable.row_injective 3, PatternSynthesis.row_injective 4, StarCapacity.capacity 3,
    PatternCapacity.capacity (by decide)⟩

/-- A four-site star fails even if each mechanical row can use its own phase,
and the taps and fixed mask are arbitrary. -/
theorem no_mechanical_four (a : ℝ) (tap : Fin 4 → ℕ) (mask : Word 4) :
    ¬ ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ StarTable.row 3 i j) :=
  StarTable.not_mechanical (by decide) a tap mask

/-- The ordered four-site menu is also supplied by actual plane cuts and
installed fivefold sensors after disclosure of the excluded region. -/
theorem physical_four {r : ℝ} {E : Set ℂ} (hr : necklaceRadius 5 ≤ r)
    (hE : ¬ RelativelyDense E) (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ (z : Fin 4 × Site → ℂ) (a : Fin 4 → Label),
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableTable z (StarTable.row 3) ∧
      (∀ j, Label.weight (a j) = 0) ∧ Function.Injective (Label.internal ∘ a) ∧
      Walls.SwitchTable.Installed r E (Label.internal ∘ a) (fun _ ↦ false) (StarTable.row 3) :=
  common_walk hr (by decide) hE seed hs (StarTable.order 3) (fun _ ↦ false)

/-- Seven sites is the first width with a recoverable qubit and a mechanical
obstruction, and the two properties persist at every greater width. -/
theorem qubit_and_nonmechanical (d : ℕ) :
    (StarCapacity.Achievable d 2 ∧
      ¬ ∃ (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)),
        ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ StarTable.row d i j)) ↔ 6 ≤ d := by
  rw [StarCapacity.qubit_iff, StarTable.mechanical_iff]
  omega

theorem no_qubit_six : ¬ StarCapacity.Achievable 5 2 :=
  fun h ↦ (by decide : ¬ 6 ≤ 5) (StarCapacity.qubit_iff.mp h)

theorem qubit_seven : StarCapacity.Achievable 6 2 :=
  StarCapacity.qubit_iff.mpr (by decide)

theorem no_qutrit (d : ℕ) : ¬ StarCapacity.Achievable d 3 :=
  fun h ↦ (by decide : ¬ 3 ≤ 2) h.dim_le

theorem one_site : StarCapacity.Achievable 0 1 := StarCapacity.trivial_code 0

end StarCapacityChecks

#print axioms TDCSG.Tiling.StarCapacity.Supported.scalar_fiber
#print axioms TDCSG.Tiling.StarCapacity.Supported.dim_le
#print axioms TDCSG.Tiling.StarCapacity.Supported.free_gram
#print axioms TDCSG.Tiling.StarCapacity.Supported.six_le
#print axioms TDCSG.Tiling.StarCapacity.column_recoverable
#print axioms TDCSG.Tiling.StarCapacity.capacity
#print axioms StarCapacityChecks.matched_four
#print axioms StarCapacityChecks.no_mechanical_four
#print axioms StarCapacityChecks.physical_four
#print axioms StarCapacityChecks.qubit_and_nonmechanical
