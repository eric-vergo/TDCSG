/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.SquareCensus

/-!
# Downstream checks for all-length joint readout

Run with lake env lean scripts/physics/SquareCensus.lean.
-/

open TDCSG.Physics.ActionReadout
open TDCSG.Physics.ActionReadout.Square

#print axioms Census.free_iff
#print axioms Census.card_occ
#print axioms Census.phase_eq_iff
#print axioms Census.phase_bijective
#print axioms Census.card_freeSector
#print axioms Census.card_sector
#print axioms Census.eight_counts
#print axioms Census.nine_counts
#print axioms Census.Marker.cancel
#print axioms Census.Marker.independent
#print axioms Census.Marker.bound
#print axioms upper_free_pure
#print axioms achievable_iff_free
#print axioms isGreatest_capacity
#print axioms Census.projective_iff
#print axioms nine_free
#print axioms projective_nine
#print axioms projective_nine_iff
#print axioms projective_five_qubits
#print axioms projective_growth
#print axioms projective_identification
#print axioms Census.capacity_10
#print axioms Census.capacity_11
#print axioms Census.capacity_12
#print axioms Census.capacity_13
#print axioms Census.capacity_14
#print axioms Census.capacity_15
#print axioms Census.capacity_16
#print axioms Census.capacity_17

example (B : Erasure) : capacity B 0 = 0 := by
  have h := (isGreatest_capacity B 0).1
  obtain ⟨x, hx⟩ := (achievable_iff_free _ _ _).mp h
  have he : freeSector B x 1 = ∅ := by
    classical
    ext y
    simp [freeSector, Census.free_iff, Census.occ]
  have hc := hx 1
  rw [he, Finset.card_empty, Nat.le_zero, mul_eq_zero] at hc
  exact hc.resolve_left (stabilizer_pos B x).ne'

example : IsGreatest {b | Achievable projective 9 b} 52 :=
  projective_optimum (nine_free projective Nine.origin)

example : Achievable projective 9 (2 ^ 5) := by
  apply (projective_nine_iff _).mpr
  rw [Fintype.card_fin]
  decide

example : ¬Achievable projective 9 53 := fun h ↦
  (by decide : ¬ (53 ≤ 52)) (projective_nine.2 h)

example : ¬Achievable projective 10 403 := fun h ↦
  (by decide : ¬ (403 ≤ 402)) (Census.capacity_10.2 h)

example : Census.rank 8 0 [0, 0, 0, 2, 2, 2] = 0 ∧
    Census.rank 8 0 [0, 0, 0, 0, 0, 0] = 1056 ∧
    Census.rank 8 3 [0, 0, 0, 0, 0, 0] = 0 := by decide +kernel

example : Census.rank 9 0 [0, 0, 0, 0, 0, 1] = 6976 ∧
    Census.rank 9 3 [0, 0, 0, 0, 0, 1] = 6300 ∧
    Census.rank 9 3 [0, 0, 0, 1, 1, 3] = 8640 := by decide +kernel

example : Census.rank 10 0 [0, 0, 0, 0, 1, 1] = 48512 ∧
    Census.rank 10 3 [0, 0, 0, 0, 1, 1] = 48240 := by decide +kernel
