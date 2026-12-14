/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.ClockClassificationComparison

/-!
# Arithmetic clock checks

The two six-bin controls agree at one but disagree on the midpoint.
The examples also exercise the odd exception, a witness beyond the
bounded classification, and a conductor witness at twenty-four.
-/

open Real TDCSG.Physics.ReturnClock TDCSG.Continuation.ReciprocalGrid

example : CoprimeMul (fun n ↦ (singleCoefficient 3 n : ℝ)) := three_coprime

example : ¬(∀ i j, singleCoefficient 3 (i * j) = singleCoefficient 3 i * singleCoefficient 3 j) :=
  mt (singleCoefficient_mul_iff (q := 3) (by decide)).mp (by decide)

example : LowerUnit 42 5 ∧ LowerUnit 42 11 ∧ ¬LowerUnit 42 (5 * 11) := by decide

example {c : ℕ → ℝ} (ht : ReciprocalTable 1000000000 c) : ¬CoprimeMul c := by
  intro hm
  have h := (hm.onUnits ht.add).size ht.size ht.even ht.one ht.add ht.nonneg
  unfold PrimitiveSize at h
  omega

example : Matches 3 (fun i ↦ if i = 1 then 2 * ((√3 - 1) / 2) else 1) := by
  refine ⟨.inr rfl, ?_⟩
  intro i hi
  interval_cases i <;> norm_num [twelve, chi, singleCoefficient, alternating]
  ring

example : ¬Matches 3 (fun i ↦ if i = 1 then 0 else 1) := by
  intro h
  have h₁ := h.2 1 (by decide)
  norm_num [twelve, chi, singleCoefficient, alternating] at h₁
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

example : (show PrimitiveSize 12 from .inr (.inr (.inr rfl))).character.conductor = 24 :=
  (show PrimitiveSize 12 from .inr (.inr (.inr rfl))).isPrimitive

#print axioms lowerUnit_witness
#print axioms CoprimeMul.size
#print axioms complete_iff
#print axioms reciprocal_units_iff
#print axioms reciprocal_complete_iff
#print axioms reciprocal_coprime_iff
#print axioms finite_arithmetic_test
#print axioms PrimitiveSize.isPrimitive
#print axioms ReciprocalTable.table_iff
#print axioms ReciprocalTable.product_iff
#print axioms PrimitiveSize.hasSum
#print axioms hasSum_twelve
#print axioms twelve_extension
#print axioms correction_zero_iff
#print axioms twelve_zero
#print axioms PrimitiveSize.extension_eq
#print axioms ReciprocalTable.extension_ne_zero
