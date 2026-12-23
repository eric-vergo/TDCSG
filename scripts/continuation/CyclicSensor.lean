/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.CyclicSensor

open TDCSG.Continuation.CyclicSensor

#print axioms Detector.coe_output
#print axioms Detector.coe_output_eq_pow_max
#print axioms Detector.reading_surjective_of_cyclic
#print axioms maximal_generate_cyclic
#print axioms Detector.output_eq_one_of_dvd_card_div_exponent
#print axioms Detector.index_factorization
#print axioms Detector.orderOf_output_factorization
#print axioms Detector.maximal_primary_order
#print axioms Detector.primary_order_lt_of_collision
#print axioms squaredChord_eq_iff_chord_class
#print axioms stride_full_period_iff
#print axioms Triangle.two_acquisitions_miss
#print axioms Triangle.two_acquisitions_fail_characters
#print axioms Triangle.physical_generate
#print axioms Triangle.packed_from_physical
#print axioms Triangle.packed_generate
#print axioms Triangle.one_packed_fails_characters
#print axioms directed_eight_divisors_miss
#print axioms mixed_eight_injective

-- The rejected stride five is locally admissible at three.
example : orderOf (ZMod.toCircle (5 : ZMod 3)) = 3 := by
  exact (stride_full_period_iff 5).mpr (by decide)

-- Its early repeat at the original level requires a zero in the character row.
example : orderOf (ZMod.toCircle (5 : ZMod 15)) = 3 := by
  rw [show (5 : ZMod 15) = ((5 : ℕ) : ZMod 15) from rfl, stride_period]
  decide

example (D : Detector (ZMod 3)ˣ 2) (calibration : D.deck →* ℂˣ) :
    row (ZMod.unitsMap (by decide : 3 ∣ 15)) D calibration (5 : ZMod 15) = 0 :=
  row_nonunit _ _ _ (by decide)

-- The first six directed cubic outputs at seven, via the two-block transfer.
example : ([1, 2, 3, 4, 5, 6] : List (ZMod 7)).map (· ^ 2) = [1, 4, 2, 2, 4, 1] := by
  decide

-- The two separate optimal bounds are stated on the full character family.
example (D E : Acquisition Triangle.level Triangle.budget) :
    ∃ χ : (ZMod Triangle.level)ˣ →* ℂˣ, χ ^ Triangle.budget = 1 ∧
      ∀ (c : D.Output →* ℂˣ) (e : E.Output →* ℂˣ),
        χ ≠ c.comp D.reading * e.comp E.reading :=
  Triangle.two_acquisitions_fail_characters D E

example : Nat.card (Triangle.deck31.deck × Triangle.deck43Seven.deck) = 105 :=
  Triangle.packed_sizes.2.1

-- The mixed pair separates a hidden directed stride from the identity.
example :
    chordEight.reading (chordMap (dvd_refl 8) (ZMod.unitFive (n := 3))) ≠ 1 := by
  intro he
  have h : ZMod.unitFive (n := 3) = 1 := by
    apply mixed_eight_injective
    apply Prod.ext
    · change directedFour.reading (ZMod.unitsMap _ (ZMod.unitFive (n := 3))) =
        directedFour.reading (ZMod.unitsMap _ 1)
      have hred : ZMod.unitsMap (by decide : 4 ∣ 8) (ZMod.unitFive (n := 3)) = 1 :=
        (ZMod.unitsMap_unitFive (m := 2) (n := 3) (by decide)).trans
          (ZMod.unitFive_eq_one (n := 2) (by decide))
      exact congrArg directedFour.reading (hred.trans ((ZMod.unitsMap _).map_one).symm)
    · rw [map_one]
      exact he
  exact (by decide : ZMod.unitFive (n := 3) ≠ 1) h

-- Budget two at level five kills the involution even though the maximal deck is nontrivial.
example (D : Detector (ZMod 5)ˣ 2) : D.output (-1) = 1 := by
  apply D.output_eq_one_of_sq_dvd_card Nat.prime_two (by decide)
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  · simp

example :
    (↑((Detector.maximal (ZMod 5)ˣ 2).output (ZMod.unitOfCoprime 2 (by decide))) : (ZMod 5)ˣ) ≠ 1 := by
  rw [Detector.coe_output, Detector.maximal, Detector.ofOrder_index,
    (ZMod.isCyclic_units_prime (by decide : Nat.Prime 5)).exponent_eq_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide
