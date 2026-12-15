/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CyclicSensorBasic
import Mathlib.Tactic.IntervalCases

/-!
# Directed and reversal-identified sensors at powers of two
-/

@[expose] public section

namespace TDCSG.Continuation.CyclicSensor

/-- Membership in the reversal subgroup is equality with one of the two signs. -/
theorem mem_reversal_iff {d : ℕ} {u : (ZMod d)ˣ} :
    u ∈ reversal d ↔ u = 1 ∨ u = -1 := by
  constructor
  · rintro ⟨n, rfl⟩
    change (-1 : (ZMod d)ˣ) ^ n = 1 ∨ (-1 : (ZMod d)ˣ) ^ n = -1
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  · rintro (rfl | rfl)
    · exact (reversal d).one_mem
    · exact Subgroup.mem_zpowers _

/-- Squared-chord labels identify exactly the two signs at the level of step classes. -/
theorem chord_class_eq_iff {d : ℕ} (u v : (ZMod d)ˣ) :
    QuotientGroup.mk' (reversal d) u = QuotientGroup.mk' (reversal d) v ↔ u = v ∨ u = -v := by
  rw [← div_eq_one, ← map_div, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    mem_reversal_iff, div_eq_one, div_eq_iff_eq_mul]
  simp

/-- Reversal-identified acquisition loses the global reversal at every divisor. -/
theorem chordMap_neg_one {d N : ℕ} (hd : d ∣ N) : chordMap hd (-1) = 1 := by
  change (↑(ZMod.unitsMap hd (-1)) : Chord d) = 1
  rw [QuotientGroup.eq_one_iff, ZMod.unitsMap_def, Units.map_neg_one]
  exact Subgroup.mem_zpowers _

/-- The directed sign modulo four complements the reversal quotient whenever four
divides the level. -/
theorem mixed_projection_injective {N : ℕ} (h : 4 ∣ N) :
    Function.Injective ((ZMod.unitsMap h).prod (chordMap (dvd_refl N))) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  have h₁ : ZMod.unitsMap h x = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
  have h₂ : QuotientGroup.mk' (reversal N) x = 1 := by
    simpa [chordMap, ZMod.unitsMap_self] using congrArg Prod.snd (MonoidHom.mem_ker.mp hx)
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_reversal_iff] at h₂
  rw [Subgroup.mem_bot]
  rcases h₂ with rfl | rfl
  · rfl
  · rw [ZMod.unitsMap_def, Units.map_neg_one] at h₁
    exact False.elim ((by decide : (-1 : (ZMod 4)ˣ) ≠ 1) h₁)

private theorem card_units_eight : Nat.card (ZMod 8)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

private theorem card_chord_eight : Nat.card (Chord 8) = 2 := by
  let : Nontrivial (ZMod 8) := ZMod.nontrivial_iff.mpr (by decide)
  have h := (reversal 8).card_mul_index
  rw [Nat.card_zpowers, Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by decide),
    card_units_eight] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

/-- Every directed cyclic detector at eight returns the identity, even with arbitrary
phase budget. -/
theorem directed_eight_constant {M : ℕ} (D : Detector (ZMod 8)ˣ M) (x : (ZMod 8)ˣ) :
    D.output x = 1 := by
  have h₂ : Monoid.exponent (ZMod 8)ˣ ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
  have hdiv : 2 ∣ Nat.card (ZMod 8)ˣ / Monoid.exponent (ZMod 8)ˣ := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h₂ with h | h
    · simpa only [card_units_eight, h] using (by decide : 2 ∣ 4 / 1)
    · simpa only [card_units_eight, h] using (by decide : 2 ∣ 4 / 2)
  exact D.output_eq_one_of_dvd_card_div_exponent hdiv ((by decide : ∀ x : (ZMod 8)ˣ, x ^ 2 = 1) x)

/-- The stride five remains hidden in every directed acquisition at a divisor of eight. -/
theorem directed_eight_divisors_miss {d M : ℕ} (hd : d ∣ 8) (D : Detector (ZMod d)ˣ M) :
    letI : NeZero d := ⟨fun hzero ↦ (by decide : (8 : ℕ) ≠ 0)
      (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    D.output (ZMod.unitsMap hd (ZMod.unitFive (n := 3))) = 1 := by
  obtain ⟨n, hn, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show d ∣ 2 ^ 3 from hd)
  interval_cases n
  · have h : ZMod.unitsMap hd (ZMod.unitFive (n := 3)) = 1  :=
      (ZMod.unitsMap_unitFive hd).trans (ZMod.unitFive_eq_one (by decide))
    change D.reading _ = 1
    rw [h, map_one]
  · have h : ZMod.unitsMap hd (ZMod.unitFive (n := 3)) = 1  :=
      (ZMod.unitsMap_unitFive hd).trans (ZMod.unitFive_eq_one (by decide))
    change D.reading _ = 1
    rw [h, map_one]
  · have h : ZMod.unitsMap hd (ZMod.unitFive (n := 3)) = 1  :=
      (ZMod.unitsMap_unitFive hd).trans (ZMod.unitFive_eq_one (by decide))
    change D.reading _ = 1
    rw [h, map_one]
  · exact directed_eight_constant D _

private theorem card_units_four : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- The full directed sign deck at four. -/
noncomputable def directedFour : Detector (ZMod 4)ˣ 2 :=
  Detector.ofOrder (by rw [ZMod.isCyclic_units_four.exponent_eq_card, card_units_four]) dvd_rfl

/-- The full chord deck at eight. -/
noncomputable def chordEight : Detector (Chord 8) 2 :=
  Detector.ofOrder (by
    have hcyc : IsCyclic (Chord 8) := ZMod.isCyclic_units_two_pow_quotient_neg_one 3
    rw [hcyc.exponent_eq_card, card_chord_eight]) dvd_rfl

/-- One directed and one reversal-identified cyclic acquisition recover all four unit
strides at eight with two phases per readout. -/
theorem mixed_eight_injective :
    Function.Injective
      ((directedFour.reading.comp (ZMod.unitsMap (by decide : 4 ∣ 8))).prod
        (chordEight.reading.comp (chordMap (dvd_refl 8)))) := by
  intro x y h
  apply mixed_projection_injective (by decide : 4 ∣ 8)
  have h₁ := congrArg (fun p ↦ (p.1 : (ZMod 4)ˣ)) h
  have h₂ := congrArg (fun p ↦ (p.2 : Chord 8)) h
  have hd : directedFour.deck.index = 1 := by
    rw [directedFour, Detector.ofOrder_index, card_units_four]
  have hc : chordEight.deck.index = 1 := by
    rw [chordEight, Detector.ofOrder_index, card_chord_eight]
  change (↑(directedFour.output _) : (ZMod 4)ˣ) = ↑(directedFour.output _) at h₁
  change (↑(chordEight.output _) : Chord 8) = ↑(chordEight.output _) at h₂
  simp only [Detector.coe_output, hd, hc, pow_one] at h₁ h₂
  exact Prod.ext h₁ h₂

end TDCSG.Continuation.CyclicSensor
