/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CyclicSensorBasic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The three-prime cyclic sensor instance

At level `31 * 43 * 71` and phase budget `105`, the six prime incidences
give six genuine unit strides. Two physical acquisitions always miss one of them.
-/

@[expose] public section

namespace TDCSG.Continuation.CyclicSensor

/-- A physical acquisition at one divisor, in either sensing mode. -/
inductive Acquisition (N M : ℕ)
  | directed (d : ℕ) (hd : d ∣ N) (D : Detector (ZMod d)ˣ M)
  | chord (d : ℕ) (hd : d ∣ N) (D : Detector (Chord d) M)

namespace Acquisition

variable {N M : ℕ}

/-- The divisor selected by a physical acquisition. -/
def level : Acquisition N M → ℕ
  | .directed d _ _ | .chord d _ _ => d

theorem level_dvd : ∀ D : Acquisition N M, D.level ∣ N
  | .directed _ hd _ | .chord _ hd _ => hd

/-- The deck group in which an acquisition reports its output. -/
def Output : Acquisition N M → Type
  | .directed _ _ D => D.deck
  | .chord _ _ D => D.deck

instance (D : Acquisition N M) : CommGroup D.Output := by
  cases D with
  | directed _ _ D => exact (inferInstance : CommGroup D.deck)
  | chord _ _ D => exact (inferInstance : CommGroup D.deck)

/-- The physical output on the admitted strides at the original level. -/
noncomputable def reading [NeZero N] (D : Acquisition N M) : (ZMod N)ˣ →* D.Output :=
  match D with
  | .directed d hd D =>
    letI : NeZero d := ⟨fun hzero ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    D.reading.comp (ZMod.unitsMap hd)
  | .chord d hd D =>
    letI : NeZero d := ⟨fun hzero ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    D.reading.comp (chordMap hd)

theorem reading_eq_one_of_reduction_eq_one [NeZero N] (D : Acquisition N M) {x : (ZMod N)ˣ}
    (hx : ZMod.unitsMap D.level_dvd x = 1) : D.reading x = 1 := by
  cases D with
  | directed d hd D =>
    let : NeZero d := ⟨fun hzero ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    exact (congrArg D.reading hx).trans D.reading.map_one
  | chord d hd D =>
    let : NeZero d := ⟨fun hzero ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    change D.reading ((QuotientGroup.mk' (reversal d)) (ZMod.unitsMap hd x)) = 1
    change ZMod.unitsMap hd x = 1 at hx
    rw [hx, map_one, map_one]

end Acquisition

namespace Triangle

/-- The level of the triangle instance. -/
abbrev level : ℕ := 31 * 43 * 71

/-- The phase budget of the triangle instance. -/
abbrev budget : ℕ := 105

/-- The prime associated with each incidence. -/
def incidencePrime : Fin 6 → ℕ := ![3, 3, 5, 5, 7, 7]

/-- CRT representatives of the strides attached to the six incidences. -/
def representative : Fin 6 → ℕ := ![70220, 13207, 88538, 70650, 83639, 27994]

theorem representative_coprime (i : Fin 6) : (representative i).Coprime level := by
  fin_cases i <;> decide

/-- The six incidence strides, supported respectively at 31, 43, 31, 71, 43, and 71. -/
def witness (i : Fin 6) : (ZMod level)ˣ :=
  ZMod.unitOfCoprime (representative i) (representative_coprime i)

theorem witness_pow_prime (i : Fin 6) : witness i ^ incidencePrime i = 1 := by
  fin_cases i <;> decide

theorem witness_ne_one (i : Fin 6) : witness i ≠ 1 := by
  fin_cases i <;> decide

theorem witness_pow_budget (i : Fin 6) : witness i ^ budget = 1 := by
  have h : incidencePrime i ∣ budget := by fin_cases i <;> decide
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (witness_pow_prime i)).trans h)

/-- The eight divisors on which a physical detector can operate. -/
def divisor : Fin 8 → ℕ := ![1, 31, 43, 71, 31 * 43, 31 * 71, 43 * 71, level]

/-- The orders of the directed step groups in divisor order. -/
def groupOrder : Fin 8 → ℕ := ![1, 30, 42, 70, 30 * 42, 30 * 70, 42 * 70, 30 * 42 * 70]

private theorem divisor_dvd (i : Fin 8) : divisor i ∣ level := by
  fin_cases i <;> decide

private theorem exists_divisor_index {d : ℕ} (h : d ∣ level) : ∃ i, divisor i = d := by
  have h₁ := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime
    (n := 31 * 43) (m := 71) (by decide : (31 * 43).Coprime 71)).mpr h
  have h₂ := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime
    (n := 31) (m := 43) (by decide : Nat.Coprime 31 43)).mpr (Nat.gcd_dvd_right d (31 * 43))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp (Nat.gcd_dvd_right (d.gcd (31 * 43)) 31)
    with h₃ | h₃ <;>
  rcases (Nat.dvd_prime (by decide : Nat.Prime 43)).mp (Nat.gcd_dvd_right (d.gcd (31 * 43)) 43)
    with h₄ | h₄ <;>
  rcases (Nat.dvd_prime (by decide : Nat.Prime 71)).mp (Nat.gcd_dvd_right d 71)
    with h₅ | h₅
  all_goals rw [h₃, h₄] at h₂; rw [← h₂, h₅] at h₁
  · exact ⟨0, h₁⟩
  · exact ⟨3, h₁⟩
  · exact ⟨2, h₁⟩
  · exact ⟨6, h₁⟩
  · exact ⟨1, h₁⟩
  · exact ⟨5, h₁⟩
  · exact ⟨4, by change 31 * 43 = d; simpa only [Nat.mul_one] using h₁⟩
  · exact ⟨7, h₁⟩

private theorem card_directed (i : Fin 8) : Nat.card (ZMod (divisor i))ˣ = groupOrder i := by
  let : NeZero (divisor i) := ⟨fun hzero ↦
    (by decide : level ≠ 0) (Nat.eq_zero_of_zero_dvd (hzero ▸ divisor_dvd i))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hp₁ : Nat.totient 31 = 30 := Nat.totient_prime (by decide)
  have hp₂ : Nat.totient 43 = 42 := Nat.totient_prime (by decide)
  have hp₃ : Nat.totient 71 = 70 := Nat.totient_prime (by decide)
  fin_cases i
  · exact Nat.totient_one
  · exact hp₁
  · exact hp₂
  · exact hp₃
  · change Nat.totient (31 * 43) = 30 * 42
    rw [Nat.totient_mul (by decide : Nat.Coprime 31 43), hp₁, hp₂]
  · change Nat.totient (31 * 71) = 30 * 70
    rw [Nat.totient_mul (by decide : Nat.Coprime 31 71), hp₁, hp₃]
  · change Nat.totient (43 * 71) = 42 * 70
    rw [Nat.totient_mul (by decide : Nat.Coprime 43 71), hp₂, hp₃]
  · change Nat.totient (31 * 43 * 71) = 30 * 42 * 70
    rw [Nat.totient_mul (by decide : Nat.Coprime (31 * 43) 71),
      Nat.totient_mul (by decide : Nat.Coprime 31 43), hp₁, hp₂, hp₃]

/-- A certified hidden incidence, by omission of its support or collision at its prime. -/
def Hidden (j : Fin 8) (i : Fin 6) : Prop :=
  divisor j ∣ representative i - 1 ∨ incidencePrime i ^ 2 ∣ groupOrder j

instance (j : Fin 8) (i : Fin 6) : Decidable (Hidden j i) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem two_hidden : ∀ j k : Fin 8, ∃ i : Fin 6, Hidden j i ∧ Hidden k i := by
  decide

private theorem reduction_eq_one {d : ℕ} (hd : d ∣ level) {i : Fin 6}
    (h : d ∣ representative i - 1) : ZMod.unitsMap hd (witness i) = 1 := by
  apply Units.ext
  change (ZMod.castHom hd (ZMod d)) ((representative i : ℕ) : ZMod level) = 1
  rw [map_natCast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have hi : 1 ≤ representative i := by fin_cases i <;> decide
  exact (Nat.modEq_iff_dvd' hi).mpr h |>.symm

private theorem hidden_reading_eq_one (D : Acquisition level budget) (j : Fin 8) (i : Fin 6)
    (hD : divisor j = D.level) (h : Hidden j i) : D.reading (witness i) = 1 := by
  rcases h with h | h
  · exact D.reading_eq_one_of_reduction_eq_one (reduction_eq_one D.level_dvd (hD ▸ h))
  have hcard := card_directed j
  rw [hD] at hcard
  have hp : (incidencePrime i).Prime := by fin_cases i <;> decide
  have hm : ¬ incidencePrime i ^ 2 ∣ budget := by fin_cases i <;> decide
  cases D with
  | directed d hd D =>
    let : NeZero d := ⟨fun hzero ↦ (by decide : level ≠ 0) (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    change D.output (ZMod.unitsMap hd (witness i)) = 1
    exact D.output_eq_one_of_sq_dvd_card hp hm (hcard.symm ▸ h)
      (by rw [← map_pow, witness_pow_prime, map_one])
  | chord d hd D =>
    let : NeZero d := ⟨fun hzero ↦ (by decide : level ≠ 0) (Nat.eq_zero_of_zero_dvd (hzero ▸ hd))⟩
    have hrev : Nat.card (reversal d) ∣ 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one (by simp)
    have hcop : (incidencePrime i ^ 2).Coprime (Nat.card (reversal d)) := by
      have hc : (incidencePrime i ^ 2).Coprime 2 := by fin_cases i <;> decide
      exact hc.coprime_dvd_right hrev
    have hcard' : incidencePrime i ^ 2 ∣ Nat.card (reversal d) * Nat.card (Chord d) :=
      (reversal d).card_mul_index.symm ▸ (hcard.symm ▸ h)
    change D.output (chordMap hd (witness i)) = 1
    exact D.output_eq_one_of_sq_dvd_card hp hm (hcop.dvd_of_dvd_mul_left hcard')
      (by rw [← map_pow, witness_pow_prime, map_one])

/-- Any two physical acquisitions miss the same nonidentity stride of order dividing 105. -/
theorem two_acquisitions_miss (D E : Acquisition level budget) :
    ∃ x : (ZMod level)ˣ, x ≠ 1 ∧ x ^ budget = 1 ∧ D.reading x = 1 ∧ E.reading x = 1 := by
  obtain ⟨j, hj⟩ := exists_divisor_index D.level_dvd
  obtain ⟨k, hk⟩ := exists_divisor_index E.level_dvd
  obtain ⟨i, hi, hi'⟩ := two_hidden j k
  exact ⟨witness i, witness_ne_one i, witness_pow_budget i,
    hidden_reading_eq_one D j i hj hi, hidden_reading_eq_one E k i hk hi'⟩

end Triangle

end TDCSG.Continuation.CyclicSensor
