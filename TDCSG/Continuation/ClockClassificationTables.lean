/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationSine

/-!
# Multiplicative reciprocal tables

For normalized alternating coefficients supported on odd indices, the sine
equation leaves exactly five arithmetic rows. Four multiply completely.
The fifth multiplies on coprime pairs and has nonzero midpoint mass.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open Real

/-- The normalized finite sine criterion and the associated alternating sequence.
The analytic interpretation as weighted reciprocity is a separate question. -/
structure ReciprocalTable (q : ℕ) (c : ℕ → ℝ) : Prop where
  size : 2 ≤ q
  even : Even q
  one : c 1 = 1
  add : ∀ n, c (n + q) = -c n
  nonneg : ∀ n < q, 0 ≤ c n
  vanish : ∀ n, c (2 * n) = 0
  fixed : Fixed (q / 2) (fun i ↦ c (2 * i + 1))

/-- Four primitive rows and one row corrected at multiples of three. -/
def ArithmeticRow (q : ℕ) (c : ℕ → ℝ) : Prop :=
  PrimitiveSize q ∧ c = row q ∨ q = 6 ∧ c = twelve

variable {q : ℕ} {c : ℕ → ℝ}

theorem PrimitiveSize.table (hs : PrimitiveSize q) : ReciprocalTable q (row q) := by
  have hq : 2 ≤ q := by unfold PrimitiveSize at hs; omega
  have he : Even q := by rcases hs with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hq, he, by simp [row, Nat.mod_eq_of_lt (show 1 < 2 * q by omega), show 1 < q by omega],
    row_add (.inl hs), fun _ h ↦ row_nonneg h, row_even q, hs.fixed⟩

theorem twelve_table : ReciprocalTable 6 twelve := by
  have h₁ : twelve 1 = 1 := by norm_num [twelve, chi, singleCoefficient, alternating]
  refine ⟨by decide, by decide, h₁, twelve_add, ?_, twelve_even,
    (six_bins_iff h₁ twelve_add twelve_even).mpr rfl⟩
  intro n hn
  have hs : 1 ≤ √(3 : ℝ) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg (3 : ℝ)]
  interval_cases n <;> norm_num [twelve, chi, singleCoefficient, alternating]

private theorem ReciprocalTable.nonunit_zero (ht : ReciprocalTable q c) (hs : PrimitiveSize q)
    (hm : UnitMul q c) {i : ℕ} (hi : 2 * i + 1 < q) (hu : ¬(2 * i + 1).Coprime (2 * q)) :
    c (2 * i + 1) = 0 := by
  have hl := fun j (hj : LowerUnit q j) ↦
    hm.lower ht.size ht.even ht.one ht.add ht.nonneg hj
  rcases hs with rfl | rfl | rfl | rfl
  · have : i < 1 := by omega
    interval_cases i; contradiction
  · have : i < 2 := by omega
    interval_cases i <;> contradiction
  · have h₅ := ht.fixed.twenty ((hl 3 (by decide)).trans ht.one.symm)
    have : i < 5 := by omega
    interval_cases i <;> first | exact h₅ | contradiction
  · obtain ⟨h₃, h₉⟩ := ht.fixed.twentyFour ((hl 5 (by decide)).trans ht.one.symm)
    have : i < 6 := by omega
    interval_cases i <;> first | exact h₃ | exact h₉ | contradiction

private theorem ReciprocalTable.eq_row (ht : ReciprocalTable q c) (hs : PrimitiveSize q)
    (hm : UnitMul q c) : c = row q := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < q
    · rcases Nat.even_or_odd n with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [← two_mul, ht.vanish, row_even]
      · unfold row
        split
        next hu =>
          have hr : (2 * i + 1) % (2 * q) < q := by rwa [Nat.mod_eq_of_lt (by omega)]
          rw [ite_eq_left hr]
          exact hm.lower ht.size ht.even ht.one ht.add ht.nonneg ⟨hu, hr⟩
        next hu => exact ht.nonunit_zero hs hm hn hu
    · have hq := ht.size
      obtain ⟨k, rfl⟩ : ∃ k, n = k + q := ⟨n - q, by omega⟩
      rw [ht.add, row_add (.inl hs), ih k (by omega)]

theorem ReciprocalTable.arithmetic (ht : ReciprocalTable q c) (hm : UnitMul q c) :
    ArithmeticRow q c := by
  rcases hm.size ht.size ht.even ht.one ht.add ht.nonneg with hs | rfl
  · exact .inl ⟨hs, ht.eq_row hs hm⟩
  · exact .inr ⟨rfl, (six_bins_iff ht.one ht.add ht.vanish).mp ht.fixed⟩

/-- All and only the five explicit rows satisfy the finite sine criterion
and multiply on coprime integer arguments. -/
theorem reciprocal_coprime_iff :
    ReciprocalTable q c ∧ CoprimeMul c ↔ ArithmeticRow q c := by
  constructor
  · rintro ⟨ht, hm⟩
    exact ht.arithmetic (hm.onUnits ht.add)
  · rintro (⟨hs, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hs.table, fun i j _ ↦ row_mul (.inl hs) i j⟩
    · exact ⟨twelve_table, twelve_coprime⟩

/-- Multiplication on unit residues is already a sufficient test. -/
theorem reciprocal_units_iff :
    ReciprocalTable q c ∧ UnitMul q c ↔ ArithmeticRow q c := by
  refine ⟨fun ⟨ht, hm⟩ ↦ ht.arithmetic hm, fun h ↦ ?_⟩
  obtain ⟨ht, hm⟩ := reciprocal_coprime_iff.mpr h
  exact ⟨ht, hm.onUnits ht.add⟩

/-- Complete multiplication retains precisely the four primitive sign tables. -/
theorem reciprocal_complete_iff :
    (ReciprocalTable q c ∧ ∀ i j, c (i * j) = c i * c j) ↔ PrimitiveSize q ∧ c = row q := by
  constructor
  · rintro ⟨ht, hm⟩
    rcases ht.arithmetic (fun i j _ _ ↦ hm i j) with h | ⟨_, rfl⟩
    · exact h
    · exact (twelve_not_complete (hm 3 3)).elim
  · rintro ⟨hs, rfl⟩
    exact ⟨hs.table, row_mul (.inl hs)⟩

end

end TDCSG.Continuation.ReciprocalGrid
