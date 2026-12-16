/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.FactorLeakPuncture

/-! # An eight-row interval table within one fivefold return path -/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Physics TDCSG.Physics.Code TDCSG.Suspension

namespace TDCSG.Tiling.SampleTable

open FactorLeak

/-- Zero-based starting returns, ordered by the resulting interval table. -/
def start : Fin 8 → ℕ := ![0, 5, 2, 7, 1, 6, 3, 8]

/-- Taps in interval order, as indices into the original list of taps. -/
def order : Fin 4 → Fin 4 := ![3, 1, 2, 0]

/-- All sixteen bits of the phase-zero prefix, in chronological order. -/
def returnBits : Fin 16 → Bool :=
  ![false, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, false]

/-- All tapped times lie in the same sixteen-return prefix. -/
def time (i : Fin 8) (j : Fin 4) : Fin 16 :=
  ⟨start i + Puncture.taps j, (by decide : ∀ i j, start i + Puncture.taps j < 16) i j⟩

/-- The tapped prefix in the original order of the four sites. -/
def row (i : Fin 8) (j : Fin 4) : Bool := returnBits (time i j)

private theorem zero_mem : (0 : ℝ) ∈ Ico 0 1 := by norm_num

/-- The returnBits is a single legal closed disk path with sixteen successive returns. -/
theorem path_valid :
    WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase 0) 16)
      (fiveChord.point (fiveChord.phase 0)) (fiveChord.point (fiveChord.phase 0)) :=
  Fibonacci.path_valid zero_mem 16

private theorem alpha_bounds : (61803 / 100000 : ℝ) ≤ alpha ∧ alpha ≤ 61804 / 100000 := by
  rw [alpha_eq_sub_one]
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

private def goldenCount (k : ℕ) : ℕ := 61803 * k / 100000

private theorem golden_floor (k : ℕ) (hk : k < 35) :
    ⌊(k : ℝ) * alpha⌋ = goldenCount k := by
  have hb := (by decide : ∀ k : Fin 35,
    goldenCount k.val * 100000 ≤ 61803 * k.val ∧
      61804 * k.val < (goldenCount k.val + 1) * 100000) ⟨k, hk⟩
  have hl : (goldenCount k : ℝ) * 100000 ≤ 61803 * (k : ℝ) := by exact_mod_cast hb.1
  have hu : 61804 * (k : ℝ) < (goldenCount k + 1 : ℝ) * 100000 := by exact_mod_cast hb.2
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · linarith [mul_le_mul_of_nonneg_left alpha_bounds.1 (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [mul_le_mul_of_nonneg_left alpha_bounds.2 (Nat.cast_nonneg (α := ℝ) k)]

private def rationalCount (k : ℕ) : ℕ := 8 * k / 13

private theorem rational_floor (k : ℕ) : ⌊(k : ℝ) * (8 / 13)⌋ = rationalCount k := by
  have hl : (rationalCount k : ℝ) * 13 ≤ 8 * (k : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (8 * k) 13
  have hu : 8 * (k : ℝ) < (rationalCount k + 1 : ℝ) * 13 := by
    exact_mod_cast (show 8 * k < (rationalCount k + 1) * 13 by
      simpa [rationalCount, Nat.add_mul] using
        (Nat.lt_div_mul_add (a := 8 * k) (by decide : 0 < 13)))
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor <;> linarith

private theorem golden_bit (k : ℕ) (hk : k < 34) :
    Fibonacci.record 0 k = decide ((goldenCount (k + 1) : ℤ) - goldenCount k = 1) := by
  rw [Bool.eq_iff_iff, Fibonacci.record_eq zero_mem, Fibonacci.lower,
    Int.cast_natCast, zero_add, zero_add, ← Nat.cast_add_one, golden_floor _ (by omega),
    golden_floor _ (by omega), decide_eq_true_eq]

private theorem rational_bit (k : ℕ) :
    Sturmian.bit (8 / 13) 0 k = decide ((rationalCount (k + 1) : ℤ) - rationalCount k = 1) := by
  simp only [Sturmian.bit, zero_add, rational_floor]

/-- Every plotted bit is an actual return bit of the phase-zero path. -/
theorem prefix_eq (k : Fin 16) : Fibonacci.record 0 k.val = returnBits k := by
  rw [golden_bit _ (by omega)]
  exact (by decide : ∀ k : Fin 16,
    decide ((goldenCount (k.val + 1) : ℤ) - goldenCount k.val = 1) = returnBits k) k

theorem return_length_eq (k : Fin 16) :
    ((fiveChord.word (fiveChord.next^[k.val] (fiveChord.phase 0))).length : ℤ) =
      if returnBits k then 6 else 5 := by
  rw [Fibonacci.return_length zero_mem]
  have hbit := Fibonacci.record_eq zero_mem k.val
  rw [prefix_eq] at hbit
  cases hb : returnBits k with
  | false =>
    have hn := mt hbit.mpr (by simp [hb])
    rcases Fibonacci.lower_binary 0 k.val with hz | ho
    · simp [hz]
    · exact (hn ho).elim
  | true => simp [hbit.mp hb]

/-- An exact rational mechanical word reproduces the entire plotted prefix. -/
theorem rational_prefix_eq (k : Fin 16) : Sturmian.bit (8 / 13) 0 k.val = returnBits k := by
  rw [rational_bit]
  exact (by decide : ∀ k : Fin 16,
    decide ((rationalCount (k.val + 1) : ℤ) - rationalCount k.val = 1) = returnBits k) k

/-- The rational and golden records agree through index 32 and split at index 33. -/
theorem first_difference :
    (∀ k < 33, Fibonacci.record 0 k = Sturmian.bit (8 / 13) 0 k) ∧
      Fibonacci.record 0 33 = true ∧ Sturmian.bit (8 / 13) 0 33 = false := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · rw [golden_bit _ (by omega), rational_bit]
    exact (by decide : ∀ k : Fin 33,
      decide ((goldenCount (k.val + 1) : ℤ) - goldenCount k.val = 1) =
        decide ((rationalCount (k.val + 1) : ℤ) - rationalCount k.val = 1)) ⟨k, hk⟩
  · rw [golden_bit _ (by decide)]
    decide
  · rw [rational_bit]
    decide

/-- The rational control repeats after thirteen returns. -/
theorem rational_periodic : Function.Periodic (Sturmian.bit (8 / 13) 0) 13 := by
  have h (k : ℕ) : rationalCount (k + 13) = rationalCount k + 8 := by
    rw [rationalCount, Nat.mul_add, Nat.mul_comm 8 13,
      Nat.add_mul_div_left _ _ (by decide : 0 < 13)]
    rfl
  intro k
  rw [rational_bit, rational_bit, show k + 13 + 1 = k + 1 + 13 by omega,
    h, h, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]

/-- Sampling the eight starts uses the same path and the same four relative taps. -/
theorem row_eq (i : Fin 8) (j : Fin 4) :
    Fibonacci.record 0 (start i + Puncture.taps j) = row i j :=
  prefix_eq (time i j)

theorem order_injective : Function.Injective order := by decide

/-- The hits at interval site `j` are exactly the four consecutive rows after row `j`. -/
theorem interval (i : Fin 8) (j : Fin 4) :
    row i (order j) = true ↔ j.val < i.val ∧ i.val ≤ j.val + 4 := by
  exact (by decide : ∀ i j, row i (order j) = true ↔ j.val < i.val ∧ i.val ≤ j.val + 4) i j

/-- The two masks of logical zero use rows 0 and 4, and those of logical one use 2 and 6. -/
def codeRow (p : Bool × Bool) : Fin 8 :=
  ⟨(if p.1 then 2 else 0) + (if p.2 then 4 else 0), by split <;> split <;> decide⟩

theorem codeRow_iff (i : Fin 8) : (∃ p, codeRow p = i) ↔ i.val % 2 = 0 :=
  (by decide : ∀ i, (∃ p, codeRow p = i) ↔ i.val % 2 = 0) i

theorem codeRow_eq (p : Bool × Bool) : row (codeRow p) = Puncture.row p :=
  (by decide : ∀ p, row (codeRow p) = Puncture.row p) p

/-- These are the actual two columns of the coherent encoder on the four selected rows. -/
theorem column_eq (i : Bool) (p : Bool × Bool) :
    Puncture.column i (row (codeRow p)) = ket i p.1 * uniform Bool := by
  rw [codeRow_eq, Puncture.column, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    have hinj : Function.Injective Puncture.row := by decide
    exact ite_eq_right fun h ↦ (hq (hinj h)).elim
  · simp

theorem encoder_support (w : Fin 4 → Bool) :
    (∃ b, Puncture.column b w ≠ 0) ↔ ∃ p, row (codeRow p) = w := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra h
    apply hb
    unfold Puncture.column
    apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    intro hp
    exact (h ⟨p, (codeRow_eq p).trans hp⟩).elim
  · rintro ⟨p, rfl⟩
    refine ⟨p.1, ?_⟩
    rw [column_eq]
    simp [ket, uniform]

/-- Among the eight sampled rows the encoder uses exactly the even ones. -/
theorem column_support (i : Fin 8) :
    (∃ b, Puncture.column b (row i) ≠ 0) ↔ i.val % 2 = 0 := by
  rw [encoder_support, ← codeRow_iff]
  have hr : Function.Injective row := by decide
  simp only [hr.eq_iff]

end TDCSG.Tiling.SampleTable
