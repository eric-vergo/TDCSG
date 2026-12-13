/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodeBasic
public import TDCSG.Physics.SpinHolonomy
public import TDCSG.Suspension.ClockPath
import Mathlib.Tactic.FinCases

/-!
# Fibonacci words from fivefold returns

* For each normalized intercept, every prefix is a valid disk path. Its successive
  return lengths are five plus the successive differences of the rotation floors.
* Intercepts 1/10 and 1/5 realize the two records of `Code.six`.
* At intercept α the substitution 1 ↦ 10, 0 ↦ 1 carries each prefix of length n
  to the prefix of length n + ⌊(n + 1)α⌋. These lengths are the positions of ones.
-/

@[expose] public section

namespace TDCSG.Physics.Fibonacci

open Set Suspension CriticalRadius.IntervalWalk
open scoped goldenRatio

noncomputable section

/-- Signed-time wrap record in the half-open chart. -/
def lower (x : ℝ) (k : ℤ) : ℤ :=
  ⌊x + ((k : ℝ) + 1) * alpha⌋ - ⌊x + k * alpha⌋

/-- Binary record of actual six-letter returns. -/
def record (x : ℝ) (k : ℕ) : Bool :=
  decide ((fiveChord.word (fiveChord.next^[k] (fiveChord.phase x))).length = 6)

theorem lower_binary (x : ℝ) (k : ℤ) : lower x k = 0 ∨ lower x k = 1 := by
  have h := Int.floor_mono (show x + k * alpha ≤ x + ((k : ℝ) + 1) * alpha by
    linarith [alpha_mem_Ioo.1])
  have h' := Int.floor_mono (show x + ((k : ℝ) + 1) * alpha ≤ x + k * alpha + 1 by
    linarith [alpha_mem_Ioo.2])
  rw [Int.floor_add_one] at h'
  unfold lower
  omega

theorem path_valid {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase x) n)
      (fiveChord.point (fiveChord.phase x)) (fiveChord.point (fiveChord.phase x)) :=
  fiveChord.path_valid (fiveChord.phase_mem hx) n

theorem return_length {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    ((fiveChord.word (fiveChord.next^[k] (fiveChord.phase x))).length : ℤ) =
      5 + lower x k := by
  have h := fiveChord_path_length hx (k + 1)
  rw [Chord.path_add, List.length_append, Nat.cast_add, fiveChord_path_length hx,
    clock_eq _ _ _ hx, clock_eq _ _ _ hx, Chord.path, Chord.path, List.append_nil] at h
  apply Int.cast_injective (α := ℝ)
  unfold lower
  push_cast at h ⊢
  linarith

theorem record_eq {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    record x k = true ↔ lower x k = 1 := by
  rw [record, decide_eq_true_eq]
  have := return_length hx k
  omega

/-- The two starting points in normalized chord coordinates. -/
def seed (b : Bool) : ℝ := if b then 1 / 5 else 1 / 10

theorem seed_mem (b : Bool) : seed b ∈ Ico 0 1 := by cases b <;> norm_num [seed]

private theorem alpha_bounds : 618 / 1000 < alpha ∧ alpha < 619 / 1000 := by
  rw [alpha_eq_sub_one]
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

private def crossings (b : Bool) (i : Fin 7) : ℤ :=
  if i < 2 then 0 else if i = 2 then 1 else if i = 3 then (if b then 2 else 1)
  else if i = 4 then 2 else 3

private theorem seed_floor (b : Bool) (i : Fin 7) :
    ⌊seed b + i.val * alpha⌋ = crossings b i := by
  rw [Int.floor_eq_iff]
  cases b <;> fin_cases i <;> norm_num [seed, crossings] <;>
    constructor <;> linarith [alpha_bounds.1, alpha_bounds.2]

/-- Chronological records before any cyclic permutation of the memory. -/
theorem six_returns (b : Bool) : (fun i : Fin 6 => record (seed b) i.val) = Code.six b := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [record_eq (seed_mem b), lower, Int.cast_natCast]
  have h := seed_floor b i.succ
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h
  rw [h, ← Fin.val_castSucc i, seed_floor]
  exact (by decide : ∀ b i, crossings b (Fin.succ i) - crossings b i.castSucc = 1 ↔
    Code.six b i = true) b i

/-- Moving the last bit to the front creates two consecutive zeros. -/
theorem shift_five_illegal (b : Bool) {x : ℝ} (hx : x ∈ Ico 0 1) :
    (fun i : Fin 6 => record x i.val) ≠ Code.shift (Code.six b) 5 := by
  intro he
  have hz (i : Fin 6) (hi : i = 0 ∨ i = 1) : lower x i.val = 0 := by
    rcases lower_binary x i.val with h | h
    · exact h
    have hbit := (record_eq hx i.val).mpr h
    have hfalse : Code.shift (Code.six b) 5 i = false := by
      rcases hi with rfl | rfl <;> cases b <;> decide
    exact absurd ((congrFun he i).symm.trans hbit) (by simp [hfalse])
  have h₀ := hz 0 (Or.inl rfl)
  have h₁ := hz 1 (Or.inr rfl)
  have h₂ : 1 ≤ ⌊x + 2 * alpha⌋ := by
    rw [Int.le_floor, Int.cast_one]
    linarith [hx.1, alpha_bounds.1]
  norm_num [lower, Int.floor_eq_zero_iff.mpr hx] at h₀ h₁
  have := Int.floor_eq_zero_iff.mpr h₀
  omega

/-- The first bit of the substituted block with index `n`. -/
def start (n : ℕ) : ℕ := n + ⌊(n + 1 : ℝ) * alpha⌋.toNat

theorem start_cast (n : ℕ) : (start n : ℤ) = n + ⌊(n + 1 : ℝ) * alpha⌋ := by
  have := alpha_mem_Ioo.1
  rw [start, Nat.cast_add, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]

theorem start_beatty (n : ℕ) : (start n : ℤ) = ⌈(n + 1 : ℝ) / alpha⌉ - 2 := by
  rw [eq_sub_iff_add_eq, eq_comm, Int.ceil_eq_iff, start_cast,
    show (n + 1 : ℝ) / alpha = (n + 1) * (alpha + 1) by
      rw [alpha_eq_sub_one, sub_add_cancel, div_eq_iff (by linarith [Real.one_lt_goldenRatio])]
      linear_combination -(n + 1 : ℝ) * Real.goldenRatio_sq]
  have h := (alpha_irrational.natCast_mul (show n + 1 ≠ 0 by omega)).ne_int
  push_cast at h ⊢
  constructor
  · linarith [(Int.floor_le ((n + 1 : ℝ) * alpha)).lt_of_ne (h _).symm]
  · linarith [Int.lt_floor_add_one ((n + 1 : ℝ) * alpha)]

theorem characteristic_bit (n : ℕ) :
    record alpha n = true ↔
      ⌊((n : ℝ) + 2) * alpha⌋ - ⌊((n : ℝ) + 1) * alpha⌋ = 1 := by
  rw [record_eq ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩, lower, Int.cast_natCast,
    show alpha + ((n : ℝ) + 1) * alpha = (n + 2) * alpha by ring,
    show alpha + (n : ℝ) * alpha = (n + 1) * alpha by ring]

private theorem step (n : ℕ) :
    start (n + 1) = start n + 1 + (record alpha n).toNat := by
  have h := lower_binary alpha n
  unfold lower at h
  rw [Int.cast_natCast, show alpha + ((n : ℝ) + 1) * alpha = (n + 2) * alpha by ring,
    show alpha + (n : ℝ) * alpha = (n + 1) * alpha by ring] at h
  have h₁ := start_cast (n + 1)
  push_cast at h₁
  rw [add_assoc (n : ℝ), one_add_one_eq_two] at h₁
  have h₂ := start_cast n
  have h₃ := characteristic_bit n
  cases he : record alpha n <;> simp [he] at h₃ ⊢ <;> omega

private theorem start_iff (k n : ℕ) :
    start n = k ↔ ((k : ℝ) + 1) * alpha < n + 1 ∧
      (n : ℝ) + 1 ≤ (k + 2) * alpha := by
  rw [← Nat.cast_inj (R := ℤ), start_beatty, sub_eq_iff_eq_add, Int.ceil_eq_iff,
    lt_div_iff₀ alpha_mem_Ioo.1, div_le_iff₀ alpha_mem_Ioo.1]
  push_cast
  rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]

/-- Exactly the substituted block starts carry ones. -/
theorem ones (k : ℕ) : record alpha k = true ↔ ∃ n, start n = k := by
  rw [characteristic_bit]
  have ha := alpha_mem_Ioo.1
  constructor
  · intro he
    refine ⟨⌊((k : ℝ) + 1) * alpha⌋.toNat, (start_iff _ _).mpr ?_⟩
    rw [← Int.cast_natCast (⌊((k : ℝ) + 1) * alpha⌋.toNat),
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
    refine ⟨Int.lt_floor_add_one _, ?_⟩
    have h := Int.floor_le (((k : ℝ) + 2) * alpha)
    rw [sub_eq_iff_eq_add.mp he, Int.cast_add, Int.cast_one] at h
    linarith
  · rintro ⟨n, hn⟩
    obtain ⟨h₁, h₂⟩ := (start_iff _ _).mp hn
    have he : ⌊((k : ℝ) + 1) * alpha⌋ = n := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨by linarith [alpha_mem_Ioo.2], h₁⟩
    have he' : ⌊((k : ℝ) + 2) * alpha⌋ = (n : ℤ) + 1 := by
      rw [Int.floor_eq_iff, Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact ⟨h₂, by linarith [alpha_mem_Ioo.2]⟩
    omega

theorem start_strictMono : StrictMono start :=
  strictMono_nat_of_lt_succ fun n => by have := step n; omega

private theorem second_zero {n : ℕ} (h : record alpha n = true) :
    record alpha (start n + 1) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, ones]
  rintro ⟨m, hm⟩
  have hmn : n < m := start_strictMono.lt_iff_lt.mp (by omega)
  have hle := start_strictMono.monotone (show n + 1 ≤ m from hmn)
  rw [step, h, Bool.toNat_true] at hle
  omega

/-- Fibonacci substitution, with one the more frequent letter. -/
def substBit (b : Bool) : List Bool := if b then [true, false] else [true]

/-- First `n` actual wrap bits of the characteristic word. -/
def prefixBits (n : ℕ) : List Bool := (List.range n).map (record alpha)

theorem prefix_succ (n : ℕ) : prefixBits (n + 1) = prefixBits n ++ [record alpha n] := by
  simp [prefixBits, List.range_succ]

/-- Substitution fixes the infinite word, witnessed on an unbounded family of prefixes. -/
theorem fixed_point (n : ℕ) : (prefixBits n).flatMap substBit = prefixBits (start n) := by
  induction n with
  | zero =>
    have h := Int.floor_eq_zero_iff.mpr ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩
    simp [start, prefixBits, h]
  | succ n ih =>
    have h := (ones (start n)).mpr ⟨n, rfl⟩
    rw [prefix_succ, List.flatMap_append, ih, step]
    cases he : record alpha n
    · simp [prefix_succ, h, substBit]
    · simp [prefix_succ, h, second_zero he, substBit]

/-- Both records give 33 letters and the same signed matrix at period (3,6). -/
theorem six_transport (b : Bool) :
    (fiveChord.path (fiveChord.phase (seed b)) 6).length = 33 ∧
    liftedWord 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase (seed b)) 6)
      (fiveChord.point (fiveChord.phase (seed b))) =
        -Family.affineFrame (fiveChord.period (3, 6)) := by
  have h : ⌊seed b + (6 : ℕ) * alpha⌋ = 3 := seed_floor b 6
  constructor
  · have he := fiveChord_path_length (seed_mem b) 6
    rw [clock_eq _ _ _ (seed_mem b), h] at he
    norm_num at he
    exact_mod_cast he
  · rw [five_lifted_path (seed_mem b), h]
    norm_num [fiveSign]

end

end TDCSG.Physics.Fibonacci
