/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.RepeatWord
public import TDCSG.CriticalRadius.IntervalOrbit
public import Mathlib.Algebra.FreeMonoid.Basic
import TDCSG.Family.ShiftWord

/-!
# Fivefold loop histories

Each symbol records a full counterclockwise turn around one centre. The sharp disk
word and the evaluation of a history in a monoid are separate maps.
-/

@[expose] public section

open Metric TDCSG.Family TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.Continuation.LoopGrowth

/-- Which fivefold disk completes a counterclockwise turn. -/
inductive DiskLoop
  | left
  | right
  deriving DecidableEq, Repr

namespace DiskLoop

/-- The inverse generator at the chosen centre. -/
def letter : DiskLoop → Letter
  | .left => .aInv
  | .right => .bInv

/-- The five chronological inverse turns around this centre. -/
def word (d : DiskLoop) : List Letter := List.replicate 5 d.letter

end DiskLoop

/-- A history is a finite chronological list of completed loops, with concatenation. -/
abbrev History := FreeMonoid DiskLoop

/-- Read a history as a word in the sharp disk generators. -/
def diskWord : History →* FreeMonoid Letter :=
  FreeMonoid.lift fun d ↦ FreeMonoid.ofList d.word

/-- The sharp chronological list underlying a history. -/
def letters (w : History) : List Letter := (diskWord w).toList

/-- Arbitrarily chosen loop values extend to a chronological evaluation. -/
def evaluate {M : Type*} [Monoid M] (x y : M) : History →* M :=
  FreeMonoid.lift fun d ↦ match d with
    | .left => x
    | .right => y

@[simp] theorem letters_one : letters 1 = [] := rfl

@[simp] theorem letters_of (d : DiskLoop) : letters (FreeMonoid.of d) = d.word := by
  simp [letters, diskWord]

@[simp] theorem letters_mul (u v : History) : letters (u * v) = letters u ++ letters v := by
  simp [letters]

@[simp] theorem evaluate_left {M : Type*} [Monoid M] (x y : M) :
    evaluate x y (FreeMonoid.of .left) = x := by
  simp [evaluate]

@[simp] theorem evaluate_right {M : Type*} [Monoid M] (x y : M) :
    evaluate x y (FreeMonoid.of .right) = y := by
  simp [evaluate]

private theorem valid_replicate (l : Letter) (s : ℝ) (k : ℕ) (z : ℂ)
    (hz : z ∈ closedBall l.center s) : WordValid 5 s (List.replicate k l) z z := by
  induction k generalizing z with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨hz, hz, ih _ (by rwa [mem_closedBall, l.dist_glob, ← mem_closedBall])⟩

private theorem global_replicate (l : Letter) (k : ℕ) (z : ℂ) :
    globalWord 5 (List.replicate k l) z = l.center + l.factor 5 ^ k * (z - l.center) := by
  induction k generalizing z with
  | zero => simp [globalWord]
  | succ k ih =>
    rw [List.replicate_succ, globalWord, ih, Letter.glob, add_sub_cancel_left, pow_succ, mul_assoc]

private theorem dist_zero_center (d : DiskLoop) : dist 0 d.letter.center = 1 := by
  cases d <;> simp [DiskLoop.letter, Letter.center, leftCenter, rightCenter]

/-- The full turn is legal on the closed disk exactly from radius one. -/
theorem DiskLoop.wordValid_iff (d : DiskLoop) (s : ℝ) :
    WordValid 5 s d.word 0 0 ↔ 1 ≤ s := by
  have hmem : (0 : ℂ) ∈ closedBall d.letter.center s ↔ 1 ≤ s := by
    rw [mem_closedBall, dist_zero_center]
  exact ⟨fun h ↦ hmem.mp h.1, fun h ↦ valid_replicate _ _ _ _ (hmem.mpr h)⟩

theorem DiskLoop.global_word (d : DiskLoop) : globalWord 5 d.word = id := by
  have h : Letter.factor 5 .a ^ 5 = 1 := exp_rotationAngle_pow_self (by decide : 5 ≠ 0)
  have hf : d.letter.factor 5 ^ 5 = 1 := by
    rw [Letter.factor] at h
    cases d <;> simp only [DiskLoop.letter, Letter.factor] <;>
      simpa only [← inv_pow, ← Complex.exp_neg, neg_neg, inv_one] using congrArg Inv.inv h
  funext z
  rw [word, global_replicate, hf, one_mul]
  simp

theorem DiskLoop.strict_iff (d : DiskLoop) (r : ℝ) :
    (∃ s < r, WordValid 5 s d.word 0 0) ↔ 1 < r := by
  simp only [wordValid_iff]
  exact ⟨fun ⟨_, hs, h⟩ ↦ h.trans_lt hs, fun h ↦ ⟨1, h, le_rfl⟩⟩

theorem global_letters (w : History) : globalWord 5 (letters w) = id := by
  induction w using FreeMonoid.inductionOn with
  | one => rfl
  | of d => simpa using d.global_word
  | mul u v hu hv =>
    funext z
    rw [letters_mul, globalWord_append, hu, hv]
    rfl

theorem valid_letters (w : History) : WordValid 5 1 (letters w) 0 0 := by
  induction w using FreeMonoid.inductionOn with
  | one => trivial
  | of d => simpa using (d.wordValid_iff 1).mpr le_rfl
  | mul u v hu hv =>
    rw [letters_mul, wordValid_append_iff, global_letters]
    exact ⟨hu, hv⟩

/-- Every nonempty history is strictly valid at zero exactly above radius one. -/
theorem strict_letters_iff {w : History} (hw : w ≠ 1) (r : ℝ) :
    (∃ s < r, WordValid 5 s (letters w) 0 0) ↔ 1 < r := by
  refine ⟨?_, fun h ↦ ⟨1, h, valid_letters w⟩⟩
  rintro ⟨s, hs, hvalid⟩
  cases w using FreeMonoid.mulCasesOn with
  | one => exact (hw rfl).elim
  | of_mul d v =>
    rw [letters_mul, letters_of, wordValid_append_iff] at hvalid
    exact ((d.wordValid_iff s).1 hvalid.1).trans_lt hs

theorem apply_letters (w : History) {r : ℝ} (hr : 1 ≤ r) :
    applyWord 5 r (letters w) 0 = 0 := by
  rw [applyWord_eq_globalWord_of_valid ((valid_letters w).mono hr), global_letters, id_eq]

theorem letters_injective : Function.Injective letters := by
  intro u
  induction u using FreeMonoid.inductionOn' with
  | one =>
    intro v h
    cases v using FreeMonoid.mulCasesOn with
    | one => rfl
    | of_mul d v => simp [DiskLoop.word, List.replicate_succ] at h
  | of_mul d u ih =>
    intro v h
    cases v using FreeMonoid.mulCasesOn with
    | one => simp [DiskLoop.word, List.replicate_succ] at h
    | of_mul e v =>
      simp only [letters_mul, letters_of] at h
      have hde : d = e := by
        have hhead := congrArg List.head? h
        cases d <;> cases e <;>
          simp_all [DiskLoop.word, DiskLoop.letter, List.replicate_succ]
      subst e
      exact congrArg (fun w ↦ FreeMonoid.of d * w) (ih (List.append_cancel_left h))

theorem length_letters (w : History) : (letters w).length = 5 * w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul d w ih =>
    rw [letters_mul, letters_of, List.length_append, ih, FreeMonoid.toList_of_mul]
    simp [DiskLoop.word, Nat.mul_succ, Nat.add_comm]

theorem count_letters (d : DiskLoop) (w : History) :
    (letters w).count d.letter = 5 * w.toList.count d := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul e w ih =>
    rw [letters_mul, letters_of, List.count_append, ih, FreeMonoid.toList_of_mul]
    cases d <;> cases e <;>
      simp [DiskLoop.word, DiskLoop.letter, Nat.mul_succ, Nat.add_comm]

theorem inverse_of_mem_letters (w : History) {l : Letter} (hl : l ∈ letters w) :
    l = .aInv ∨ l = .bInv := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp at hl
  | of_mul d w ih =>
    rw [letters_mul, letters_of, List.mem_append] at hl
    obtain hd | hw := hl
    · cases d <;> simp [DiskLoop.word, DiskLoop.letter] at hd <;> simp [hd]
    · exact ih hw

end TDCSG.Continuation.LoopGrowth
