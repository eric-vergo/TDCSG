/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.LoopGrowthBlocks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The sharp letter clock of a loop history

The length ratio is measured in actual disk letters. A marked block scales the length by its
exponent, so the logarithm of this ratio is additive under consecutive blocks.
-/

@[expose] public section

namespace TDCSG.Continuation.LoopGrowth

/-- Total number of sharp disk letters. -/
def letterCount (v : History) : ℕ := (letters v).length

@[simp] theorem letterCount_one : letterCount 1 = 0 := rfl

@[simp] theorem letterCount_of (d : DiskLoop) : letterCount (FreeMonoid.of d) = 5 := by
  simp [letterCount, DiskLoop.word]

@[simp] theorem letterCount_mul (u v : History) :
    letterCount (u * v) = letterCount u + letterCount v := by
  simp [letterCount]

@[simp] theorem letterCount_pow (v : History) (n : ℕ) :
    letterCount (v ^ n) = n * letterCount v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, letterCount_mul, ih, Nat.succ_mul]

/-- Both basis histories contain sharp disk letters. -/
def Positive (p : History × History) : Prop := 0 < letterCount p.1 ∧ 0 < letterCount p.2

namespace Base

theorem positive_initial : Positive initial := by simp [Positive, initial]

theorem letterCount_read_pos (b : Base) {p : History × History} (h : Positive p) :
    0 < letterCount (b.read p) := by
  cases b with
  | binary => exact h.2
  | ternary =>
    simpa only [read, letterCount_mul] using Nat.add_pos_left h.1 (letterCount p.2)

theorem positive_digit (b : Base) {p : History × History} (hp : Positive p) (j : Fin b.radix) :
    Positive (b.digit p j) := by
  refine ⟨hp.1, ?_⟩
  have hb : 0 < b.radix := by cases b <;> decide
  simpa only [digit, letterCount_mul, letterCount_pow] using
    Nat.add_pos_left (Nat.mul_pos hb hp.2) (j.val * letterCount p.1)

theorem positive_marker (b : Base) {p : History × History} (hp : Positive p) (a : Fin 2) :
    Positive (b.marker p a) := by
  have hv := b.letterCount_read_pos hp
  have ha : 0 < a.val + 2 - b.offset := by cases b <;> simp [offset]
  exact ⟨hv, by simpa only [marker, letterCount_pow] using Nat.mul_pos ha hv⟩

theorem positive_runBlock (b : Base) {p : History × History} (hp : Positive p) (w : b.Block) :
    Positive (b.runBlock p w) := by
  obtain ⟨a, js⟩ := w
  have hg (q : History × History) (hq : Positive q) : Positive (js.foldl b.digit q) := by
    induction js generalizing q with
    | nil => exact hq
    | cons j js ih => exact ih _ (b.positive_digit hq j)
  exact hg _ (b.positive_marker hp a)

/-- Current first word length divided by the current distinguished word length. -/
noncomputable def ratio (b : Base) (p : History × History) : ℝ :=
  (letterCount p.1 : ℝ) / letterCount (b.read p)

/-- Vertical stretch measured by the ratio of actual distinguished word lengths. -/
noncomputable def stretch (b : Base) (p q : History × History) : ℝ :=
  (letterCount (b.read q) : ℝ) / letterCount (b.read p)

private theorem digit_length (b : Base) (p : History × History) (j : Fin b.radix) :
    letterCount (b.read (b.digit p j)) + 2 * b.offset * letterCount p.1 =
      b.radix * letterCount (b.read p) + j.val * letterCount p.1 := by
  cases b <;> simp [read, digit, radix, offset]
  ring

/-- The digit stretch coefficient is the radix plus the shifted digit times the current ratio. -/
theorem digit_stretch (b : Base) {p : History × History} (hp : Positive p) (j : Fin b.radix) :
    b.stretch p (b.digit p j) = b.radix + ((j.val : ℝ) - 2 * b.offset) * b.ratio p := by
  have hv : (letterCount (b.read p) : ℝ) ≠ 0 := by exact_mod_cast (b.letterCount_read_pos hp).ne'
  have he : (letterCount (b.read (b.digit p j)) : ℝ) + 2 * b.offset * letterCount p.1 =
      (b.radix : ℝ) * letterCount (b.read p) + (j.val : ℝ) * letterCount p.1 := by
    exact_mod_cast b.digit_length p j
  unfold stretch ratio
  field_simp [hv]
  linarith

/-- On the post-marker interval the digit stretch is at least two in either base. -/
theorem digit_stretch_ge_two (b : Base) {p : History × History} (hp : Positive p)
    (h : b.ratio p ≤ 1 / 2) (j : Fin b.radix) : 2 ≤ b.stretch p (b.digit p j) := by
  have hu : 0 ≤ b.ratio p := by unfold ratio; positivity
  have hj : 0 ≤ (j.val : ℝ) := by positivity
  have hju := mul_nonneg hj hu
  rw [b.digit_stretch hp]
  cases b <;> simp only [radix, offset, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, mul_zero,
    sub_zero, mul_one] at * <;> nlinarith

theorem digit_ratio (b : Base) {p : History × History} (hp : Positive p) (j : Fin b.radix) :
    b.ratio (b.digit p j) = b.ratio p / b.stretch p (b.digit p j) := by
  have hv : (letterCount (b.read p) : ℝ) ≠ 0 := by exact_mod_cast (b.letterCount_read_pos hp).ne'
  have ht : (letterCount (b.read (b.digit p j)) : ℝ) ≠ 0 := by
    exact_mod_cast (b.letterCount_read_pos (b.positive_digit hp j)).ne'
  unfold ratio stretch
  change (letterCount p.1 : ℝ) / _ = _
  field_simp

/-- A block's exact scale factor is the integer encoded by its marker and digits. -/
theorem block_stretch (b : Base) {p : History × History} (hp : Positive p) (w : b.Block) :
    b.stretch p (b.runBlock p w) = b.exponent w := by
  have hv : (letterCount (b.read p) : ℝ) ≠ 0 := by exact_mod_cast (b.letterCount_read_pos hp).ne'
  rw [stretch, (b.read_runBlock p w).2, letterCount_pow, Nat.cast_mul, mul_div_cancel_right₀ _ hv]

theorem block_ratio (b : Base) {p : History × History} (hp : Positive p) (w : b.Block) :
    b.ratio (b.runBlock p w) = 1 / (b.exponent w : ℝ) := by
  have hv : (letterCount (b.read p) : ℝ) ≠ 0 := by exact_mod_cast (b.letterCount_read_pos hp).ne'
  rw [ratio, (b.read_runBlock p w).1, (b.read_runBlock p w).2, letterCount_pow, Nat.cast_mul]
  field_simp [hv]

theorem marker_stretch (b : Base) {p : History × History} (hp : Positive p) (a : Fin 2) :
    b.stretch p (b.marker p a) = (a.val : ℝ) + 2 := by
  simpa [runBlock] using b.block_stretch hp (a, [])

theorem marker_ratio (b : Base) {p : History × History} (hp : Positive p) (a : Fin 2) :
    b.ratio (b.marker p a) = 1 / ((a.val : ℝ) + 2) := by
  simpa [runBlock] using b.block_ratio hp (a, [])

theorem stretch_runBlocks (b : Base) {p : History × History} (hp : Positive p) (ws : List b.Block) :
    b.stretch p (b.runBlocks p ws) = ((ws.map b.exponent).prod : ℕ) := by
  have hv : (letterCount (b.read p) : ℝ) ≠ 0 := by exact_mod_cast (b.letterCount_read_pos hp).ne'
  rw [stretch, b.read_runBlocks, letterCount_pow, Nat.cast_mul, mul_div_cancel_right₀ _ hv]

/-- The change in log letter count along a block is the log of its integer scale factor. -/
theorem block_log_length (b : Base) {p : History × History} (hp : Positive p) (w : b.Block) :
    Real.log (letterCount (b.read (b.runBlock p w))) - Real.log (letterCount (b.read p)) =
      Real.log (b.exponent w) := by
  have hv : (letterCount (b.read p) : ℝ) ≠ 0 := by exact_mod_cast (b.letterCount_read_pos hp).ne'
  have ht : (letterCount (b.read (b.runBlock p w)) : ℝ) ≠ 0 := by
    exact_mod_cast (b.letterCount_read_pos (b.positive_runBlock hp w)).ne'
  rw [← Real.log_div ht hv, ← stretch, b.block_stretch hp]

end Base
end TDCSG.Continuation.LoopGrowth
