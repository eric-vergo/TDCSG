/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.LoopGrowthBasic
import Mathlib.Data.List.Induction

/-!
# Two positive substitutions on fivefold loop histories

A block consists of its marker followed by a finite digit list. In each base the
block exponent enumerates the integers from two. The distinguished loop history
at the end of a block is a literal power of the history just before the marker.
-/

@[expose] public section

namespace TDCSG.Continuation.LoopGrowth

/-- The two digit systems. -/
inductive Base
  | binary
  | ternary
  deriving DecidableEq, Repr

namespace Base

/-- Number of available digits. -/
def radix : Base → ℕ
  | .binary => 2
  | .ternary => 3

/-- The marker selects an initial exponent of two or three. -/
abbrev Block (b : Base) := Fin 2 × List (Fin b.radix)

/-- The next exponent after reading one digit, for a current exponent at least two. -/
def child (b : Base) (n : ℕ) (j : Fin b.radix) : ℕ := b.radix * (n - 2) + 4 + j.val

/-- The exponent encoded by a block, read from left to right. -/
def exponent (b : Base) (w : b.Block) : ℕ := w.2.foldl b.child (w.1.val + 2)

/-- The distinguished history is the second word in binary and the product in ternary. -/
def read (b : Base) {M : Type*} [Monoid M] (p : M × M) : M :=
  match b with
  | .binary => p.2
  | .ternary => p.1 * p.2

/-- Append digit histories in chronological order. -/
def digit (b : Base) {M : Type*} [Monoid M] (p : M × M) (j : Fin b.radix) : M × M :=
  (p.1, p.2 ^ b.radix * p.1 ^ j.val)

/-- The second basis word omits one copy of the common word in ternary. -/
def offset : Base → ℕ
  | .binary => 0
  | .ternary => 1

/-- Reset both words to powers of the current distinguished word. -/
def marker (b : Base) {M : Type*} [Monoid M] (p : M × M) (a : Fin 2) : M × M :=
  (b.read p, b.read p ^ (a.val + 2 - b.offset))

/-- Apply the marker and then its digits to the current basis. -/
def runBlock (b : Base) {M : Type*} [Monoid M] (p : M × M) (w : b.Block) : M × M :=
  w.2.foldl b.digit (b.marker p w.1)

/-- The initial loop basis for either digit system. -/
def initial : History × History := (FreeMonoid.of .left, FreeMonoid.of .right)

@[simp] theorem exponent_nil (b : Base) (a : Fin 2) :
    b.exponent (a, []) = a.val + 2 := rfl

@[simp] theorem exponent_snoc (b : Base) (a : Fin 2) (js : List (Fin b.radix))
    (j : Fin b.radix) : b.exponent (a, js ++ [j]) = b.child (b.exponent (a, js)) j := by
  simp [exponent, List.foldl_append]

theorem exponent_ge_two (b : Base) (w : b.Block) : 2 ≤ b.exponent w := by
  obtain ⟨a, js⟩ := w
  induction js using List.reverseRecOn with
  | nil => simp
  | append_singleton js j ih => rw [exponent_snoc, child]; omega

private theorem child_ge_four (b : Base) (n : ℕ) (j : Fin b.radix) : 4 ≤ b.child n j := by
  unfold child
  omega

private theorem child_eq_iff (b : Base) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i j : Fin b.radix) : b.child m i = b.child n j ↔ m = n ∧ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.ext_iff]
  cases b <;> simp only [child, radix] at * <;> omega

/-- The exponent determines the marker and every digit. -/
theorem exponent_injective (b : Base) : Function.Injective b.exponent := by
  rintro ⟨a, js⟩
  induction js using List.reverseRecOn with
  | nil =>
    rintro ⟨c, ks⟩ h
    obtain rfl | ⟨ks, k, rfl⟩ := ks.eq_nil_or_concat'
    · change a.val + 2 = c.val + 2 at h
      have hac : a = c := Fin.ext (Nat.add_right_cancel h)
      exact congrArg (fun t ↦ (t, ([] : List (Fin b.radix)))) hac
    · rw [exponent_nil, exponent_snoc] at h
      have hc := a.isLt
      have hk := b.child_ge_four (b.exponent (c, ks)) k
      omega
  | append_singleton js j ih =>
    rintro ⟨c, ks⟩ h
    obtain rfl | ⟨ks, k, rfl⟩ := ks.eq_nil_or_concat'
    · rw [exponent_snoc, exponent_nil] at h
      have hc := c.isLt
      have hj := b.child_ge_four (b.exponent (a, js)) j
      omega
    · rw [exponent_snoc, exponent_snoc] at h
      obtain ⟨he, rfl⟩ := (b.child_eq_iff (b.exponent_ge_two (a, js))
        (b.exponent_ge_two (c, ks)) j k).mp h
      simpa using congrArg (fun w : b.Block ↦ (w.1, w.2 ++ [j])) (ih he)

/-- Each integer from two onwards is the exponent of exactly one block. -/
theorem existsUnique_exponent (b : Base) {n : ℕ} (hn : 2 ≤ n) :
    ∃! w : b.Block, b.exponent w = n := by
  suffices ∃ w, b.exponent w = n by
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw, fun v hv ↦ b.exponent_injective (hv.trans hw.symm)⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 4
    · refine ⟨(⟨n - 2, by omega⟩, []), ?_⟩
      change n - 2 + 2 = n
      exact Nat.sub_add_cancel hn
    · let m := (n - 4) / b.radix + 2
      have hm : 2 ≤ m := Nat.le_add_left 2 _
      have hlt : m < n := by cases b <;> simp [m, radix] <;> omega
      let j : Fin b.radix := ⟨(n - 4) % b.radix, Nat.mod_lt _ (by cases b <;> decide)⟩
      obtain ⟨⟨a, js⟩, hw⟩ := ih m hlt hm
      use (a, js ++ [j])
      rw [exponent_snoc, hw]
      cases b <;> simp [child, m, j, radix] <;> omega

private theorem digit_pow (b : Base) {M : Type*} [Monoid M]
    (v : M) {n : ℕ} (hn : 2 ≤ n) (j : Fin b.radix) :
    b.digit (v, v ^ (n - b.offset)) j = (v, v ^ (b.child n j - b.offset)) := by
  refine Prod.ext rfl ?_
  change (v ^ (n - b.offset)) ^ b.radix * v ^ j.val = _
  rw [← pow_mul, ← pow_add]
  congr 1
  cases b <;> simp [radix, offset, child] <;> omega

private theorem runBlock_eq (b : Base) {M : Type*} [Monoid M] (p : M × M) (w : b.Block) :
    b.runBlock p w = (b.read p, b.read p ^ (b.exponent w - b.offset)) := by
  obtain ⟨a, js⟩ := w
  induction js using List.reverseRecOn with
  | nil => rfl
  | append_singleton js j ih =>
    have he : b.runBlock p (a, js ++ [j]) = b.digit (b.runBlock p (a, js)) j := by
      simp [runBlock, List.foldl_append]
    rw [he, ih, exponent_snoc]
    exact b.digit_pow (b.read p) (b.exponent_ge_two (a, js)) j

/-- The marker saves the old distinguished word and the block repeats it literally. -/
theorem read_runBlock (b : Base) {M : Type*} [Monoid M] (p : M × M) (w : b.Block) :
    (b.runBlock p w).1 = b.read p ∧
    b.read (b.runBlock p w) = b.read p ^ b.exponent w := by
  rw [b.runBlock_eq]
  constructor
  · rfl
  · cases b with
    | binary => simp [read, offset]
    | ternary =>
      change Base.ternary.read p * Base.ternary.read p ^ (Base.ternary.exponent w - 1) = _
      rw [← pow_succ', Nat.sub_add_cancel (by have := Base.ternary.exponent_ge_two w; omega)]

/-- Apply several whole blocks in chronological order. -/
def runBlocks (b : Base) {M : Type*} [Monoid M] (p : M × M) (ws : List b.Block) : M × M :=
  ws.foldl b.runBlock p

/-- Consecutive marked blocks multiply their literal repetition exponents. -/
theorem read_runBlocks (b : Base) {M : Type*} [Monoid M] (p : M × M) (ws : List b.Block) :
    b.read (b.runBlocks p ws) = b.read p ^ (ws.map b.exponent).prod := by
  induction ws generalizing p with
  | nil => simp [runBlocks]
  | cons w ws ih =>
    change b.read (b.runBlocks (b.runBlock p w) ws) = _
    rw [ih, (b.read_runBlock p w).2, ← pow_mul, List.map_cons, List.prod_cons]

private theorem letters_pow (v : History) (n : ℕ) :
    letters (v ^ n) = (List.replicate n (letters v)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', letters_mul, ih, List.replicate_succ, List.flatten_cons]

/-- The actual disk word at the end of a block is a list of copies of the preceding word. -/
theorem letters_runBlock (b : Base) (p : History × History) (w : b.Block) :
    letters (b.read (b.runBlock p w)) =
      (List.replicate (b.exponent w) (letters (b.read p))).flatten := by
  rw [(b.read_runBlock p w).2, letters_pow]

theorem length_runBlock (b : Base) (p : History × History) (w : b.Block) :
    (letters (b.read (b.runBlock p w))).length =
      b.exponent w * (letters (b.read p)).length := by
  rw [letters_runBlock]
  simp [List.length_flatten]

/-- A marked block multiplies the count of each individual disk letter by its exponent. -/
theorem count_runBlock (b : Base) (p : History × History) (w : b.Block) (l : Letter) :
    (letters (b.read (b.runBlock p w))).count l =
      b.exponent w * (letters (b.read p)).count l := by
  rw [(b.read_runBlock p w).2]
  generalize b.exponent w = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, letters_mul, List.count_append, ih, Nat.succ_mul]

end Base
end TDCSG.Continuation.LoopGrowth
