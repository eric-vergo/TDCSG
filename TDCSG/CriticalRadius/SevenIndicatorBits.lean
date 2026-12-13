/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Bit sets for alternating order-seven indicators

An indicator derivative is encoded by seven ternary digits. Two bit sets record which
derivatives can currently have value zero or one. A certificate listing at most six
remaining indices rules out seven distinct derivatives.
-/

@[expose] public section

open scoped BigOperators

namespace TDCSG.Seven.IndicatorBits

/-- The ternary code of an integer derivative. -/
def code (s : Fin 7 → ℤ) : ℕ :=
  Nat.ofDigits 3 (List.ofFn fun j ↦ (s j + 1).toNat)

private def digit (i : ℕ) (j : Fin 7) : ℕ :=
  i / 3 ^ (j : ℕ) % 3

private theorem ofDigits_getElem (l : List ℕ) (h : ∀ x ∈ l, x < 3)
    (j : ℕ) (hj : j < l.length) : Nat.ofDigits 3 l / 3 ^ j % 3 = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl : ∀ x ∈ l, x < 3 := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    cases j with
    | zero => simp [Nat.ofDigits_cons, Nat.mod_eq_of_lt ha]
    | succ j =>
      have hdiv : (a + 3 * Nat.ofDigits 3 l) / 3 = Nat.ofDigits 3 l := by omega
      rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih hl j (by simpa using hj)

private theorem code_digit_lt {s : Fin 7 → ℤ} (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) :
    ∀ x ∈ List.ofFn (fun j ↦ (s j + 1).toNat), x < 3 := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have := hs j
  omega

private theorem code_lt {s : Fin 7 → ℤ} (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) : code s < 2187 := by
  simpa [code] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3) (code_digit_lt hs)

private theorem digit_code {s : Fin 7 → ℤ} (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (j : Fin 7) :
    digit (code s) j = (s j + 1).toNat := by
  let f (k : Fin 7) := (s k + 1).toNat
  have hj : j.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using j.isLt
  calc
    digit (code s) j = (List.ofFn f)[j.val] :=
      ofDigits_getElem _ (code_digit_lt hs) j.val hj
    _ = f j := List.getElem_ofFn hj

/-- The ternary code determines every coefficient of a ternary derivative. -/
theorem eq_of_code_eq {s t : Fin 7 → ℤ} (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1)
    (ht : ∀ j, -1 ≤ t j ∧ t j ≤ 1) (h : code s = code t) : s = t := by
  funext j
  have he := congrArg (fun i ↦ digit i j) h
  rw [digit_code hs, digit_code ht] at he
  have := hs j
  have := ht j
  omega

/-- The disjunction of the bits with the given indices. -/
def bitsOf (l : List ℕ) : ℕ :=
  l.foldr (fun i m ↦ 2 ^ i ||| m) 0

private theorem testBit_bitsOf (l : List ℕ) (i : ℕ) :
    (bitsOf l).testBit i ↔ i ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons j l ih =>
    change ((2 ^ j ||| bitsOf l).testBit i) ↔ i ∈ j :: l
    rw [Nat.testBit_lor, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def codeBalanced (i : ℕ) : Bool :=
  decide (i ≠ 1093) && decide (∑ j : Fin 7, digit i j = 7)

private def indexBits (p : ℕ → Bool) : ℕ :=
  bitsOf ((List.range 2187).filter p)

private theorem testBit_indexBits (p : ℕ → Bool) (i : ℕ) :
    (indexBits p).testBit i ↔ i < 2187 ∧ p i := by
  simp [indexBits, testBit_bitsOf]

/-- Masks for the three possible coefficients at one direction. -/
structure Masks where
  zero : ℕ
  plus : ℕ
  minus : ℕ
  deriving DecidableEq

-- The single literal records the full checked bit set.
set_option linter.style.longLine false in
/-- The mask containing the codes of all nonzero balanced derivatives. -/
def initialMask : ℕ := 0x20000828000000800020a00828a80000828020a2a028a8a000000020000828020a2a000020a00828a80a2a280020a2a028a8a02a282000000828020a2a028a8a000828a80a2a280a8a080028a8a02a28200a080000000000800020a00828a80000828020a2a028a8a000828a80a2a280a8a080000020a00828a80a2a280020a2a02888a02a282000a2a280a8a080282000000828a80a2a280a8a080028a8a02a28200a080000a8a080282000080000000000828020a2a028a8a000828a80a2a280a8a080028a8a02a28200a080000020a2a028a8a02a282000a2a280a8a08028200002a28200a080002000000028a8a02a28200a080000a8a08028200008000000a0800020000000000000

-- Each literal records a bit set checked against the digit predicate.
set_option linter.style.longLine false in
/-- The masks of codes with coefficient zero, one or negative one at the given direction. -/
def masks (d : Fin 7) : Masks :=
  match d.val with
  | 0 => ⟨0x2492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492,
      0x4924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924,
      0x1249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249⟩
  | 1 => ⟨0xe070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07038,
      0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0,
      0x1c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07⟩
  | 2 => ⟨0x3fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00,
      0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000,
      0x1ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff⟩
  | 3 => ⟨0xffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff8000000,
      0x7ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000,
      0x1ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffe00000000000007ffffff⟩
  | 4 => ⟨0x3fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000,
      0x7fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000,
      0x1ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff00000000000000000000000000000000000000003fffffffffffffffffffe00000000000000000000000000000000000000007fffffffffffffffffffc0000000000000000000000000000000000000000ffffffffffffffffffff80000000000000000000000000000000000000001ffffffffffffffffffff⟩
  | 5 => ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000,
      0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩
  | _ => ⟨0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
      0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
-- This checks the predicate at all 2187 codes.
private theorem initialMask_eq : initialMask = indexBits codeBalanced := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
-- Each case checks all three masks over every ternary code.
private theorem masks_eq (d : Fin 7) :
    masks d = ⟨indexBits fun i ↦ decide (digit i d = 1),
      indexBits fun i ↦ decide (digit i d = 2),
      indexBits fun i ↦ decide (digit i d = 0)⟩ := by
  fin_cases d <;> decide +kernel

private theorem initialMask_testBit {s : Fin 7 → ℤ}
    (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (hne : s ≠ 0) (hbalance : ∑ j, s j = 0) :
    initialMask.testBit (code s) := by
  rw [initialMask_eq, testBit_indexBits]
  refine ⟨code_lt hs, ?_⟩
  have hcode : code s ≠ 1093 := by
    intro h
    apply hne (eq_of_code_eq hs (by simp) ?_)
    exact h.trans (show code (0 : Fin 7 → ℤ) = 1093 by decide).symm
  have hsum : ∑ j : Fin 7, digit (code s) j = 7 := by
    rw [Fin.sum_univ_seven] at hbalance ⊢
    simp only [digit_code hs]
    have h₀ := hs 0
    have h₁ := hs 1
    have h₂ := hs 2
    have h₃ := hs 3
    have h₄ := hs 4
    have h₅ := hs 5
    have h₆ := hs 6
    omega
  simp [codeBalanced, hcode, hsum]

/-- Bit sets of the derivatives with current indicator value zero and one. -/
structure State where
  atZero : ℕ
  atOne : ℕ

/-- Initially every balanced nonzero derivative has indicator value zero. -/
def initial : State :=
  ⟨initialMask, 0⟩

/-- Update the allowed derivatives along a signed step. -/
def step (state : State) (positive : Bool) (d : Fin 7) : State :=
  let m := masks d
  let plus := if positive then m.plus else m.minus
  let minus := if positive then m.minus else m.plus
  ⟨(state.atZero &&& m.zero) ||| (state.atOne &&& minus),
    (state.atOne &&& m.zero) ||| (state.atZero &&& plus)⟩

/-- A bit set records the given derivative code and indicator value. -/
def State.Contains (state : State) (i : ℕ) (v : ℤ) : Prop :=
  (v = 0 ∧ state.atZero.testBit i) ∨ (v = 1 ∧ state.atOne.testBit i)

/-- A ternary nonzero balanced derivative is recorded in the initial bit set. -/
theorem initial_contains {s : Fin 7 → ℤ} (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1)
    (hne : s ≠ 0) (hbalance : ∑ j, s j = 0) :
    initial.Contains (code s) 0 :=
  Or.inl ⟨rfl, initialMask_testBit hs hne hbalance⟩

private theorem masks_testBit (s : Fin 7 → ℤ) (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (d : Fin 7) :
    ((masks d).zero.testBit (code s) ↔ s d = 0) ∧
      ((masks d).plus.testBit (code s) ↔ s d = 1) ∧
      ((masks d).minus.testBit (code s) ↔ s d = -1) := by
  rw [masks_eq]
  simp only [testBit_indexBits, code_lt hs, true_and, decide_eq_true_eq, digit_code hs]
  have := hs d
  omega

/-- A valid step preserves the code of the indicator, at its next value. -/
theorem step_contains {state : State} {s : Fin 7 → ℤ} (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1)
    {x y : ℤ} (positive : Bool) (d : Fin 7) (hx : state.Contains (code s) x)
    (hy : y = 0 ∨ y = 1) (h : y = x + if positive then s d else -s d) :
    (step state positive d).Contains (code s) y := by
  obtain ⟨hz, hp, hn⟩ := masks_testBit s hs d
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rcases hy with rfl | rfl <;> cases positive <;>
    simp [step, State.Contains, hx, hz, hp, hn] <;> simp at h <;> omega

/-- Decode six indices from a certificate interpreted in base 2187. -/
def coverIndices (c : ℕ) : List ℕ :=
  (List.range 6).map fun j ↦ c / 2187 ^ j % 2187

/-- Check that a certificate of six ternary codes covers both bit sets. -/
def covered (state : State) (c : ℕ) : Bool :=
  let all := state.atZero ||| state.atOne
  (all &&& bitsOf (coverIndices c)) == all

/-- A certificate covering both bit sets rules out seven distinct recorded indices. -/
theorem false_of_covered {state : State} {c : ℕ} (h : covered state c)
    {f : Fin 7 → ℕ} (hinj : Function.Injective f) {v : Fin 7 → ℤ}
    (hf : ∀ b, state.Contains (f b) (v b)) : False := by
  let all := state.atZero ||| state.atOne
  have hEq : (all &&& bitsOf (coverIndices c)) = all := beq_iff_eq.mp h
  have hmem (b : Fin 7) : f b ∈ coverIndices c := by
    have hb : all.testBit (f b) := by
      rcases hf b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp [all, hb]
    have hc := congrArg (fun x : ℕ ↦ x.testBit (f b)) hEq
    exact (testBit_bitsOf _ _).mp (by simpa only [Nat.testBit_land, hb, Bool.true_and] using hc)
  have hsub : Finset.univ.image f ⊆ (coverIndices c).toFinset := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hmem b)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  have hle : (coverIndices c).toFinset.card ≤ 6 :=
    (List.toFinset_card_le _).trans_eq (by simp [coverIndices])
  omega

end TDCSG.Seven.IndicatorBits

end
