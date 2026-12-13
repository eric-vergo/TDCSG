/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Binary words for the complement-pair erasure code

The last `n` bits of a representative determine it. Its first bit is zero and
its second bit enforces even parity. An erased bit selects one word of the pair,
and normalization chooses the word whose erased bit is zero.
-/

@[expose] public section

open Finset

namespace TDCSG.Five

/-- The Hamming weight of a binary word. -/
def binaryWeight {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ j, (x j).toNat

/-- Flip every bit of a binary word. -/
def binaryComplement {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun j ↦ !(x j)

@[simp] theorem binaryComplement_binaryComplement {n : ℕ} (x : Fin n → Bool) :
    binaryComplement (binaryComplement x) = x := by
  funext j
  simp [binaryComplement]

theorem binaryWeight_add_complement {n : ℕ} (x : Fin n → Bool) :
    binaryWeight x + binaryWeight (binaryComplement x) = n := by
  have h (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> decide
  simp [binaryWeight, binaryComplement, ← sum_add_distrib, h]

theorem binaryWeight_complement_even {n : ℕ} (hn : Even n) {x : Fin n → Bool}
    (hx : Even (binaryWeight x)) : Even (binaryWeight (binaryComplement x)) := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hx
  have h := binaryWeight_add_complement x
  exact ⟨a - b, by omega⟩

theorem binaryWeight_removeNth {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) :
    binaryWeight x = (x i).toNat + binaryWeight (i.removeNth x) := by
  rw [binaryWeight, Fin.sum_univ_succAbove _ i]
  rfl

/-- An omitted bit is determined by the remaining bits and even parity. -/
theorem eq_of_removeNth_eq_of_even {n : ℕ} {i : Fin (n + 1)} {x y : Fin (n + 1) → Bool}
    (hx : Even (binaryWeight x)) (hy : Even (binaryWeight y))
    (h : i.removeNth x = i.removeNth y) : x = y := by
  have hwx := binaryWeight_removeNth i x
  have hwy := binaryWeight_removeNth i y
  rw [h] at hwx
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have he : x i = y i := by
    cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at hwx hwy ⊢ <;> omega
  funext j
  by_cases hj : j = i
  · simpa only [hj] using he
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h k

/-- A nonconstant even word of even length still has each bit value after one erasure. -/
theorem exists_removeNth_eq_of_nonconstant_even {n : ℕ} {i : Fin (n + 1)}
    {x : Fin (n + 1) → Bool} (hn : Even (n + 1)) (hx : Even (binaryWeight x))
    (hconst : ∀ b : Bool, x ≠ fun _ ↦ b) (b : Bool) : ∃ j, i.removeNth x j = b := by
  by_contra! h
  have he : i.removeNth x = i.removeNth (fun _ ↦ !b) := by
    funext j
    have hj := h j
    change i.removeNth x j = !b
    cases b <;> cases hij : i.removeNth x j <;> simp_all
  have hEven : Even (binaryWeight (fun _ : Fin (n + 1) ↦ !b)) := by
    cases b <;> simp [binaryWeight, hn]
  exact hconst _ (eq_of_removeNth_eq_of_even hx hEven he)

/-- The free tail of a nonconstant even complement pair. -/
abbrev ErasureLogical (n : ℕ) := {x : Fin n → Bool // x ≠ fun _ ↦ false}

theorem card_erasureLogical (n : ℕ) : Fintype.card (ErasureLogical n) = 2 ^ n - 1 := by
  change Fintype.card { x : Fin n → Bool // ¬ x = (fun _ ↦ false) } = _
  rw [Fintype.card_subtype_compl]
  simp

/-- Canonical word of a complement pair. The head is zero, and the next bit is
one exactly when the free tail has odd weight. -/
def erasureRepresentative {n : ℕ} (x : Fin n → Bool) : Fin (n + 2) → Bool :=
  Fin.cons false (Fin.cons (decide (binaryWeight x % 2 = 1)) x)

@[simp] theorem erasureRepresentative_zero {n : ℕ} (x : Fin n → Bool) :
    erasureRepresentative x 0 = false := rfl

@[simp] theorem erasureRepresentative_tail {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    erasureRepresentative x j.succ.succ = x j := rfl

theorem erasureRepresentative_injective (n : ℕ) :
    Function.Injective (@erasureRepresentative n) := by
  intro x y h
  funext i
  simpa only [erasureRepresentative_tail] using congrFun h i.succ.succ

theorem binaryWeight_erasureRepresentative_even {n : ℕ} (x : Fin n → Bool) :
    Even (binaryWeight (erasureRepresentative x)) := by
  simp only [binaryWeight, erasureRepresentative, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Bool.toNat_false, zero_add]
  change Even ((decide (binaryWeight x % 2 = 1)).toNat + binaryWeight x)
  by_cases h : binaryWeight x % 2 = 1
  · simp only [h, decide_true, Bool.toNat_true]
    exact ⟨(binaryWeight x + 1) / 2, by omega⟩
  · simp only [h, decide_false, Bool.toNat_false, zero_add]
    exact ⟨binaryWeight x / 2, by omega⟩

theorem erasureRepresentative_nonconstant {n : ℕ} (x : ErasureLogical n) (b : Bool) :
    erasureRepresentative x.1 ≠ fun _ ↦ b := by
  intro h
  have hb : false = b := congrFun h 0
  subst b
  exact x.2 (funext fun j ↦ congrFun h j.succ.succ)

/-- Choose the word of the pair having the prescribed bit at the erasure position. -/
def erasureOrientedWord {n : ℕ} (i : Fin (n + 2)) (b : Bool) (x : Fin n → Bool) :
    Fin (n + 2) → Bool :=
  if erasureRepresentative x i = b then erasureRepresentative x
  else binaryComplement (erasureRepresentative x)

@[simp] theorem erasureOrientedWord_at {n : ℕ} (i : Fin (n + 2)) (b : Bool) (x : Fin n → Bool) :
    erasureOrientedWord i b x i = b := by
  unfold erasureOrientedWord
  split
  · assumption
  · rename_i h
    cases b <;> cases he : erasureRepresentative x i <;> simp_all [binaryComplement]

theorem erasureOrientedWord_complement {n : ℕ} (i : Fin (n + 2)) (b : Bool)
    (x : Fin n → Bool) :
    erasureOrientedWord i (!b) x = binaryComplement (erasureOrientedWord i b x) := by
  cases b <;> cases h : erasureRepresentative x i <;> simp [erasureOrientedWord, h]

theorem erasureOrientedWord_support {n : ℕ} (i : Fin (n + 2)) (b : Bool) (x : Fin n → Bool) :
    erasureOrientedWord i b x = erasureRepresentative x ∨
      erasureOrientedWord i b x = binaryComplement (erasureRepresentative x) := by
  unfold erasureOrientedWord
  split <;> simp

theorem binaryWeight_erasureOrientedWord_even {n : ℕ} (hn : Even (n + 2)) (i : Fin (n + 2))
    (b : Bool) (x : Fin n → Bool) : Even (binaryWeight (erasureOrientedWord i b x)) := by
  rcases erasureOrientedWord_support i b x with h | h
  · rw [h]
    exact binaryWeight_erasureRepresentative_even x
  · rw [h]
    exact binaryWeight_complement_even hn (binaryWeight_erasureRepresentative_even x)

theorem erasureOrientedWord_nonconstant {n : ℕ} (i : Fin (n + 2)) (b : Bool)
    (x : ErasureLogical n) (β : Bool) : erasureOrientedWord i b x.1 ≠ fun _ ↦ β := by
  rcases erasureOrientedWord_support i b x.1 with h | h
  · rw [h]
    exact erasureRepresentative_nonconstant x β
  · rw [h]
    intro he
    exact erasureRepresentative_nonconstant x (!β) (by
      have hc := congrArg binaryComplement he
      rw [binaryComplement_binaryComplement] at hc
      exact hc)

/-- Normalize a survivor word by treating the erased bit as zero. -/
def erasureNormalizedWord {n : ℕ} (i : Fin (n + 2)) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  i.removeNth (erasureOrientedWord i false x)

theorem binaryWeight_erasureNormalizedWord_even {n : ℕ} (hn : Even (n + 2)) (i : Fin (n + 2))
    (x : Fin n → Bool) : Even (binaryWeight (erasureNormalizedWord i x)) := by
  have h := binaryWeight_erasureOrientedWord_even hn i false x
  rwa [binaryWeight_removeNth i, erasureOrientedWord_at, Bool.toNat_false, zero_add] at h

theorem erasureNormalizedWord_has_both {n : ℕ} (hn : Even (n + 2)) (i : Fin (n + 2))
    (x : ErasureLogical n) (b : Bool) : ∃ j, erasureNormalizedWord i x.1 j = b :=
  exists_removeNth_eq_of_nonconstant_even hn (binaryWeight_erasureOrientedWord_even hn i false x.1)
    (erasureOrientedWord_nonconstant i false x) b

theorem erasureNormalizedWord_injective {n : ℕ} (hn : Even (n + 2)) (i : Fin (n + 2)) :
    Function.Injective (erasureNormalizedWord i) := by
  intro x y h
  have he := eq_of_removeNth_eq_of_even (binaryWeight_erasureOrientedWord_even hn i false x)
    (binaryWeight_erasureOrientedWord_even hn i false y) h
  rcases erasureOrientedWord_support i false x with hx | hx <;>
    rcases erasureOrientedWord_support i false y with hy | hy <;> rw [hx, hy] at he
  · exact erasureRepresentative_injective n he
  · have hz := congrFun he 0
    simp [binaryComplement] at hz
  · have hz := congrFun he 0
    simp [binaryComplement] at hz
  · exact erasureRepresentative_injective n (by
      simpa only [binaryComplement_binaryComplement] using congrArg binaryComplement he)

end TDCSG.Five

end
