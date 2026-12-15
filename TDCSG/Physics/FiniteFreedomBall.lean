/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting the free ball on two generators

A nonempty reduced word has four choices for its first letter and three for
each further letter. Include the empty word at every depth.
-/

public section

open FreeGroup Finset

namespace TDCSG.Physics.SpinWrap

private abbrev Symbol := Bool × Bool

private def prepend : (Σ _ : Symbol, List Symbol) ↪ List Symbol where
  toFun t := t.1 :: t.2
  inj' := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

private def nextLetters (a : Symbol) : Finset Symbol := univ.erase (a.1, !a.2)

private def paths : ℕ → Finset Symbol → Finset (List Symbol)
  | 0, _ => {[]}
  | k + 1, S => insert [] ((S.sigma fun a ↦ paths k (nextLetters a)).map prepend)

private theorem mem_paths (k : ℕ) (S : Finset Symbol) (w : List Symbol) :
    w ∈ paths k S ↔ w.length ≤ k ∧ IsReduced w ∧ ∀ a ∈ w.head?, a ∈ S := by
  induction k generalizing S w with
  | zero => simp [paths]; grind [IsReduced.nil]
  | succ k ih =>
    cases w with
    | nil => simp [paths]
    | cons a w =>
      have he : a :: w ∈ paths (k + 1) S ↔ a ∈ S ∧ w ∈ paths k (nextLetters a) := by
        rw [paths, mem_insert, or_iff_right (by simp), mem_map]
        constructor
        · rintro ⟨⟨b, v⟩, hm, h⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          exact mem_sigma.mp hm
        · exact fun h ↦ ⟨⟨a, w⟩, mem_sigma.mpr h, rfl⟩
      rw [he, ih]
      cases w with
      | nil => simp
      | cons b w =>
        have h : b ∈ nextLetters a ↔ (a.1 = b.1 → a.2 = b.2) := by
          exact (by decide : ∀ a b : Symbol, b ∈ nextLetters a ↔
            (a.1 = b.1 → a.2 = b.2)) a b
        simp only [List.head?_cons, Option.mem_some_iff, forall_eq', h,
          List.length_cons, Nat.succ_le_succ_iff, isReduced_cons_cons]
        tauto

private theorem paths_card (k : ℕ) (S : Finset Symbol) :
    (paths (k + 1) S).card = ∑ a ∈ S, (paths k (nextLetters a)).card + 1 := by
  rw [paths, card_insert_of_notMem, card_map, card_sigma]
  simp [prepend]

private theorem next_card (k : ℕ) (a : Symbol) :
    2 * (paths k (nextLetters a)).card + 1 = 3 ^ (k + 1) := by
  induction k generalizing a with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths_card, mul_add, Finset.mul_sum,
      sum_congr rfl (fun b _ ↦ show 2 * (paths k (nextLetters b)).card =
        3 ^ (k + 1) - 1 by have := ih b; omega), sum_const, smul_eq_mul,
      show (nextLetters a).card = 3 by revert a; decide, pow_succ _ (k + 1)]
    have := ih a
    omega

/-- All elements of the two-generator free group with reduced length at most `k`. -/
def freeBall (k : ℕ) : Finset (FreeGroup Bool) := (paths k univ).image FreeGroup.mk

@[simp] theorem mem_freeBall {k : ℕ} {w : FreeGroup Bool} :
    w ∈ freeBall k ↔ w.toWord.length ≤ k := by
  rw [freeBall, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [toWord_mk]
    exact Red.length_le reduce.red |>.trans ((mem_paths _ _ _).mp hv).1
  · exact fun h ↦ ⟨w.toWord, (mem_paths _ _ _).mpr ⟨h, isReduced_toWord, by simp⟩, mk_toWord⟩

/-- Exact size, with the identity counted once. -/
theorem freeBall_card (k : ℕ) : (freeBall k).card + 1 = 2 * 3 ^ k := by
  rw [freeBall, card_image_of_injOn]
  · cases k with
    | zero => simp [paths]
    | succ k =>
      rw [paths_card, sum_congr rfl (fun b _ ↦ show (paths k (nextLetters b)).card =
        (paths k (nextLetters (true, true))).card by
          have := next_card k b
          have := next_card k (true, true)
          omega), sum_const, smul_eq_mul, show (univ : Finset Symbol).card = 4 by decide]
      have := next_card k (true, true)
      omega
  · intro u hu v hv he
    have h := reduce.sound he
    rwa [((mem_paths _ _ _).mp hu).2.1.red_iff_eq.mp reduce.red,
      ((mem_paths _ _ _).mp hv).2.1.red_iff_eq.mp reduce.red] at h

end TDCSG.Physics.SpinWrap
