/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Prefix sums of paired sorted runs

A proper prefix of an ascending list either has nonpositive sum or has sum
strictly below the total. For alternating ascending lists, apply this once to
the ordinary pairs and once to the pairs shifted by one position.
-/

@[expose] public section

namespace TDCSG.Exterior

private theorem sum_nonpos_of_mem {xs : List ℝ} (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonpos (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

/-- If an ascending list's proper prefix has positive sum, every term in the
remaining tail is positive. -/
theorem sum_take_nonpos_or_lt_sum {xs : List ℝ} (h : xs.Pairwise (· ≤ ·)) {n : ℕ}
    (hn : n < xs.length) : (xs.take n).sum ≤ 0 ∨ (xs.take n).sum < xs.sum := by
  by_cases hp : (xs.take n).sum ≤ 0
  · exact .inl hp
  right
  have hex : ∃ x ∈ xs.take n, 0 < x := by
    by_contra! hneg
    exact hp (sum_nonpos_of_mem hneg)
  obtain ⟨x, hx, hxp⟩ := hex
  have hs := h
  rw [← List.take_append_drop n xs, List.pairwise_append] at hs
  have htail : 0 < (xs.drop n).sum := by
    apply List.sum_pos
    · intro y hy
      exact hxp.trans_le (hs.2.2 x hx y hy)
    · exact fun he ↦ (not_le_of_gt hn) (List.drop_eq_nil_iff.mp he)
  have hsum := congrArg List.sum (List.take_append_drop n xs)
  rw [List.sum_append] at hsum
  linarith

/-- An ascending list has each prefix sum bounded by the larger of the empty and
full prefix sums. -/
theorem sum_take_le_max {xs : List ℝ} (h : xs.Pairwise (· ≤ ·)) (n : ℕ) :
    (xs.take n).sum ≤ max 0 xs.sum := by
  by_cases hn : n < xs.length
  · rcases sum_take_nonpos_or_lt_sum h hn with he | he
    · exact he.trans (le_max_left _ _)
    · exact he.le.trans (le_max_right _ _)
  · rw [List.take_of_length_le (Nat.le_of_not_gt hn)]
    exact le_max_right _ _

private theorem pairwise_zipWith_add {xs ys : List ℝ} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) : (List.zipWith (· + ·) xs ys).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.length_zipWith] at hi hj
  rw [List.getElem_zipWith, List.getElem_zipWith]
  exact add_le_add (List.pairwise_iff_getElem.mp hx _ _ (by omega) (by omega) hij)
    (List.pairwise_iff_getElem.mp hy _ _ (by omega) (by omega) hij)

private theorem sum_zipWith_add {xs ys : List ℝ} (he : xs.length = ys.length) :
    (List.zipWith (· + ·) xs ys).sum = xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih (by simpa using he),
        List.sum_cons, List.sum_cons]
      abel

private theorem sum_take_zipWith_add {xs ys : List ℝ} (he : xs.length = ys.length) (n : ℕ) :
    ((List.zipWith (· + ·) xs ys).take n).sum =
      (xs.take n).sum + (ys.take n).sum := by
  rw [List.take_zipWith]
  exact sum_zipWith_add (by simp [he])

/-- The even proper prefix of an interleaving of two ascending lists has sum
strictly below their positive total. -/
theorem sum_even_prefix_lt {xs ys : List ℝ} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) (he : xs.length = ys.length) (hs : 0 < xs.sum + ys.sum)
    {n : ℕ} (hn : n < xs.length) : (xs.take n).sum + (ys.take n).sum < xs.sum + ys.sum := by
  have hl : n < (List.zipWith (· + ·) xs ys).length := by
    simpa [List.length_zipWith, he] using hn
  rcases sum_take_nonpos_or_lt_sum (pairwise_zipWith_add hx hy) hl with h | h
  · rw [sum_take_zipWith_add he] at h
    exact h.trans_lt hs
  · rwa [sum_take_zipWith_add he, sum_zipWith_add he] at h

/-- The odd prefix of an interleaving is bounded by the first and last odd
prefixes. Both bounds lie strictly below the total if the first term is below
the total and the final term is positive. -/
theorem sum_odd_prefix_lt_of_first_lt {x y : ℝ} {xs ys : List ℝ}
    (hx : (x :: xs).Pairwise (· ≤ ·)) (hy : (ys ++ [y]).Pairwise (· ≤ ·))
    (he : xs.length = ys.length) (hxlt : x < (x :: xs).sum + (ys ++ [y]).sum)
    (hypos : 0 < y) {n : ℕ} (hn : n ≤ ys.length) :
    ((x :: xs).take (n + 1)).sum + ((ys ++ [y]).take n).sum <
      (x :: xs).sum + (ys ++ [y]).sum := by
  have hp := sum_take_le_max
    (pairwise_zipWith_add (List.pairwise_cons.mp hx).2 (List.pairwise_append.mp hy).1) n
  rw [sum_take_zipWith_add he, sum_zipWith_add he] at hp
  rw [List.take_append_of_le_length hn]
  simp only [List.take_succ_cons, List.sum_cons, List.sum_append, List.sum_nil, add_zero] at hxlt ⊢
  rcases le_total 0 (xs.sum + ys.sum) with h | h
  · rw [max_eq_right h] at hp
    linarith
  · rw [max_eq_left h] at hp
    linarith

/-- A negative first term is below a positive total. -/
theorem sum_odd_prefix_lt {x y : ℝ} {xs ys : List ℝ}
    (hx : (x :: xs).Pairwise (· ≤ ·)) (hy : (ys ++ [y]).Pairwise (· ≤ ·))
    (he : xs.length = ys.length) (hxneg : x < 0) (hypos : 0 < y)
    (hs : 0 < (x :: xs).sum + (ys ++ [y]).sum) {n : ℕ} (hn : n ≤ ys.length) :
    ((x :: xs).take (n + 1)).sum + ((ys ++ [y]).take n).sum <
      (x :: xs).sum + (ys ++ [y]).sum :=
  sum_odd_prefix_lt_of_first_lt hx hy he (hxneg.trans hs) hypos hn

end TDCSG.Exterior

end
