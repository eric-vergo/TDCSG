/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.ArcTestBasic
public import TDCSG.Tensor.SwitchSynthesis

/-! # Twelve rows passing every pair reversal without a mechanical realization -/

@[expose] public section

open TDCSG.CriticalRadius.Sturmian TDCSG.Five TDCSG.Supercritical TDCSG.Walls.SwitchTable
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace TDCSG.Tiling.ArcTest

variable {m : ℕ} {T : Fin (2 * m) → Word m}

/-- Complement the columns selected by one common mask. -/
def masked (T : Fin (2 * m) → Word m) (v : Word m) (i : Fin (2 * m)) : Word m :=
  fun j ↦ v j ^^ T i j

theorem masked_injective (hi : Function.Injective T) (v : Word m) :
    Function.Injective (masked T v) := fun _ _ h ↦
  hi (funext fun j ↦ Bool.xor_right_inj.mp (congrFun h j))

/-- Pair reversal as a condition on the rows, without any cyclic order. -/
def Reverses (T : Fin (2 * m) → Word m) :=
  ∀ i j k, ∃ l, T l j = T i k ∧ T l k = T i j

theorem Balanced.reverses (h : Balanced T) : Reverses T := by
  obtain ⟨b, w, hw, -, he⟩ := h
  have rev (i j k) (hj : T i j = true) (hk : T i k = false) :
      ∃ l, T l j = false ∧ T l k = true := by
    by_contra! hn
    have hlt : (∑ l, if T l k then w l else 0) < ∑ l, if T l j then w l else 0 := by
      refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨i, Finset.mem_univ _, by simp [hj, hk, hw]⟩
      cases h : T l j
      · simp [hn l h]
      · split <;> simp [le_of_lt (hw l)]
    rw [he, he] at hlt
    exact lt_irrefl _ hlt
  intro i j k
  rcases Bool.eq_false_or_eq_true (T i j) with hj | hj <;>
    rcases Bool.eq_false_or_eq_true (T i k) with hk | hk
  · exact ⟨i, hj.trans hk.symm, hk.trans hj.symm⟩
  · obtain ⟨l, h₁, h₂⟩ := rev i j k hj hk
    exact ⟨l, h₁.trans hk.symm, h₂.trans hj.symm⟩
  · obtain ⟨l, h₁, h₂⟩ := rev i k j hk hj
    exact ⟨l, h₂.trans hk.symm, h₁.trans hj.symm⟩
  · exact ⟨i, hj.trans hk.symm, hk.trans hj.symm⟩

/-- The three blocks switch Aᵢ, Bᵢ, Bᵢ₋₁, Aᵢ. The B columns have indices 3, 4, 5. -/
def order : Fin 6 × Bool ≃ Fin (2 * 6) where
  toFun p := (if p.2 then ![3, 7, 11, 6, 10, 2] else ![0, 4, 8, 1, 5, 9]) p.1
  invFun := ![(0, false), (3, false), (5, true), (0, true), (1, false), (4, false),
    (3, true), (1, true), (2, false), (5, false), (4, true), (2, true)]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- Start at the singleton B₂. -/
def start : Word 6 := ![false, false, false, false, false, true]

/-- The maximal six-bit table. -/
def twelve (i : Fin (2 * 6)) := walk order start i.val

theorem twelve_injective : Function.Injective twelve := by unfold Function.Injective; decide

set_option maxHeartbeats 1500000 in
-- Check every row and ordered column pair, including the search for its witness.
theorem twelve_reverses : Reverses twelve := by unfold Reverses; decide

private theorem same_mask {v : Word m} (h : Reverses (masked T v)) (j k : Fin m)
    (missing : ∀ i, ¬ (T i j = true ∧ T i k = true))
    (hit : ∃ i, T i j = false ∧ T i k = false) : v j = v k := by
  obtain ⟨i, hj, hk⟩ := hit
  obtain ⟨l, hl, hl'⟩ := h i j k
  specialize missing l
  simp only [masked, hj, hk, Bool.xor_false] at hl hl'
  cases ha : v j <;> cases hb : v k <;> simp_all

theorem twelve_mask {v : Word 6} (h : Reverses (masked twelve v)) : ∀ j, v j = v 0 := by
  have h1 := same_mask h 1 0 (by decide) (by decide)
  have h2 := same_mask h 2 0 (by decide) (by decide)
  have h3 := same_mask h 3 2 (by decide) (by decide)
  have h4 := same_mask h 4 0 (by decide) (by decide)
  have h5 := same_mask h 5 1 (by decide) (by decide)
  intro j
  fin_cases j
  exacts [rfl, h1, h2, h3.trans h2, h4, h5.trans h1]

private def count (i : Fin (2 * 6)) (j k l : Fin 6) :=
  (twelve i j).toNat + (twelve i k).toNat + (twelve i l).toNat

/-- Every row has at least as many B entries as A entries, strictly more in row zero. -/
theorem twelve_unbalanced (v : Word 6) : ¬ Balanced (masked twelve v) := by
  intro h
  have hv := twelve_mask h.reverses
  obtain ⟨b, w, hw, hsum, he⟩ := h
  let f (j : Fin 6) (i : Fin (2 * 6)) := if twelve i j then w i else 0
  have hf (j : Fin 6) : ∑ i, f j i = if v 0 then 1 - b else b := by
    specialize he j
    simp only [masked, hv] at he
    cases h0 : v 0
    · simpa [f, h0] using he
    · simp only [h0, Bool.true_xor] at he
      rw [ite_eq_left rfl, ← he, ← hsum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases e : twelve i j <;> simp [f, e]
  have hc (i : Fin (2 * 6)) (j k l) :
      f j i + f k i + f l i = (count i j k l : ℝ) * w i := by
    cases hj : twelve i j <;> cases hk : twelve i k <;> cases hl : twelve i l <;>
      simp [count, f, hj, hk, hl] <;> ring
  have hle : ∀ i, count i 0 1 2 ≤ count i 3 4 5 := by decide
  have hlt : (∑ i, (f 0 i + f 1 i + f 2 i)) < ∑ i, (f 3 i + f 4 i + f 5 i) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · rw [hc, hc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle i) (hw i).le
    · rw [hc, hc]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show count 0 0 1 2 < count 0 3 4 5 by
        decide)) (hw 0)
  simp only [Finset.sum_add_distrib, hf, lt_self_iff_false] at hlt

theorem twelve_impossible (a : ℝ) (tap : Fin 6 → ℕ) (v : Word 6) :
    ¬ ReadsAt (masked twelve v) a tap := fun h ↦
  twelve_unbalanced v (h.balanced (by decide) (masked_injective twelve_injective v))

/-- The obstruction occurs on an exact stable cut menu and on distinct surviving sensors. -/
theorem twelve_physical {r : ℝ} {E : Set ℂ} (hr : necklaceRadius 5 ≤ r)
    (hE : ¬ RelativelyDense E) (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ (z : Fin 6 × Site → ℂ) (a : Fin 6 → Label),
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableTable z twelve ∧ (∀ j, Label.weight (a j) = 0) ∧
      Function.Injective (Label.internal ∘ a) ∧
      Installed r E (Label.internal ∘ a) start twelve :=
  common_walk hr (by decide) hE seed hs order start

end TDCSG.Tiling.ArcTest
