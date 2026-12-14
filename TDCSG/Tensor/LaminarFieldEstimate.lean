/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarFieldPivot

/-!
# Charging each summand at its assigned cut in any characteristic
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Finset Matrix

noncomputable section

variable {K F I J C : Type*} [Field K] [Fintype F] [Fintype I] [Fintype J]
    (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

open scoped NNReal

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

open Classical in
/-- The fraction of units on shared addresses bounds the necessary rank budget
when the positive-weight half vanishes on reduction. -/
theorem fraction_bound (T : J → (∀ x, L (p x)) → K) {S : J → Set F}
    (hs : Compatible S) (hx : Controlled p L v (∑ j, T j)) :
    fraction p L v (∑ j, T j) ≤
      ∑ j, ((flatten (T j) (S j)).rank : ℝ) / Fintype.card (Crossing p L (S j)) := by
  by_cases hn : ∃ i, T i ≠ 0
  · obtain ⟨i, hi, hmin⟩ :=
      exists_min_image {i | T i ≠ 0} (fun j ↦ (S j).ncard) (by
        obtain ⟨j, hj⟩ := hn; exact ⟨j, by simp [hj]⟩)
    obtain ⟨r, c, hc, hlt⟩ := exists_pivot p L v (S i) (T i) (mem_filter.mp hi).2
    let R := eliminate r c
    have hr (j : J) (_ : j ∈ univ) :
        (flatten (R (T j)) (S j)).rank ≤ (flatten (T j) (S j)).rank := by
      by_cases hj : T j = 0
      · simp [hj]
      apply rank_eliminate_le
      rcases hs i j with h | h | h
      · exact Or.inl h
      · exact Or.inl (of_not_not fun h' ↦
          (hmin j (by simp [hj])).not_gt (Set.ncard_lt_ncard ⟨h, h'⟩))
      · exact Or.inr (fun _ h₁ h₂ ↦ Set.disjoint_left.mp h h₁ h₂)
    have hx' : Controlled p L v (∑ j, R (T j)) := by
      rw [← map_sum]
      exact hc.controlled hx
    have ih := fraction_bound (fun j ↦ R (T j)) hs hx'
    have h := hc.loss hx
    rw [map_sum] at h
    refine h.trans ((add_le_add_left ih _).trans ?_)
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
      (fun j ↦ ((flatten (T j) (S j)).rank : ℝ) / Fintype.card (Crossing p L (S j))) (mem_univ i),
      add_assoc, ← add_div]
    refine add_le_add (sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr j (mem_univ _))) (by positivity))
      (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Nat.succ_le_of_lt hlt
  · push Not at hn
    have hz : fraction p L v (∑ j, T j) = 0 := by simp [hn, fraction]
    rw [hz]
    exact sum_nonneg fun _ _ ↦ by positivity
termination_by ∑ j, (flatten (T j) (S j)).rank
decreasing_by exact sum_lt_sum hr ⟨i, mem_univ _, hlt⟩

open Classical in
/-- The summands themselves can have arbitrary denominators and cancellations.
Only the error relative to the shared tensor must vanish on reduction. -/
theorem assigned (T : J → (∀ x, L (p x)) → K) {S : J → Set F} (hs : Compatible S)
    (he : ∀ a, v ((shared K p L - ∑ j, T j) a) < 1) :
    1 ≤ ∑ j, ((flatten (T j) (S j)).rank : ℝ) / Fintype.card (Crossing p L (S j)) := by
  let X := ∑ j, T j
  have hu (d : ∀ i, L i) : v (X (address p L d)) = 1 := by
    have h : v (1 - X (address p L d)) < 1 := by
      simpa only [Pi.sub_apply, shared, ite_eq_left (show ∃ e : ∀ i, L i,
        ∀ x, e (p x) = address p L d x from ⟨d, fun _ ↦ rfl⟩)] using he (address p L d)
    have h' := v.map_sub_eq_of_lt_left (h.trans_eq v.map_one.symm)
    simpa using h'
  have hx : Controlled p L v X := by
    intro a
    by_cases hm : ∃ d : ∀ i, L i, ∀ x, d (p x) = a x
    · obtain ⟨d, hd⟩ := hm
      rw [← show address p L d = a from funext hd, hu, weight_address]
      exact ⟨le_rfl, fun h ↦ (lt_irrefl _ h).elim⟩
    · have h : v (X a) < 1 := by simpa [shared, hm, X] using he a
      exact ⟨h.le, fun _ ↦ h⟩
  have h : fraction p L v X = 1 := by
    simp only [fraction, hu, filter_true, card_univ]
    exact div_self (by positivity)
  exact h.ge.trans (fraction_bound p L v T hs hx)

open Classical in
/-- Exact identities over any field, including positive characteristic. -/
theorem assigned_exact (T : J → (∀ x, L (p x)) → K) {S : J → Set F}
    (hs : Compatible S) (he : shared K p L = ∑ j, T j) :
    1 ≤ ∑ j, ((flatten (T j) (S j)).rank : ℝ) / Fintype.card (Crossing p L (S j)) := by
  exact assigned p L (1 : Valuation K ℝ≥0) T hs (by simp [he])

end

end TDCSG.Tensor.Laminar.Arithmetic
