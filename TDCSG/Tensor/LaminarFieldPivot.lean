/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarFieldWeight
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Integral column elimination with weight as a tie breaker
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Finset Matrix

noncomputable section

variable {K F I Γ : Type*} [Field K] [Fintype F] [LinearOrderedCommGroupWithZero Γ]
    (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)] (v : Valuation K Γ)
    {U : Set F} {X : (∀ x, L (p x)) → K}

/-- All entries are integral. Positive weights vanish on reduction. -/
def Controlled (X : (∀ x, L (p x)) → K) : Prop :=
  ∀ a, v (X a) ≤ 1 ∧ (0 < weight p L a → v (X a) < 1)

/-- Pivot coefficients are integral. At unit size they move towards larger weights. -/
def Pivot (r : Side (fun x ↦ L (p x)) U) (c : Side (fun x ↦ L (p x)) U → K) : Prop :=
  ∀ a, v (c a) ≤ 1 ∧ (v (c a) = 1 → rowWeight p L U a ≤ rowWeight p L U r)

open Classical in
/-- First maximize valuation size, then row weight. -/
theorem exists_pivot (U : Set F) (T : (∀ x, L (p x)) → K) (ht : T ≠ 0) :
    ∃ r c, Pivot p L v (U := U) r c ∧
      (flatten (eliminate r c T) U).rank < (flatten T U).rank := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp ht
  let b : Side (fun x ↦ L (p x)) Uᶜ := fun i ↦ a i
  let f := (flatten T U).col b
  let a₀ : Side (fun x ↦ L (p x)) U := fun i ↦ a i
  have hm : merge U a₀ b = a := by
    funext x
    by_cases h : x ∈ U <;> simp [merge, a₀, b, h]
  have h0 : f a₀ ≠ 0 := by
    change T (merge U a₀ b) ≠ 0
    rwa [hm]
  obtain ⟨s, _, hs⟩ := exists_max_image univ (fun x ↦ v (f x)) ⟨a₀, mem_univ _⟩
  obtain ⟨r, hr, hmax⟩ := exists_max_image {x | v (f x) = v (f s)}
    (rowWeight p L U) ⟨s, by simp⟩
  have he := (mem_filter.mp hr).2
  have hl (x) : v (f x) ≤ v (f r) := he.symm ▸ hs x (mem_univ _)
  have hp := lt_of_lt_of_le (v.pos_iff.mpr h0) (hl a₀)
  have hn := v.pos_iff.mp hp
  refine ⟨r, fun x ↦ f x / f r, fun x ↦ ?_, rank_eliminate_lt _ _ T b hn ?_⟩
  · rw [v.map_div]
    exact ⟨(div_le_one₀ hp).mpr (hl x), fun h ↦
      hmax x (mem_filter.mpr ⟨mem_univ _, ((div_eq_one_iff_eq hp.ne').mp h).trans he⟩)⟩
  · intro x
    exact div_mul_cancel₀ (f x) hn

variable {p L v} {r : Side (fun x ↦ L (p x)) U} {c : Side (fun x ↦ L (p x)) U → K}

private theorem small (hc : Pivot p L v r c) (hx : Controlled p L v X)
    (a : ∀ x, L (p x)) (h : 0 ≤ weight p L a)
    (ht : 0 < weight p L a ∨ rowWeight p L U (fun i ↦ a i) ≠ rowWeight p L U r) :
    v (c (fun i ↦ a i) * X (replaceSide r a)) < 1 := by
  rw [map_mul]
  rcases lt_or_eq_of_le (hc (fun i ↦ a i)).1 with hlt | he
  · exact (mul_le_of_le_one_right' (hx _).1).trans_lt hlt
  rw [he, one_mul]
  apply (hx _).2
  have hw := (hc _).2 he
  have hd := weight_replace p L r a
  rcases ht with ht | ht
  · exact ht.trans_le (sub_nonneg.mp (hd.symm ▸ sub_nonneg.mpr hw))
  · exact h.trans_lt (sub_pos.mp (hd.symm ▸ sub_pos.mpr (lt_of_le_of_ne hw ht)))

theorem Pivot.controlled (hc : Pivot p L v r c) (hx : Controlled p L v X) :
    Controlled p L v (eliminate r c X) := by
  intro a
  refine ⟨v.map_sub_le (hx a).1 ?_, fun h ↦
    v.map_sub_lt ((hx a).2 h) (small hc hx a h.le (.inl h))⟩
  rw [map_mul]
  exact mul_le_one' (hc _).1 (hx _).1

variable [Fintype I] [∀ i, Nonempty (L i)]

open Classical in
/-- Fraction of independent assignments still giving a unit. -/
def fraction (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)] (v : Valuation K Γ)
    (X : (∀ x, L (p x)) → K) : ℝ :=
  (#{d : ∀ i, L i | v (X (address p L d)) = 1} : ℝ) / Fintype.card (∀ i, L i)

open Classical in
/-- One pivot costs at most one reciprocal crossing dimension. -/
theorem Pivot.loss (hc : Pivot p L v r c) (hx : Controlled p L v X) :
    fraction p L v X ≤ fraction p L v (eliminate r c X) + 1 / Fintype.card (Crossing p L U) := by
  let A (Y : (∀ x, L (p x)) → K) : Finset (∀ i, L i) := {d : ∀ i, L i | v (Y (address p L d)) = 1}
  let B : Finset (∀ i, L i) := {d : ∀ i, L i |
    rowWeight p L U (fun x ↦ address p L d x) = rowWeight p L U r}
  have h : A X ⊆ A (eliminate r c X) ∪ B := by
    intro d hd
    have hu := (mem_filter.mp hd).2
    rw [mem_union]
    refine or_iff_not_imp_right.mpr fun hn ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hs := small hc hx (address p L d) (weight_address p L d).ge
      (.inr fun he ↦ hn (mem_filter.mpr ⟨mem_univ _, he⟩))
    exact (v.map_sub_eq_of_lt_left (hs.trans_eq hu.symm)).trans hu
  have hl : (#(A X) : ℝ) ≤ #(A (eliminate r c X)) + (#B : ℝ) := by
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  refine (div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤
    Fintype.card (∀ i, L i))).trans ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast card_ties p L U (rowWeight p L U r)

end

end TDCSG.Tensor.Laminar.Arithmetic
