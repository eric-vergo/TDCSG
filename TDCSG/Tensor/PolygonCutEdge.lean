/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutLine

/-!
# Supporting edges from half-plane measurements

Use the two orientations of a supporting line to count empty sides. Both orientations
occur on a two-site class. A larger class has at most one orientation per edge.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F I : Type*} {z : F → ℂ} {i j k : F} {p : F → I}

/-- A directed edge with the whole class on the left or on the line. -/
structure Forward (z : F → ℂ) (p : F → I) (i j : F) : Prop where
  ne : i ≠ j
  same : p i = p j
  left : ∀ k, p k = p i → 0 ≤ turn z i j k

theorem Forward.strict (e : Forward z p i j) (hz : General z)
    (hk : p k = p i) (hi : k ≠ i) (hj : k ≠ j) : 0 < turn z i j k :=
  (e.left k hk).lt_of_ne (hz.nonzero e.ne hi hj).symm

theorem Forward.unique (e : Forward z p i j) (hz : General z) (d : Forward z p i k) :
    j = k := by
  by_contra h
  have h₁ := e.strict hz d.same.symm d.ne.symm (Ne.symm h)
  have h₂ := d.left j e.same.symm
  rw [turn_flip] at h₂
  exact (not_lt.mpr h₂) (neg_neg_of_pos h₁)

theorem Forward.unique_in (e : Forward z p i j) (hz : General z) (d : Forward z p k j) :
    i = k := by
  by_contra h
  have h₁ := e.strict hz (d.same.trans e.same.symm) (Ne.symm h) d.ne
  have h₂ := d.left i (e.same.trans d.same.symm)
  rw [turn_rotate, turn_flip] at h₂
  linarith

theorem Forward.pair_iff (e : Forward z p i j) (hz : General z) :
    Forward z p j i ↔ ∀ k, p k = p i → k = i ∨ k = j := by
  constructor
  · intro d k hk
    by_contra! h
    have h₁ := e.strict hz hk h.1 h.2
    have h₂ := d.left k (hk.trans e.same)
    rw [turn_swap] at h₂
    linarith
  · intro h
    refine ⟨e.ne.symm, e.same.symm, fun k hk ↦ ?_⟩
    rcases h k (hk.trans e.same.symm) with rfl | rfl <;> simp

variable [Finite F] (hz : General z)

/-- The observed graph uses only the four-cut detector. -/
def Adj (hz : General z) (R : Readings z) (i j : F) : Prop := 0 < query hz R i j

variable [Fintype I] (p : F → I) (w : I → ℕ)

open Classical in
/-- Each permitted orientation contributes the weight once. -/
theorem query_profile (i j : F) :
    query hz (observe z (profile p w)) i j =
      (if Forward z p j i then w (p i) else 0) +
      (if Forward z p i j then w (p i) else 0) := by
  by_cases h : i = j
  · subst j
    have hn : ¬ Forward z p i i := fun e ↦ e.ne rfl
    simp [query, hn]
  rw [query_observe hz _ h, diff_profile p w h (by simp [side]) (by simp [side])]
  by_cases hc : p i = p j
  · have h₁ : Disjoint {k | p k = p i} (side z i j) ↔ Forward z p j i := by
      rw [Set.disjoint_left]
      constructor
      · intro d
        refine ⟨(Ne.symm h), hc.symm, fun k hk ↦ ?_⟩
        rw [turn_swap]
        exact neg_nonneg.mpr (not_lt.mp (d (hk.trans hc.symm)))
      · intro d k hk ht
        have hd := d.left k (Eq.trans hk hc)
        rw [turn_swap] at hd
        exact not_lt_of_ge (neg_nonneg.mp hd) ht
    have h₂ : {k | p k = p i} ⊆ insert i (insert j (side z i j)) ↔ Forward z p i j := by
      constructor
      · intro d
        refine ⟨h, hc, fun k hk ↦ ?_⟩
        rcases d hk with rfl | rfl | hk'
        · simp
        · simp
        · exact le_of_lt hk'
      · intro d k hk
        by_cases hi : k = i
        · exact .inl hi
        by_cases hj : k = j
        · exact .inr (.inl hj)
        exact .inr (.inr (d.strict hz hk hi hj))
    rw [payment, ite_eq_left ⟨rfl, hc.symm⟩, if_congr h₁ rfl rfl, if_congr h₂ rfl rfl]
  · have h₁ : ¬ Forward z p i j := fun e ↦ hc e.same
    have h₂ : ¬ Forward z p j i := fun e ↦ hc e.same.symm
    simp [payment, Ne.symm hc, h₁, h₂]

/-- Positive differences detect precisely supporting edges of positive classes. -/
theorem adj_iff (i j : F) :
    Adj hz (observe z (profile p w)) i j ↔
      0 < w (p i) ∧ (Forward z p i j ∨ Forward z p j i) := by
  rw [Adj, query_profile]
  split_ifs <;> grind

theorem adj_same (h : Adj hz (observe z (profile p w)) i j) : p i = p j := by
  rcases ((adj_iff hz p w i j).mp h).2 with e | e
  · exact e.same
  · exact e.same.symm

theorem adj_symm (h : Adj hz (observe z (profile p w)) i j) :
    Adj hz (observe z (profile p w)) j i := by
  obtain ⟨hw, e⟩ := (adj_iff hz p w i j).mp h
  exact (adj_iff hz p w j i).mpr ⟨by rwa [← adj_same hz p w h], e.symm⟩

end

end TDCSG.Tensor.PolygonCut
