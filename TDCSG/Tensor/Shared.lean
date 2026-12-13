/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SharedBlocks

/-!
# Shared indices and their flattenings

Occurrences can have coincident positions. A map `p` names the index copied at each occurrence.
-/

@[expose] public section


namespace TDCSG.Tensor

noncomputable section

variable {F I R : Type*} {D : F → Type*}

open Classical in
/-- Merge the two sides of a cut, retaining the original coordinate order. -/
def merge (U : Set F) (a : ∀ x : U, D x) (b : ∀ x : ↥Uᶜ, D x) (x : F) : D x :=
  if h : x ∈ U then a ⟨x, h⟩ else b ⟨x, h⟩

/-- The matrix of tensor coefficients across a cut. -/
def flatten (T : (∀ x, D x) → R) (U : Set F) :
    Matrix (∀ x : U, D x) (∀ x : ↥Uᶜ, D x) R :=
  Matrix.of fun a b ↦ T (merge U a b)

variable (R) [Field R] (p : F → I) (L : I → Type*) (U : Set F)

open Classical in
/-- A coefficient is one exactly for simultaneous copies of one value per index. -/
def shared (a : ∀ x, L (p x)) : R :=
  if ∃ d : ∀ i, L i, ∀ x, d (p x) = a x then 1 else 0

/-- Indices with occurrences on both sides of the cut. -/
def Split (i : I) : Prop := i ∈ p '' U ∧ i ∈ p '' Uᶜ

/-- Assignments to crossing indices. -/
abbrev Crossing := ∀ i : {i // Split p U i}, L i

/-- Assignments internal to a single side. -/
abbrev Internal := ∀ i : ↥(p '' U \ p '' Uᶜ), L i

open Classical in
/-- Read out the labels on the first side. -/
def sharedRow (u : Internal p L U × Crossing p L U) (x : U) : L (p x) :=
  if h : p x ∈ p '' Uᶜ then u.2 ⟨_, ⟨x, x.2, rfl⟩, h⟩ else u.1 ⟨_, ⟨x, x.2, rfl⟩, h⟩

open Classical in
/-- Read out the labels on the second side. -/
def sharedCol (v : Internal p L Uᶜ × Crossing p L U) (x : ↥Uᶜ) : L (p x) :=
  if h : p x ∈ p '' U then v.2 ⟨_, h, x, x.2, rfl⟩
  else v.1 ⟨_, ⟨x, x.2, rfl⟩, by simpa using h⟩

theorem sharedRow_injective : Function.Injective (sharedRow p L U) := by
  intro a b h
  apply Prod.ext
  · funext j
    rcases j with ⟨i, ⟨x,hx,rfl⟩, hi⟩
    simpa only [sharedRow, dite_eq_right hi] using congrFun h ⟨x,hx⟩
  · funext j
    rcases j with ⟨i, ⟨x,hx,rfl⟩, hi⟩
    simpa only [sharedRow, dite_eq_left hi] using congrFun h ⟨x,hx⟩

theorem sharedCol_injective : Function.Injective (sharedCol p L U) := by
  intro a b h
  apply Prod.ext
  · funext j
    rcases j with ⟨i, ⟨x,hx,rfl⟩, hi⟩
    rw [compl_compl] at hi
    simpa only [sharedCol, dite_eq_right hi] using congrFun h ⟨x,hx⟩
  · funext j
    rcases j with ⟨i, hi, x,hx,rfl⟩
    simpa only [sharedCol, dite_eq_left hi] using congrFun h ⟨x,hx⟩

theorem shared_blocks [∀ i, Nonempty (L i)] :
    Blocks (flatten (shared R p L) U) (sharedRow p L U) (sharedCol p L U) := by
  refine ⟨sharedRow_injective .., sharedCol_injective .., ?_, ?_⟩
  · intro a b k
    classical
    apply ite_eq_left
    let d (i : I) : L i :=
      if h : i ∈ p '' U then
        if h' : i ∈ p '' Uᶜ then k ⟨i,h,h'⟩ else a ⟨i,h,h'⟩
      else if h' : i ∈ p '' Uᶜ then b ⟨i,h',by simpa using h⟩ else Classical.arbitrary _
    refine ⟨d, fun x ↦ ?_⟩
    by_cases hx : x ∈ U
    · have hi : p x ∈ p '' U := ⟨x,hx,rfl⟩
      simp only [d, dite_eq_left hi, merge, dite_eq_left hx, sharedRow]
    · have hi : p x ∈ p '' Uᶜ := ⟨x,hx,rfl⟩
      simp only [d, dite_eq_left hi, merge, dite_eq_right hx, sharedCol]
  · intro a b h
    simp only [flatten, Matrix.of_apply, shared, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at h
    obtain ⟨d,hd⟩ := h
    refine ⟨fun i ↦ d i, fun i ↦ d i, fun i ↦ d i, ?_, ?_⟩
    · funext ⟨x,hx⟩
      simpa [sharedRow, merge, hx] using hd x
    · funext ⟨x,hx⟩
      change x ∉ U at hx
      simpa [sharedCol, merge, hx] using hd x

variable [Fintype I] [Fintype F] [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

open Classical in
/-- The rank is the product of the sizes of the crossing alphabets. -/
theorem rank_shared :
    (flatten (shared R p L) U).rank =
      ∏ i : {i // Split p U i}, Fintype.card (L i) := by
  rw [(shared_blocks R p L U).rank, Fintype.card_pi]

end

end TDCSG.Tensor
