/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodePatch
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Coherent boundary records

For a logical basis X and a pair of readings A, B:
* all diagonal observables descend to A iff A separates X;
* after erasing B, arbitrary outer products are recoverable iff A separates X
  and B is constant;
* the Schmidt rank of ∑ₓ |A x⟩ |x, B x⟩ is the number of distinct A readings.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Physics.Code.Patch.Correctable

namespace TDCSG.Physics.Holography

variable {X R E : Type*} (A : X → R) (B : X → E)

/-- Every diagonal operator on the logical basis acts by a function of the visible label. -/
def Diagonal : Prop := ∀ f : X → ℂ, ∃ g : R → ℂ, ∀ x, g (A x) = f x

theorem diagonal_iff : Diagonal A ↔ Function.Injective A := by
  classical
  constructor
  · intro h x y he
    obtain ⟨g, hg⟩ := h (ket x)
    by_contra hn
    have hd := (hg x).symm.trans ((congrArg g he).trans (hg y))
    simp [ket, Ne.symm hn] at hd
  · intro h f
    exact ⟨Function.extend A f 0, fun x ↦ h.extend_apply _ _ _⟩

/-- The single-sample patch sends x to |B x⟩ |A x⟩. -/
def record : Patch X Unit E R := ⟨B ∘ Prod.fst, A ∘ Prod.fst⟩

variable [DecidableEq E] [DecidableEq R]

omit [DecidableEq R] in
theorem correctable (ha : Function.Injective A) (hb : ∀ i j, B i = B j) :
    (record A B).Correctable where
  unique := by
    rintro ⟨i, u⟩ ⟨j, v⟩ he
    exact Prod.ext (ha he) (Subsingleton.elim _ _)
  counts := by
    intro i j e
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl Unit) fun _ ↦ by simp [record, hb i j]

variable [Fintype X] [Fintype E]

/-- Allow any decoder on the retained matrix. The positive direction provides
the coherent relabelling decoder from the patch theorem. -/
def Recoverable : Prop :=
  ∃ D : (R → R → ℂ) → X → X → ℂ, ∀ (x y : X → ℂ) (i j : X),
    D (erase ((record A B).encode x) ((record A B).encode y)) i j = x i * conj (y j)

omit [Fintype E] in
theorem encode_ket [DecidableEq X] (i : X) :
    (record A B).encode (ket i) = raw (B i, A i) := by
  funext e a
  unfold Patch.encode
  rw [Finset.sum_eq_single (i, ())]
  · simp [record, ket, raw, uniform, eq_comm, ite_and]
  · rintro ⟨j, u⟩ _ hj
    have hji : j ≠ i := fun h ↦ hj (Prod.ext h (Subsingleton.elim _ _))
    simp [ket, hji]
  · simp

theorem recoverable_iff :
    Recoverable A B ↔ Function.Injective A ∧ ∀ i j, B i = B j := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    have hb (i j : X) : B i = B j := by
      by_contra hn
      have h := hD (ket i) (ket j) i j
      have h' := hD 0 (ket j) i j
      rw [encode_ket, encode_ket, raw_coherence_zero (p := (B i, A i))
        (q := (B j, A j)) hn] at h
      have hz : (record A B).encode 0 = 0 := by
        funext e a
        simp [Patch.encode]
      have he : erase ((record A B).encode 0) ((record A B).encode (ket j)) = 0 := by
        funext a b
        simp [erase, hz]
      rw [he] at h'
      simp [ket, h'] at h
    refine ⟨?_, hb⟩
    intro i j hij
    by_contra hn
    have h := hD (ket i) (ket i) i i
    have h' := hD (ket j) (ket j) i i
    rw [encode_ket, hij, hb i j, ← encode_ket A B j, h'] at h
    simp [ket, hn] at h
  · rintro ⟨ha, hb⟩
    rcases isEmpty_or_nonempty X with h | h
    · exact ⟨0, fun _ _ j ↦ isEmptyElim j⟩
    obtain ⟨i⟩ := h
    have hc := correctable A B ha hb
    exact ⟨hc.decode i, hc.recover i⟩

/-- Flatten the coherent atlas across the retained bank. The reference label
travels with the complementary bank. -/
def atlas : Matrix R (X × E) ℂ :=
  Matrix.of fun a p ↦ raw (B p.1, A p.1) p.2 a

theorem rank_atlas :
    (atlas A B).rank = (Finset.univ.image A).card := by
  classical
  let S := Finset.univ.image A
  choose x hx using fun a : S ↦ Finset.mem_image.mp a.property
  have he : (atlas A B).submatrix (fun a : S ↦ a.val) (fun a : S ↦ (x a, B (x a))) = 1 := by
    ext a b
    simp [atlas, raw, ket, (hx b).2, Matrix.one_apply]
  apply le_antisymm
  · apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro a ha
    funext p
    have hn : a ≠ A p.1 := fun h ↦ ha (h.symm ▸ Finset.mem_image_of_mem A (Finset.mem_univ _))
    simp [Matrix.row, atlas, raw, ket, hn]
  · have h := (atlas A B).rank_submatrix_le (fun a : S ↦ a.val) (fun a : S ↦ (x a, B (x a)))
    rwa [he, Matrix.rank_one, Fintype.card_coe] at h

end TDCSG.Physics.Holography
