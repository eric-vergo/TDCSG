/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Combinatorics.Tiling.Tile
public import TDCSG.Physics.CodePatch

/-!
# Erasure of observations of placed tiles

A row assigns a placed tile to each address. A common observation of a tile
gives the symbol at that address. Restricting the observations along a known
erasure gives the two registers of a uniform patch code.
-/

@[expose] public section

open DiscreteTiling
open TDCSG.Physics.Code
open scoped ComplexConjugate

namespace TDCSG.Tiling.Readout

variable {G X T S L I A : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X T}

/-- A patch whose two registers are the observations on the erased and retained addresses. -/
def patch (observe : PlacedTile ps → A) (erased : Set S)
    (rows : L × I → S → PlacedTile ps) : Patch L I (erased → A) ((erasedᶜ : Set S) → A) where
  lost p := erased.domRestrict (observe ∘ rows p)
  kept p := erasedᶜ.domRestrict (observe ∘ rows p)

variable (observe : PlacedTile ps → A) (erased : Set S) (rows : L × I → S → PlacedTile ps)

@[simp] theorem patch_lost_apply (p : L × I) (j : erased) :
    (patch observe erased rows).lost p j = observe (rows p j) := rfl

@[simp] theorem patch_kept_apply (p : L × I) (j : (erasedᶜ : Set S)) :
    (patch observe erased rows).kept p j = observe (rows p j) := rfl

variable [Fintype I] [DecidableEq (erased → A)]

/-- The uniform patch criterion in terms of the observations at the fixed addresses. -/
theorem correctable_iff :
    (patch observe erased rows).Correctable ↔
      (∀ p q : L × I, (∀ j : (erasedᶜ : Set S), observe (rows p j) = observe (rows q j)) →
        p = q) ∧
      ∀ (a b : L) (e : erased → A),
        Nat.card {i : I // ∀ j : erased, observe (rows (a, i) j) = e j} =
          Nat.card {i : I // ∀ j : erased, observe (rows (b, i) j) = e j} := by
  have card_fiber (a : L) (e : erased → A) :
      Fintype.card {i : I // (patch observe erased rows).lost (a, i) = e} =
        Nat.card {i : I // ∀ j : erased, observe (rows (a, i) j) = e j} :=
    Nat.card_eq_fintype_card.symm.trans
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨congrFun, funext⟩))
  constructor
  · intro h
    refine ⟨fun _ _ hpq ↦ h.unique (funext hpq), fun a b e ↦ ?_⟩
    rw [← card_fiber, ← card_fiber, h.counts]
  · rintro ⟨hunique, hcounts⟩
    refine ⟨fun {_ _} hpq ↦ hunique _ _ (congrFun hpq), fun a b e ↦ ?_⟩
    rw [card_fiber, card_fiber, hcounts]

/-- Relabelling the addresses and pulling back the erasure along the same equivalence preserves
the uniform patch criterion. -/
theorem correctable_reindex_iff {U : Type*} (e : U ≃ S)
    [DecidableEq ((e ⁻¹' erased : Set U) → A)] :
    (patch observe (e ⁻¹' erased) (fun p ↦ rows p ∘ e)).Correctable ↔
      (patch observe erased rows).Correctable := by
  let P := patch observe erased rows
  let Q := patch observe (e ⁻¹' erased) (fun p ↦ rows p ∘ e)
  let E := Equiv.arrowCongr
    (e.subtypeEquivOfSubtype : (e ⁻¹' erased : Set U) ≃ erased) (Equiv.refl A)
  let R := Equiv.arrowCongr
    (e.subtypeEquivOfSubtype (p := fun j ↦ j ∈ erasedᶜ) :
      ((e ⁻¹' erased)ᶜ : Set U) ≃ (erasedᶜ : Set S)) (Equiv.refl A)
  have hlost (p : L × I) : Q.lost p = E.symm (P.lost p) := rfl
  have hkept : Q.kept = R.symm ∘ P.kept := rfl
  have unique_iff : Function.Injective Q.kept ↔ Function.Injective P.kept := by
    rw [hkept]
    exact ⟨fun h _ _ hpq ↦ h (congrArg R.symm hpq), R.symm.injective.comp⟩
  have card_fiber (a : L) (f : (e ⁻¹' erased : Set U) → A) :
      Fintype.card {i : I // Q.lost (a, i) = f} =
        Fintype.card {i : I // P.lost (a, i) = E f} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by rw [hlost, E.symm_apply_eq])
  change Q.Correctable ↔ P.Correctable
  constructor
  · refine fun h ↦ ⟨unique_iff.1 h.unique, fun a b f ↦ ?_⟩
    simpa only [card_fiber, E.apply_symm_apply] using h.counts a b (E.symm f)
  · exact fun h ↦ ⟨unique_iff.2 h.unique, fun a b f ↦ by rw [card_fiber, card_fiber, h.counts]⟩

variable [Fintype L] [Nonempty I] [DecidableEq ((erasedᶜ : Set S) → A)] [Fintype (erased → A)]

/-- The pointwise criterion gives a single coherent decoder of the retained register.
It recovers every logical outer product after tracing out the erased register. -/
theorem recover (a : L)
    (hkept : ∀ p q : L × I,
      (∀ j : (erasedᶜ : Set S), observe (rows p j) = observe (rows q j)) → p = q)
    (hlost : ∀ (a b : L) (e : erased → A),
      Nat.card {i : I // ∀ j : erased, observe (rows (a, i) j) = e j} =
        Nat.card {i : I // ∀ j : erased, observe (rows (b, i) j) = e j}) :
    ∃ h : (patch observe erased rows).Correctable, ∀ (x y : L → ℂ) (b c : L),
      h.decode a (Patch.Correctable.erase ((patch observe erased rows).encode x)
        ((patch observe erased rows).encode y)) b c = x b * conj (y c) := by
  have h := (correctable_iff observe erased rows).2 ⟨hkept, hlost⟩
  exact ⟨h, h.recover a⟩

end TDCSG.Tiling.Readout
