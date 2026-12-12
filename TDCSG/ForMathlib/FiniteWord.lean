/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Preorder.Finite

/-!
# Infinite words over finite alphabets

Compactness gives a word whose prefix of each length agrees with a word from a prescribed
nested family. For a word with finitely many colours, its finite substrings also give a
word in which every colour that occurs has bounded gaps.
-/

@[expose] public section

open Set

namespace TDCSG

/-- A nested sequence of nonempty sets of words over a finite alphabet admits a word whose
prefix through `m` agrees with a word from the `m`th set, for every `m`. -/
theorem exists_word_with_prefixes {α : Type*} [Finite α] (W : ℕ → Set (ℕ → α))
    (hW : Antitone W) (hne : ∀ m, (W m).Nonempty) :
    ∃ f : ℕ → α, ∀ m, ∃ g ∈ W m, ∀ j ≤ m, f j = g j := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := discreteTopology_bot α
  let A (m : ℕ) : Set (Fin (m + 1) → α) := (fun g i ↦ g i) '' W m
  let S (m : ℕ) : Set (ℕ → α) := (fun f (i : Fin (m + 1)) ↦ f i) ⁻¹' A m
  have hS (m : ℕ) (f : ℕ → α) : f ∈ S m ↔ ∃ g ∈ W m, ∀ j ≤ m, f j = g j := by
    change (∃ g ∈ W m, (fun i : Fin (m + 1) ↦ g i) = fun i : Fin (m + 1) ↦ f i) ↔ _
    constructor
    · rintro ⟨g, hg, hgf⟩
      exact ⟨g, hg, fun j hj ↦ (congrFun hgf ⟨j, Nat.lt_succ_of_le hj⟩).symm⟩
    · rintro ⟨g, hg, hgf⟩
      exact ⟨g, hg, funext fun i ↦ (hgf i (Nat.le_of_lt_succ i.2)).symm⟩
  have hclosed (m : ℕ) : IsClosed (S m) :=
    (isClosed_discrete (A m)).preimage (continuous_pi fun i ↦ continuous_apply i.val)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun m f hf ↦ by
      obtain ⟨g, hg, he⟩ := (hS (m + 1) f).1 hf
      exact (hS m f).2 ⟨g, hW (Nat.le_succ _) hg, fun j hj ↦ he j (hj.trans (Nat.le_succ _))⟩)
    (fun m ↦ by
      obtain ⟨g, hg⟩ := hne m
      exact ⟨g, (hS m g).2 ⟨g, hg, fun _ _ ↦ rfl⟩⟩)
    (hclosed 0).isCompact hclosed
  exact ⟨f, fun m ↦ (hS m f).1 (mem_iInter.1 hf m)⟩

/-- The substrings of a word over a finite alphabet supply all prefixes of an infinite
word in which every occurring colour has bounded forward gaps. -/
theorem exists_word_with_prefixes_and_bounded_color_gaps {α β : Type*} [Finite α] [Finite β]
    (w : ℕ → α) (color : α → β) :
    ∃ f : ℕ → α, (∀ m, ∃ s : ℕ, ∀ j ≤ m, f j = w (s + j)) ∧
      ∀ b ∈ range (color ∘ f), ∃ B : ℕ, ∀ t, ∃ j ≤ B, color (f (t + j)) = b := by
  classical
  let P (S : Set β) : Prop := ∀ m : ℕ, ∃ s : ℕ, ∀ j ≤ m, color (w (s + j)) ∈ S
  obtain ⟨S, hS⟩ := (Set.toFinite {S | P S}).exists_minimal
    ⟨univ, fun m ↦ ⟨0, fun j _ ↦ mem_univ _⟩⟩
  let W (m : ℕ) : Set (ℕ → α) :=
    {f | ∃ s : ℕ, (∀ j ≤ m, color (w (s + j)) ∈ S) ∧ f = fun j ↦ w (s + j)}
  have hw (m : ℕ) : (W m).Nonempty := by
    obtain ⟨s, hs⟩ := hS.1 m
    exact ⟨fun j ↦ w (s + j), s, hs, rfl⟩
  obtain ⟨f, hf⟩ := exists_word_with_prefixes W (fun m k hmk f hf ↦ by
    obtain ⟨s, hs, rfl⟩ := hf
    exact ⟨s, fun j hj ↦ hs j (hj.trans hmk), rfl⟩) hw
  have hprefix (m : ℕ) : ∃ s : ℕ, (∀ j ≤ m, color (w (s + j)) ∈ S) ∧
      ∀ j ≤ m, f j = w (s + j) := by
    obtain ⟨g, ⟨s, hs, rfl⟩, he⟩ := hf m
    exact ⟨s, hs, he⟩
  refine ⟨f, fun m ↦ (hprefix m).imp fun _ h ↦ h.2, ?_⟩
  rintro b ⟨i, rfl⟩
  have hb : color (f i) ∈ S := by
    obtain ⟨s, hs, he⟩ := hprefix i
    rw [he i le_rfl]
    exact hs i le_rfl
  have hremove : ¬ P (S \ {color (f i)}) := fun h ↦
    (hS.2 (y := S \ {color (f i)}) h sdiff_subset hb).2 rfl
  unfold P at hremove
  push Not at hremove
  obtain ⟨B, hB⟩ := hremove
  refine ⟨B, fun t ↦ ?_⟩
  obtain ⟨s, hs, he⟩ := hprefix (t + B)
  obtain ⟨j, hj, hnot⟩ := hB (s + t)
  have hj' : t + j ≤ t + B := Nat.add_le_add_left hj t
  have hmem := hs (t + j) hj'
  refine ⟨j, hj, ?_⟩
  rw [he (t + j) hj']
  simpa [mem_sdiff, hmem, Nat.add_assoc] using hnot

end TDCSG

end
