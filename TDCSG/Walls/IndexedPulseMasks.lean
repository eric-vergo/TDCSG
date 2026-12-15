/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.IndexedPulseGap

/-!
# Candidate-specific susceptible ticks
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration

/-- Substitutions still needed when the ticks in `A` carry no guarantee. -/
def cost (L : ℕ) (A : Finset ℕ) (x z : ℕ → Bool) : ℕ :=
  #{i ∈ range L | i ∉ A ∧ x i ≠ z i}

/-- Both explanations can produce the same record, with independent masks and budgets. -/
def Possible (L t u : ℕ) (A B : Finset ℕ) (x y : ℕ → Bool) : Prop :=
  ∃ z : ℕ → Bool, cost L A x z ≤ t ∧ cost L B y z ≤ u

/-- Positions of changes, retaining the original clock. -/
def changes (L : ℕ) (x y : ℕ → Bool) : Finset ℕ :=
  {i ∈ range L | x i ≠ y i}

variable {P L t u : ℕ} {A B : Finset ℕ} {x y z x' y' : ℕ → Bool}

/-- Exactly the disagreements outside the union require a substitution on one side. -/
theorem possible_iff :
    Possible L t u A B x y ↔ #(changes L x y \ (A ∪ B)) ≤ t + u := by
  let S := changes L x y \ (A ∪ B)
  constructor
  · rintro ⟨z, hx, hy⟩
    have hs : S ⊆ {i ∈ range L | i ∉ A ∧ x i ≠ z i} ∪
        {i ∈ range L | i ∉ B ∧ y i ≠ z i} := by
      intro i
      simp [S, changes]
      grind
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hx hy))
  intro h
  change #S ≤ t + u at h
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (min_le_right t #S)
  refine ⟨fun i ↦ if i ∈ A ∨ i ∈ C then y i else x i, ?_, ?_⟩
  · exact (card_le_card (t := C) (by intro i; simp; grind)).trans (by omega)
  apply le_trans (b := #(S \ C)) (card_le_card ?_) (by rw [card_sdiff_of_subset hC]; omega)
  intro i
  simp [S, changes]
  grind

/-- Equivalently the adversary first fills the susceptible ticks and then substitutes. -/
theorem cost_iff :
    cost L A x z ≤ t ↔ ∃ x', changes L x x' ⊆ A ∧ errors L x' z ≤ t := by
  constructor
  · intro h
    refine ⟨fun i ↦ if i ∈ A then z i else x i, ?_, le_trans (card_le_card ?_) h⟩
    · intro i
      simp [changes]
      grind
    intro i
    simp
  rintro ⟨x', hx, he⟩
  apply le_trans (card_le_card ?_) he
  intro i
  simp [changes, Finset.subset_iff] at hx
  simp
  grind

/-- For actual binary changes, a simultaneous flip leaves disagreement unchanged. -/
theorem changes_eq :
    changes L x' y' = symmDiff (changes L x y)
      (symmDiff (changes L x x') (changes L y y')) := by
  ext i
  by_cases hi : i < L
  · simp only [mem_symmDiff, changes, mem_filter, mem_range, hi, true_and]
    cases x i <;> cases x' i <;> cases y i <;> cases y' i <;> decide
  simp [mem_symmDiff, changes, hi]

/-- A risk bound suffices for uniqueness without counting a common bad tick twice. -/
theorem unique (hx : changes L x x' ⊆ A) (hy : changes L y y' ⊆ B)
    (h : t + u < #(changes L x y \ (A ∪ B)))
    (hx' : errors L x' z ≤ t) (hy' : errors L y' z ≤ u) : False :=
  h.not_ge (possible_iff.mp ⟨z, cost_iff.mpr ⟨_, hx, hx'⟩, cost_iff.mpr ⟨_, hy, hy'⟩⟩)

/-- Local tick labels of a global susceptibility pattern in the window starting at `a`. -/
def mask (L a : ℕ) (f : ℕ → Bool) : Finset ℕ := {i ∈ range L | f (a + i)}

/-- Only the visible disagreement pattern needs to be periodic. -/
theorem masked_gap_iff {f g : ℕ → Bool} (hP : 0 < P)
    (hp : ∀ i, ((!f (P + i) && !g (P + i)) && (x (P + i) != y (P + i))) =
      ((!f i && !g i) && (x i != y i))) :
    Valid (ticks (fun i ↦ ((!f i && !g i) && (x i != y i))) P) P (t + u + 1) L ↔
      ∀ a, ¬Possible L t u (mask L a f) (mask L a g) (fun i ↦ x (a + i))
        (fun i ↦ y (a + i)) := by
  rw [valid_iff hP hp]
  apply forall_congr'
  intro a
  rw [possible_iff, not_le]
  unfold count
  apply iff_of_eq
  congr 2
  ext i
  simp [changes, mask]
  grind

end TDCSG.Walls.IndexedPulse
