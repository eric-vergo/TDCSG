/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostCensus
public import TDCSG.Physics.LiftCostGraph

/-!
# Single-word coverage of all lifts

A union of proper affine subspaces might cover a binary space. On this
register whenever all lifts are shortest a single word already suffices,
using only full-turn edits within its blocks.
-/

@[expose] public section

open TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

/-- Positional words use 4 for the right half-turn, 1 to 3 for left exponents. -/
def readWord (l : List ℕ) : Word := l.map fun k ↦ if k = 4 then (true, 1) else (false, (k : ℤ))

/-- One positional geodesic admitting all full-turn corrections for each rich row. -/
def fullWord (j : Fin 24) : Word := readWord (![
    [4, 3, 4, 1, 4, 1, 4], [4, 1, 4, 3, 4, 1, 4], [4, 3, 4, 3, 4, 1, 4], [4, 1, 4, 1, 4, 3, 4],
    [4, 3, 4, 1, 4, 3, 4], [4, 1, 4, 3, 4, 3, 4],
    [4, 1, 4, 3, 4, 1, 4, 1], [4, 3, 4, 1, 4, 3, 4, 1],
    [4, 1, 4, 3, 4, 1, 4, 2], [4, 3, 4, 1, 4, 3, 4, 2],
    [4, 1, 4, 3, 4, 1, 4, 3], [4, 3, 4, 1, 4, 3, 4, 3],
    [1, 4, 1, 4, 3, 4, 1, 4], [3, 4, 1, 4, 3, 4, 1, 4],
    [1, 4, 3, 4, 1, 4, 3, 4], [3, 4, 3, 4, 1, 4, 3, 4],
    [1, 4, 1, 4, 3, 4, 1, 4, 1], [3, 4, 1, 4, 3, 4, 1, 4, 1],
    [1, 4, 3, 4, 1, 4, 3, 4, 1], [3, 4, 3, 4, 1, 4, 3, 4, 1],
    [4, 3, 4, 1, 4, 3, 4, 1, 4], [4, 1, 4, 3, 4, 1, 4, 3, 4],
    [4, 3, 4, 1, 4, 3, 4, 1, 4, 1], [4, 1, 4, 3, 4, 1, 4, 3, 4, 1]] j)

theorem fullWord_coloring (j : Fin 24) : ∀ c : V, Compatible (fullWord j) c → ∀ i k, c i = c k := by
  intro c hc
  have h : (edges (fullWord j)).all (fun e ↦ c e.1 + c e.2 == ∑ i, c i) :=
    List.all_eq_true.mpr fun e he ↦ beq_iff_eq.mpr (hc e he)
  clear hc
  revert j c h
  decide +kernel

/-- Positional geodesics for one ordered triple. -/
def Shortest (x y z : Site) (w : Word) : Prop :=
  run w 0 = x ∧ run w 1 = y ∧ run w 2 = z ∧ w.length = cost x y z

theorem fullWord_cover (x y z : Site) (h : rich x y z = true) :
    ∃ j, Shortest x y z (fullWord j) := by
  unfold Shortest
  revert x y z h
  decide +kernel

/-- Edit membership in the five-bit coordinates. -/
theorem edited_code_iff (w : Word) (m : Code) :
    (∃ u, Edited u w ∧ code u = m) ↔
      ∃ S, Even S.card ∧ shift (code w) (mask S) = m ∧
        ∀ c : V, Compatible w c → ∑ i ∈ S, c i = 0 := by
  simp only [← coloring_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := relative_difference hu.position
    exact ⟨_, h.even, (relative_iff.mp h).2.2.2.2.symm, u, hu, h⟩
  rintro ⟨S, _, rfl, u, hu, h⟩
  exact ⟨u, hu, (relative_iff.mp h).2.2.2.2⟩

/-- Every code has an even preimage relative to any fixed word. -/
theorem exists_mask (w : Word) (m : Code) :
    ∃ S : Finset Site, Even S.card ∧ shift (code w) (mask S) = m := by
  simp only [Nat.even_iff]
  generalize code w = k
  revert k m
  decide +kernel

/-- An exact test using the inactive pairs of one shortest word. -/
theorem single_word_iff (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (∀ m, Optimal (cost x y z) (Target x y z m)) ↔
    ∃ w, Shortest x y z w ∧ ∀ c : V, Compatible w c → ∀ i j, c i = c j := by
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := fullWord_cover x y z ((all_optimal_iff x y z h).mp ha)
    exact ⟨_, hj, fullWord_coloring j⟩
  rintro ⟨w, ⟨hx, hy, hz, hn⟩, hw⟩ m
  obtain ⟨S, he, hm⟩ := exists_mask w m
  obtain ⟨u, hu, hr⟩ := (full_iff w).mpr hw S he
  refine ⟨⟨u, hu.length.trans hn, (hr.run_eq _).trans hx, (hr.run_eq _).trans hy,
      (hr.run_eq _).trans hz, (relative_iff.mp hr).2.2.2.2.trans hm⟩, ?_⟩
  rintro v ⟨rfl, rfl, rfl, _⟩
  exact cost_le v

end TDCSG.Physics.SharedClock.LiftCost
