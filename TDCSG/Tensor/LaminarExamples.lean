/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Laminar

/-!
# Simultaneous recovery at three sites and a crossing control
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Examples

noncomputable section

def label (_ : Fin 3) : Unit := ()
def alphabet (_ : Unit) := Fin 11
instance (i : Unit) : Fintype (alphabet i) := inferInstanceAs (Fintype (Fin 11))
instance (i : Unit) : Nonempty (alphabet i) := inferInstanceAs (Nonempty (Fin 11))

def target := shared ℂ label alphabet

open Classical in
/-- With two terms and relative error at most one half, one term has all three ranks ≥ 5. -/
theorem three_ranks (T : Fin 2 → (∀ x, alphabet (label x)) → ℂ)
    (he : mass (target - ∑ j, T j) ≤ (1 / 2 : ℝ) ^ 2 * mass target) :
    ∃ j, ∀ i : Fin 3, 5 ≤ (flatten (T j) {i}).rank := by
  obtain ⟨j, hj⟩ := recovery_shared label alphabet T compatible_singleton he
  refine ⟨j, fun i ↦ ?_⟩
  have hi : Split label {i} () := by
    refine ⟨⟨i, rfl, rfl⟩, ?_⟩
    obtain ⟨k, hk⟩ := exists_ne i
    exact ⟨k, hk, rfl⟩
  let : Unique {u // Split label {i} u} :=
    { default := ⟨(), hi⟩, uniq := fun _ ↦ Subsingleton.elim .. }
  have ha : Fintype.card (alphabet ()) = 11 := Fintype.card_fin _
  specialize hj i
  rw [rank_shared, Fintype.prod_unique, ha,
    Fintype.card_fin] at hj
  norm_num at hj
  have hl (n : ℕ) (h : 33 / 4 ≤ 2 * (n : ℝ)) : 5 ≤ n := by
    by_contra! hn
    have h4 : (n : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hn
    linarith
  convert! hl _ hj using 2

example (z : Fin 3 → ℂ) (T : Fin 2 → (∀ x, alphabet (label x)) → ℂ)
    (ht : ∀ j, Restricts id target id (T j))
    (he : mass (target - ∑ j, T j) ≤ 0 ^ 2 * mass target) :
    PriceBound id label alphabet (fun i ↦ {i}) (arm z) (fun _ : Fin 2 ↦ id)
      (fun _ ↦ label) (fun _ ↦ alphabet) 0 := by
  exact price_bound_three label alphabet (fun _ ↦ label) (fun _ ↦ alphabet) z id
    (fun _ ↦ id) T (by norm_num) ht he

theorem crossing : ¬ Compatible (fun i : Bool ↦ if i then ({0,1} : Set (Fin 4)) else {1,2}) := by
  intro h
  rcases h true false with a | a | a
  · have := a (show (0 : Fin 4) ∈ (if true then ({0,1} : Set (Fin 4)) else {1,2}) by simp)
    simp at this
  · have := a (show (2 : Fin 4) ∈ (if false then ({0,1} : Set (Fin 4)) else {1,2}) by simp)
    simp at this
  · exact Set.disjoint_left.mp a (show (1 : Fin 4) ∈
      (if true then ({0,1} : Set (Fin 4)) else {1,2}) by simp) (by simp)

end

end TDCSG.Tensor.Laminar.Examples
