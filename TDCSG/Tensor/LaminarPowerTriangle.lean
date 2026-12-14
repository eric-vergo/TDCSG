/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two errors on three independent wires forming a triangle

A two-term approximation must retain rank on all three vertex cuts
in one term, even though every site cut leaves an internal wire.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open Classical in
private theorem width_const {F K : Type*} [Fintype K] (p : F → K)
    (n : ℕ) (U : Set F) :
    width p (fun _ ↦ Fin n) U = n ^ Fintype.card {j // Split p U j} := by
  unfold width Crossing
  rw [Fintype.card_fun, Fintype.card_fin]

private theorem rank_bound {X Y : Type*} (M : Matrix X Y ℂ) (a b : Fintype Y)
    (h : (256 : ℝ) ≤ 2 * (@Matrix.rank X Y ℂ a _ M : ℝ)) :
    128 ≤ @Matrix.rank X Y ℂ b _ M := by
  rw [Subsingleton.elim a b] at h
  exact_mod_cast (show (128 : ℝ) ≤ (@Matrix.rank X Y ℂ b _ M : ℝ) by linarith)

namespace Triangle

/-- Each edge has one occurrence at each endpoint. -/
abbrev Port := Fin 3 × Bool

/-- Edge label of the port. -/
def edge : Port → Fin 3 := Prod.fst

/-- The two endpoints are consecutive residues. -/
def site (x : Port) : Fin 3 := if x.2 then x.1 + 1 else x.1

/-- Pull back the singleton site cut to the six ports. -/
def cut (i : Fin 3) := site ⁻¹' ({i} : Set (Fin 3))

/-- All three labels have the same alphabet. -/
abbrev alphabet (_ : Fin 3) := Fin (2 ^ 28)

/-- The unnormalized shared tensor of the three wires. -/
def target := shared ℂ edge alphabet

private theorem split_iff (U : Set (Fin 3)) (j : Fin 3) :
    Split edge (site ⁻¹' U) j ↔ (j ∈ U ∨ j + 1 ∈ U) ∧ (j ∉ U ∨ j + 1 ∉ U) := by
  simp [Split, Set.mem_image, edge, site, Prod.exists, Bool.exists_bool]

/-- No site cut splits every edge. -/
theorem no_split (U : Set (Fin 3)) : ¬∀ j, Split edge (site ⁻¹' U) j := by
  intro h
  have h₀ := (split_iff U 0).mp (h 0)
  have h₁ := (split_iff U 1).mp (h 1)
  have h₂ := (split_iff U 2).mp (h 2)
  norm_num [show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide] at *
  tauto

theorem compatible : Compatible cut := by
  intro a b
  by_cases h : a = b
  · exact Or.inl (h ▸ Set.Subset.rfl)
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr fun _ ha hb ↦
      h ((show _ = a from ha).symm.trans hb)))

open Classical in
theorem width_cut (i : Fin 3) : width edge alphabet (cut i) = 2 ^ 56 := by
  have h : Fintype.card {j // Split edge (cut i) j} = 2 := by
    let f := fun j : Fin 3 ↦ (j = i ∨ j + 1 = i) ∧ (j ≠ i ∨ j + 1 ≠ i)
    have he : #{j | f j} = 2 := by unfold f; fin_cases i <;> decide
    rw [Fintype.card_subtype]
    convert he using 1
    exact congrArg Finset.card (filter_congr fun j _ ↦ split_iff {i} j)
  rw [width_const edge (2 ^ 28), h]
  norm_num

open Classical in
theorem mass_target : mass target = 2 ^ 84 := by
  rw [target, mass_shared edge alphabet ∅]
  have he : Set.range edge = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ ⟨(j, false), rfl⟩
  let _ : IsEmpty {i // Split edge ∅ i} := ⟨fun i ↦ by simpa using i.property.1⟩
  simp [Internal, Crossing, alphabet, he]
  norm_num

set_option exponentiation.threshold 900 in
open Classical in
/-- Two arbitrary summands with mesh `2⁻¹⁰⁰` for the sum and modulus `2^882` for `G`. -/
theorem simultaneous (T : Fin 2 → (∀ x, alphabet (edge x)) → ℂ)
    (G E : (∀ x, alphabet (edge x)) → ℂ)
    (he : target = ∑ j, T j + G + E) (hz : Grid ((2 : ℂ) ^ 100)⁻¹ (∑ j, T j))
    (hg : Grid (2 ^ 882) G) (hm : 256 ^ 2 * mass E ≤ mass target) :
    ∃ j, ∀ i, 128 ≤ (flatten (T j) (cut i)).rank := by
  have hq : Large 100 882 (Fintype.card (Fin 3)) (2 ^ 112) (mass target) := by
    rw [mass_target]
    norm_num [Large]
  obtain ⟨j, hj⟩ := recovery edge alphabet T compatible (l := 2 ^ 112) (by positivity)
    (fun i ↦ by rw [width_cut]; norm_num) hq G E he hz hg hm
  refine ⟨j, fun i ↦ ?_⟩
  specialize hj i
  rw [← width_eq_rank edge alphabet (cut i), width_cut] at hj
  norm_num at hj
  exact rank_bound _ _ _ hj

end Triangle

end

end TDCSG.Tensor.Laminar.Power
