/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarShared

/-!
# One expensive source among unrelated local restrictions

Each source has its own occurrence set, wiring, alphabets and site maps.
The target and all summands use complex coefficients and ordinary norm error.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar

open Finset Real

noncomputable section

variable {P F I J C : Type*} [Fintype F] [Fintype I] [Fintype C]
    (a : F → P) (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)]
    (S : C → Set P) (w : C → ℝ)

open Classical in
/-- Sum of label costs. A label pays exactly for the edges of its spanning subtree. -/
def price : ℝ :=
  ∑ i, (∑ c, if Split p (a ⁻¹' S c) i then w c else 0) * logb 2 (Fintype.card (L i))

variable [Fintype J] {G K : J → Type*} [∀ j, Fintype (G j)] [∀ j, Fintype (K j)]
    (d : ∀ j, G j → P) (q : ∀ j, G j → K j) (B : ∀ j, K j → Type*)
    [∀ j i, Fintype (B j i)]

/-- A single source has sufficient price, with one logarithmic loss on the whole tree. -/
def PriceBound (ε : ℝ) : Prop :=
  ∃ j, price a p L S w ≤ price (d j) (q j) (B j) S w +
    (∑ c, w c) * logb 2 (Fintype.card J / (1 - ε ^ 2))

variable [∀ i, Nonempty (L i)]

theorem price_eq :
    price a p L S w = ∑ c, w c * logRank (shared ℂ p L) (a ⁻¹' S c) := by
  classical
  unfold price
  simp_rw [logRank_shared, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun i _ ↦ ?_
  split <;> simp

variable {S}

omit [Fintype F] [Fintype C] in
theorem Compatible.preimage (hs : Compatible S) : Compatible (fun c ↦ a ⁻¹' S c) := by
  intro i j
  rcases hs i j with h | h | h
  · exact Or.inl (Set.preimage_mono h)
  · exact Or.inr (Or.inl (Set.preimage_mono h))
  · exact Or.inr (Or.inr (h.preimage a))

/-- The cuts isolating single sites work simultaneously, including at three sites. -/
theorem compatible_singleton : Compatible (fun p : P ↦ ({p} : Set P)) := by
  intro i j
  by_cases h : i = j
  · exact Or.inl (h ▸ Set.Subset.rfl)
  · exact Or.inr (Or.inr (Set.disjoint_singleton.mpr h))

variable [Fintype P] [Nonempty J] [∀ j i, Nonempty (B j i)]

/-- A norm approximation by a sum of arbitrary site restrictions of shared sources. -/
theorem price_bound (T : J → (∀ x, L (p x)) → ℂ) {ε : ℝ} (hε : ε ^ 2 < 1)
    (hs : Compatible S) (hw : ∀ c, 0 ≤ w c)
    (ht : ∀ j, Restricts (d j) (shared ℂ (q j) (B j)) a (T j))
    (he : mass (shared ℂ p L - ∑ j, T j) ≤ ε ^ 2 * mass (shared ℂ p L)) :
    PriceBound a p L S w d q B ε := by
  classical
  obtain ⟨j, hj⟩ := recovery_shared p L T (hs.preimage a) he
  refine ⟨j, ?_⟩
  rw [price_eq, price_eq, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun c _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw c)
  have hp : 0 < 1 - ε ^ 2 := sub_pos.mpr hε
  have hq := (hj c).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((ht j).rank_le (S c))) (Nat.cast_nonneg _))
  unfold logRank
  rw [← logb_mul (by rw [rank_shared]; positivity) (by positivity)]
  refine logb_le_logb_of_le (by norm_num) (by rw [rank_shared]; positivity) ?_
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm, mul_comm _ (Fintype.card J : ℝ)]
  exact hq

section Three

variable (z : Fin 3 → ℂ)

/-- Lengths of a star realizing all three distances, including degenerate triangles. -/
def arm : Fin 3 → ℝ :=
  ![(dist (z 0) (z 1) + dist (z 0) (z 2) - dist (z 1) (z 2)) / 2,
    (dist (z 0) (z 1) + dist (z 1) (z 2) - dist (z 0) (z 2)) / 2,
    (dist (z 0) (z 2) + dist (z 1) (z 2) - dist (z 0) (z 1)) / 2]

theorem arm_nonneg (i : Fin 3) : 0 ≤ arm z i := by
  fin_cases i <;> simp only [arm, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue]
  · exact div_nonneg (sub_nonneg.mpr (dist_triangle_left _ _ _)) (by norm_num)
  · exact div_nonneg (sub_nonneg.mpr (dist_triangle _ _ _)) (by norm_num)
  · exact div_nonneg (sub_nonneg.mpr (dist_triangle_right _ _ _)) (by norm_num)

theorem arm_add :
    arm z 0 + arm z 1 = dist (z 0) (z 1) ∧
    arm z 0 + arm z 2 = dist (z 0) (z 2) ∧
    arm z 1 + arm z 2 = dist (z 1) (z 2) := by
  simp [arm]
  constructor
  · ring
  constructor <;> ring

theorem arm_sum : ∑ i, arm z i =
    (dist (z 0) (z 1) + dist (z 0) (z 2) + dist (z 1) (z 2)) / 2 := by
  rw [Fin.sum_univ_three, ← (arm_add z).1, ← (arm_add z).2.1, ← (arm_add z).2.2]
  ring

/-- For three sites the singleton cuts give the planar price. -/
theorem price_bound_three (a' : F → Fin 3) (d' : ∀ j, G j → Fin 3)
    (T : J → (∀ x, L (p x)) → ℂ) {ε : ℝ} (hε : ε ^ 2 < 1)
    (ht : ∀ j, Restricts (d' j) (shared ℂ (q j) (B j)) a' (T j))
    (he : mass (shared ℂ p L - ∑ j, T j) ≤ ε ^ 2 * mass (shared ℂ p L)) :
    PriceBound a' p L (fun i ↦ {i}) (arm z) d' q B ε :=
  price_bound _ _ _ _ _ _ _ _ hε compatible_singleton (arm_nonneg z) ht he

end Three

end

end TDCSG.Tensor.Laminar
