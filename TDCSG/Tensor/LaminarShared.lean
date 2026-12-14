/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarEstimate

/-!
# Flat marginals of complex shared tensors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar

open Finset WithLp
open scoped InnerProductSpace

noncomputable section

variable {X Y A B K : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Finite K]

private theorem block_bound {T : Matrix X Y ℂ} {r : A × K → X} {c : B × K → Y}
    (h : Blocks T r c) (v : EuclideanSpace ℂ X) (hv : ‖v‖ = 1) :
    ∑ y, ‖⟪v, toLp 2 (T.col y)⟫_ℂ‖ ^ 2 ≤ (Fintype.card A : ℝ) * Fintype.card B := by
  classical
  let := Fintype.ofFinite K
  have hcol (b : B) (k : K) :
      ⟪v, toLp 2 (T.col (c (b,k)))⟫_ℂ = ∑ a, star (v.ofLp (r (a,k))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    symm
    refine Fintype.sum_of_injective (fun a ↦ r (a,k))
      (fun _ _ he ↦ (Prod.mk.inj (h.row_inj he)).1) _ _ ?_ ?_
    · intro x hx
      have hz : T x (c (b,k)) = 0 := by
        by_contra hn
        obtain ⟨a,d,i,ha,hc⟩ := h.support _ _ hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.col_inj hc)
        exact hx ⟨a, ha⟩
      simp [hz]
    · intro a
      simp [h.entry]
  have he : ∑ z : B × K, ‖∑ a, star (v.ofLp (r (a,z.2)))‖ ^ 2 =
      ∑ y, ‖⟪v, toLp 2 (T.col y)⟫_ℂ‖ ^ 2 := by
    refine Fintype.sum_of_injective c h.col_inj _ _ ?_ ?_
    · intro y hy
      have hz : T.col y = 0 := by
        funext x
        by_contra hn
        obtain ⟨_,b,k,_,hc⟩ := h.support x y hn
        exact hy ⟨(b,k), hc⟩
      simp [hz]
    · rintro ⟨b,k⟩
      rw [hcol]
  have hk (k : K) : ‖∑ a, star (v.ofLp (r (a,k)))‖ ^ 2 ≤
      Fintype.card A * ∑ a, ‖v.ofLp (r (a,k))‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : A ↦ (1 : ℝ))
      (fun a ↦ ‖v.ofLp (r (a,k))‖)
  have hr : ∑ k, ∑ a, ‖v.ofLp (r (a,k))‖ ^ 2 ≤ 1 := by
    rw [sum_comm, ← Fintype.sum_prod_type (fun z : A × K ↦ ‖v.ofLp (r z)‖ ^ 2)]
    rw [← sum_image (f := fun x ↦ ‖v.ofLp x‖ ^ 2) h.row_inj.injOn]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)).trans ?_
    rw [← PiLp.norm_sq_eq_of_L2, hv, one_pow]
  rw [← he, Fintype.sum_prod_type]
  refine (sum_le_sum (fun _ _ ↦ sum_le_sum (fun k _ ↦ hk k))).trans ?_
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hr) (by positivity)

variable {F I : Type*} [Fintype F] (p : F → I) (L : I → Type*)
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

open Classical in
theorem mass_shared [Fintype I] (U : Set F) :
    mass (shared ℂ p L) = (Fintype.card (Internal p L U) : ℝ) * Fintype.card (Internal p L Uᶜ) *
      Fintype.card (Crossing p L U) := by
  rw [← (shared_blocks ℝ p L U).energy_eq, energy_flatten (shared ℝ p L) U]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [shared]
  split <;> simp

variable [Finite I]

open Classical in
/-- Shared labels saturate the flatness bound, including internal labels and zero padding. -/
theorem marginal_shared (U : Set F) :
    Marginal (shared ℂ p L) U (mass (shared ℂ p L) / (flatten (shared ℂ p L) U).rank) := by
  let := Fintype.ofFinite I
  rw [mass_shared p L U, (shared_blocks ℂ p L U).rank, mul_div_cancel_right₀ _ (by positivity)]
  exact block_bound (shared_blocks ℂ p L U)

/-- The approximating tensors may have unrelated rank profiles. -/
theorem recovery_shared {C J : Type*} [Fintype J] [Nonempty J]
    (T : J → (∀ x, L (p x)) → ℂ) {S : C → Set F} {ε : ℝ}
    (hs : Compatible S)
    (he : mass (shared ℂ p L - ∑ j, T j) ≤ ε ^ 2 * mass (shared ℂ p L)) :
    Recovery (shared ℂ p L) T S (1 - ε ^ 2) := by
  classical
  let := Fintype.ofFinite I
  refine recovery T hs ?_ ?_ (fun c ↦ marginal_shared p L (S c)) ?_
  · rw [mass_shared p L ∅]
    positivity
  · intro c
    rw [rank_shared]
    positivity
  · rwa [sub_sub_cancel]

end

end TDCSG.Tensor.Laminar
