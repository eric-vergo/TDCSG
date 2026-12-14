/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarProjection

/-!
# Simultaneous rank estimates for a sum of complex tensors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar

open Finset

noncomputable section

variable {F J C : Type*} [Fintype F] {D : F → Type*} [∀ x, Fintype (D x)]
    {Y : (∀ x, D x) → ℂ}

/-- Charge each summand on any one assigned cut. No bound on summand norms is needed. -/
theorem assigned (T : J → (∀ x, D x) → ℂ) (s : Finset J) {S : J → Set F} {b : J → ℝ}
    (hs : Compatible S) (hb : ∀ j, 0 ≤ b j) (h : ∀ j, Marginal Y (S j) (b j)) :
    AssignedBound Y T S b s := by
  classical
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp [AssignedBound]
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun j ↦ (S j).ncard) hn
    obtain ⟨M, hm⟩ := (h i).discard (T i) (∑ j ∈ s.erase i, T j)
    let R := act (S i) M
    have hr (j : J) (hj : j ∈ s.erase i) :
        (flatten (R (T j)) (S j)).rank * b j ≤ (flatten (T j) (S j)).rank * b j := by
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rank_act_le _ _ ?_)) (hb j)
      rcases hs i j with hsub | hsub | hd
      · exact Or.inl hsub
      · exact Or.inl (of_not_not fun hn ↦
          (hmin j (mem_of_mem_erase hj)).not_gt (Set.ncard_lt_ncard ⟨hsub, hn⟩))
      · exact Or.inr fun _ hx hy ↦ Set.disjoint_left.mp hd hx hy
    have hl := ih _ (erase_ssubset hi) (fun j ↦ R (T j))
    unfold AssignedBound at hl ⊢
    rw [← s.sum_erase_add T hi, ← s.sum_erase_add (fun j ↦
      (flatten (T j) (S j)).rank * b j) hi, add_comm (∑ j ∈ s.erase i, (_ : ℝ)),
      ← add_assoc]
    rw [map_sum] at hm
    exact hl.trans (add_le_add hm (sum_le_sum hr))

variable [Fintype J]

open Classical in
/-- For a target flat on every measured cut, a single summand pays on all cuts. -/
theorem recovery [Nonempty J] (T : J → (∀ x, D x) → ℂ) {S : C → Set F} {ρ : ℝ}
    (hs : Compatible S) (hy : 0 < mass Y)
    (hr : ∀ c, 0 < (flatten Y (S c)).rank)
    (h : ∀ c, Marginal Y (S c) (mass Y / (flatten Y (S c)).rank))
    (he : mass (Y - ∑ j, T j) ≤ (1 - ρ) * mass Y) :
    Recovery Y T S ρ := by
  unfold Recovery
  by_contra! hn
  choose c hc using hn
  have hm : 0 < (Fintype.card J : ℝ) := by positivity
  have hb (j : J) : 0 < ((flatten Y (S (c j))).rank : ℝ) := Nat.cast_pos.mpr (hr _)
  have ht := assigned T univ (S := fun j ↦ S (c j))
    (fun i j ↦ hs (c i) (c j)) (fun j ↦ (div_pos hy (hb j)).le) (fun j ↦ h (c j))
  unfold AssignedBound at ht
  have hp (j : J) (_ : j ∈ univ) :
      (flatten (T j) (S (c j))).rank * (mass Y / (flatten Y (S (c j))).rank) <
        ρ * mass Y / Fintype.card J := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (hb j) hm]
    convert! mul_lt_mul_of_pos_right (hc j) hy using 1 <;> ring
  have hsum := Finset.sum_lt_sum_of_nonempty univ_nonempty hp
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne'] at hsum
  exact (ht.trans_lt (add_lt_add_of_le_of_lt he hsum)).ne (by ring)

end

end TDCSG.Tensor.Laminar
