/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MinorEnergy

/-!
# Matrices formed of identity blocks

The row and column maps may miss zero rows and zero columns.
-/

@[expose] public section

open Matrix

namespace TDCSG.Tensor

noncomputable section

variable {A B K X Y R : Type*} [Field R]

/-- Disjoint copies of the identity, indexed by internal assignments on the two sides. -/
structure Blocks (T : Matrix X Y R) (row : A × K → X) (col : B × K → Y) : Prop where
  row_inj : Function.Injective row
  col_inj : Function.Injective col
  entry : ∀ a b k, T (row (a, k)) (col (b, k)) = 1
  support : ∀ x y, T x y ≠ 0 → ∃ a b k, row (a, k) = x ∧ col (b, k) = y

variable {T : Matrix X Y R} {row : A × K → X} {col : B × K → Y}

theorem Blocks.minor [DecidableEq K] (h : Blocks T row col) (a : A) (b : B) (i j : K) :
    T (row (a, i)) (col (b, j)) = if i = j then 1 else 0 := by
  split
  next hij => subst j; exact h.entry _ _ _
  next hij =>
    by_contra hn
    obtain ⟨_, _, _, hr, hc⟩ := h.support _ _ hn
    exact hij ((congrArg Prod.snd (h.row_inj hr)).symm.trans (congrArg Prod.snd (h.col_inj hc)))

variable [Fintype K] [Fintype Y]

/-- Exact rank by a factorization and a matching identity minor. -/
theorem Blocks.rank [Nonempty A] [Nonempty B] (h : Blocks T row col) :
    T.rank = Fintype.card K := by
  classical
  let L : Matrix X K R := of fun x k ↦ if ∃ a, row (a, k) = x then 1 else 0
  let M : Matrix K Y R := of fun k y ↦ if ∃ b, col (b, k) = y then 1 else 0
  have he : T = L * M := by
    ext x y
    rw [Matrix.mul_apply]
    by_cases ht : T x y = 0
    · rw [ht]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hr : ∃ a, row (a, k) = x
      · have hc : ¬∃ b, col (b, k) = y := by
          rintro ⟨b, rfl⟩
          obtain ⟨a, rfl⟩ := hr
          exact one_ne_zero ((h.entry a b k).symm.trans ht)
        simp [M, hc]
      · simp [L, hr]
    obtain ⟨a, b, k, rfl, rfl⟩ := h.support x y ht
    rw [Finset.sum_eq_single k, h.entry]
    · simp [L, M, h.row_inj.eq_iff, h.col_inj.eq_iff]
    · intro i _ hi
      simp [L, h.row_inj.eq_iff, hi]
    · simp
  refine le_antisymm (he ▸ (rank_mul_le_left L M).trans L.rank_le_card_width) ?_
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have hm : T.submatrix (fun i ↦ row (a, i)) (fun j ↦ col (b, j)) = 1 := by
    ext i j
    exact (h.minor a b i j).trans Matrix.one_apply.symm
  simpa only [hm, rank_one] using T.rank_submatrix_le (fun i ↦ row (a, i)) (fun j ↦ col (b, j))


theorem Blocks.energy_eq [Fintype A] [Fintype B] [Fintype X] {T : Matrix X Y ℝ}
    (h : Blocks T row col) :
    energy T = (Fintype.card A : ℝ) * Fintype.card B * Fintype.card K := by
  let e : (A × B) × K → X × Y := fun p ↦ (row (p.1.1, p.2), col (p.1.2, p.2))
  have hi : Function.Injective e := by
    rintro ⟨⟨a,b⟩,k⟩ ⟨⟨d,f⟩,j⟩
    simp [e, h.row_inj.eq_iff, h.col_inj.eq_iff]
    tauto
  have he := Fintype.sum_of_injective e hi (fun _ ↦ (1 : ℝ))
    (fun p ↦ (T p.1 p.2)^2) (by
      rintro ⟨x,y⟩ hn
      have hz : T x y = 0 := by
        by_contra ht
        obtain ⟨a,b,k,rfl,rfl⟩ := h.support x y ht
        exact hn ⟨((a,b),k), rfl⟩
      simp [hz]) (by intro p; simp [e, h.entry])
  simpa [Fintype.sum_prod_type, energy, mul_assoc] using he.symm

end

end TDCSG.Tensor
