/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MinorEnergy

/-!
# Maximal nonsingular minors

Pick independent spanning rows, then independent spanning columns of the restriction.
-/

@[expose] public section

open Matrix Module

namespace TDCSG.Tensor

variable {X Y : Type*} [Finite X] [Fintype Y]

private theorem pick_rows (M : Matrix X Y ℝ) :
    ∃ r : Fin M.rank ↪ X, LinearIndependent ℝ (M.row ∘ r) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨I, a, ha, hspan, hi⟩ := exists_linearIndependent' ℝ M.row
  let := Fintype.ofInjective a ha
  have hc : Fintype.card I = M.rank := by
    rw [rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨a ∘ e, ha.comp e.injective⟩, hi.comp e e.injective⟩

/-- The rank is attained by a nonvanishing minor. -/
theorem exists_full_minor (M : Matrix X Y ℝ) :
    ∃ (r : Fin M.rank ↪ X) (c : Fin M.rank ↪ Y), (M.submatrix r c).det ≠ 0 := by
  let := Fintype.ofFinite X
  obtain ⟨r, hr⟩ := pick_rows M
  let N := M.submatrix r id
  have hN : LinearIndependent ℝ N.row := hr
  have he : Nᵀ.rank = M.rank := by rw [rank_transpose, hN.rank_matrix, Fintype.card_fin]
  have hp := pick_rows Nᵀ
  rw [he] at hp
  obtain ⟨c, hc⟩ := hp
  refine ⟨r, c, ?_⟩
  have h : LinearIndependent ℝ (M.submatrix r c).col := hc
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp h)).ne_zero

end TDCSG.Tensor
