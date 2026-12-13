/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MinorEnergy
import Mathlib.Tactic.FieldSimp

/-!
# Divisibility of perturbed determinants

Expand the determinant one row at a time. In any nonvanishing term the rows
taken from the low-rank matrix are independent, so clearing one denominator
per rank suffices.
-/

@[expose] public section

open Matrix Finset

namespace TDCSG.Tensor

variable {K : Type*} [Fintype K] [DecidableEq K]
  {Z G : Matrix K K ℝ} {b q : ℕ}

private theorem rows_le_rank (s : Finset K)
    (h : detRowAlternating (s.piecewise Z.row G.row) ≠ 0) :
    s.card ≤ Z.rank := by
  let M : Matrix K K ℝ := Matrix.of (s.piecewise Z.row G.row)
  have hi : LinearIndependent ℝ M.row := by
    by_contra hn
    exact h (det_eq_zero_of_not_linearIndependent_rows hn)
  have hs : LinearIndependent ℝ (Z.submatrix (Subtype.val : s → K) id).row := by
    convert hi.comp (Subtype.val : s → K) Subtype.val_injective using 1
    ext i j
    simp [M, Finset.piecewise]
  simpa [hs.rank_matrix] using Z.rank_submatrix_le (Subtype.val : s → K) id

private theorem grid_term (s : Finset K) (hZ : OnGrid ((2 ^ b)⁻¹) Z) (hG : OnGrid (2 ^ q) G) :
    ∃ z : ℤ, ((2 : ℝ) ^ (q + b)) ^ Z.rank * detRowAlternating (s.piecewise Z.row G.row) =
        ((2 : ℝ) ^ q) ^ Fintype.card K * z := by
  by_cases hd : detRowAlternating (s.piecewise Z.row G.row) = 0
  · exact ⟨0, by simp [hd]⟩
  have hs := rows_le_rank s hd
  choose U hU using hZ
  choose V hV using hG
  let M : Matrix K K ℤ := Matrix.of (s.piecewise U V)
  let c : K → ℝ := fun i ↦ 2 ^ q * if i ∈ s then ((2 : ℝ) ^ (q + b))⁻¹ else 1
  have hm : s.piecewise Z.row G.row =
      fun i ↦ c i • (M.map (fun x ↦ (x : ℝ))) i := by
    ext i j
    by_cases hi : i ∈ s
    · simp [c, M, Finset.piecewise, hi, hU, pow_add]
      field_simp
      simp
    · simp [c, M, Finset.piecewise, hi, hV]
  have hc : ∏ i, c i = ((2 : ℝ) ^ q) ^ Fintype.card K * (((2 : ℝ) ^ (q + b)) ^ s.card)⁻¹ := by
    unfold c
    rw [prod_mul_distrib, Fintype.prod_ite_mem s (fun _ ↦ ((2 : ℝ) ^ (q + b))⁻¹)]
    simp
  refine ⟨((2 : ℤ) ^ (q + b)) ^ (Z.rank - s.card) * M.det, ?_⟩
  rw [hm, detRowAlternating.map_smul_univ c (M.map (fun x ↦ (x : ℝ))),
     hc, smul_eq_mul, Int.cast_mul, Int.cast_det]
  push_cast
  rw [pow_sub₀ _ (by positivity) hs]
  unfold Matrix.det
  field_simp

/-- A nonzero minor cannot be too small, regardless of the rank of the divisible error. -/
theorem det_grid_lower (hZ : OnGrid ((2 ^ b)⁻¹) Z) (hG : OnGrid (2 ^ q) G)
    (hd : (Z + G).det ≠ 0) :
    ((2 : ℝ) ^ q) ^ Fintype.card K ≤ ((2 : ℝ) ^ (q + b)) ^ Z.rank * |(Z + G).det| := by
  choose z hz using fun s ↦ grid_term s hZ hG
  have he : ((2 : ℝ) ^ (q + b)) ^ Z.rank * (Z + G).det =
      ((2 : ℝ) ^ q) ^ Fintype.card K * (↑(∑ s, z s) : ℝ) := by
    change _ * detRowAlternating (Z.row + G.row) = _
    rw [detRowAlternating.map_add_univ, mul_sum, Int.cast_sum, mul_sum]
    exact sum_congr rfl fun s _ ↦ hz s
  have hn : ∑ s, z s ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, mul_zero] at he
    exact (mul_ne_zero (by positivity) hd) he
  have hi : (1 : ℝ) ≤ |(↑(∑ s, z s) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have ha := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < ((2 : ℝ) ^ q) ^ Fintype.card K by positivity),
    abs_of_pos (show 0 < ((2 : ℝ) ^ (q + b)) ^ Z.rank by positivity)] at ha
  rw [ha]
  exact le_mul_of_one_le_right (by positivity) hi

end TDCSG.Tensor
