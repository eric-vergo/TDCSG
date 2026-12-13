/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MinorExistence
public import TDCSG.Tensor.MinorGrid
public import TDCSG.Tensor.MinorKernel
public import TDCSG.Tensor.MinorUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Rank stability of an identity block

Combine divisibility and the geometric mean estimate on the same full minor.
-/

@[expose] public section

open Matrix

namespace TDCSG.Tensor

variable {K : Type*} [Fintype K] [DecidableEq K]
  {Z G E : Matrix K K ℝ} {b q : ℕ}

/-- Restriction preserves the entrywise lattice condition. -/
theorem OnGrid.submatrix {X Y I J : Type*} {T : Matrix X Y ℝ} {d : ℝ}
    (h : OnGrid d T) (r : I → X) (c : J → Y) : OnGrid d (T.submatrix r c) :=
  fun i j ↦ h (r i) (c j)

private theorem compare_minor {δ : ℝ} (hδ : 0 ≤ δ) (h : Z + G + E = 1)
    (hZ : OnGrid ((2 ^ b)⁻¹) Z) (hG : OnGrid (2 ^ q) G)
    (hs : 0 < (Z + G).rank) (he : energy E ≤ δ ^ 2 * (Z + G).rank) :
    ((Z + G).rank : ℝ) * (q - Real.logb 2 (1 + δ)) ≤ Z.rank * (q + b : ℝ) := by
  let B := Z + G
  obtain ⟨r, c, hd⟩ := exists_full_minor B
  let : Nonempty (Fin B.rank) := Fin.pos_iff_nonempty.mp hs
  have hu := det_minor_upper B E h r c hδ (by rw [Fintype.card_fin]; exact he)
  have hl := det_grid_lower (hZ.submatrix r c) (hG.submatrix r c) hd
  rw [Fintype.card_fin] at hu hl
  have hrc : ((2 : ℝ) ^ (q + b)) ^ (Z.submatrix r c).rank ≤
      ((2 : ℝ) ^ (q + b)) ^ Z.rank :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Z.rank_submatrix_le r c)
  have hm := hl.trans (mul_le_mul hrc hu (abs_nonneg _) (by positivity))
  have hh := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hm
  rw [Real.logb_mul (by positivity) (by positivity)] at hh
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, Nat.cast_add] at hh
  change (B.rank : ℝ) * _ ≤ _
  linarith

/-- The quantitative two-error theorem on one identity block. -/
theorem robust_identity {ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (h : (1 : Matrix K K ℝ) = Z + G + E) (hZ : OnGrid ((2 ^ b)⁻¹) Z)
    (hG : OnGrid (2 ^ q) G) (he : energy E ≤ ε ^ 2 * Fintype.card K) :
    retained b q ε * Fintype.card K ≤ (Z.rank : ℝ) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · simp
  have hp : 0 < 1 - ε ^ 2 := by nlinarith
  have hr : (1 - ε ^ 2) * Fintype.card K ≤ ((Z + G).rank : ℝ) := by
    linarith [rank_add_energy (Z + G) E h.symm]
  have hs : 0 < (Z + G).rank := by
    exact (Nat.cast_pos (α := ℝ)).mp ((mul_pos hp (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hr)
  let δ := ε / Real.sqrt (1 - ε ^ 2)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδe : energy E ≤ δ ^ 2 * (Z + G).rank := by
    apply he.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg δ))
    unfold δ
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp
    exact le_rfl
  have hc := compare_minor hδ h.symm hZ hG hs hδe
  unfold retained
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_right_comm]
  change _ * ((q : ℝ) - Real.logb 2 (1 + δ)) ≤ _
  rcases le_total 0 ((q : ℝ) - Real.logb 2 (1 + δ)) with hg | hg
  · exact (mul_le_mul_of_nonneg_right hr hg).trans hc
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg).trans (by positivity)

end TDCSG.Tensor
