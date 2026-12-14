/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Moments

/-!
# Growth of locally finite orbits under two radial twists

We derive a quartic bound on the summed squared deficits, a quadratic bound
on point-centre pairs in balls and a linear bound on pairs in unit shells.
-/

@[expose] public section

open Finset

namespace TDCSG.Smoothing.FiniteOnBalls

noncomputable section

variable {S : Set ℂ} (h : FiniteOnBalls S) {f g : ℝ → ℝ} {R C : ℝ}

theorem pairCount_nonneg (R : ℝ) : 0 ≤ h.pairCount R := by
  unfold pairCount
  positivity

private theorem cut_deficit_step (c : ℂ) (hR : 1 ≤ R) :
    (∑ z ∈ h.cut c R, (R ^ 2 - ‖z - c‖ ^ 2)) -
      (∑ z ∈ h.cut c (R - 1), ((R - 1) ^ 2 - ‖z - c‖ ^ 2)) ≤
      (2 * R - 1) * (h.cut c R).card := by
  have hle : (∑ z ∈ h.cut c R, ((R - 1) ^ 2 - ‖z - c‖ ^ 2)) ≤
      ∑ z ∈ h.cut c (R - 1), ((R - 1) ^ 2 - ‖z - c‖ ^ 2) := by
    refine sum_le_sum_of_subset_of_nonpos (h.cut_mono c (by linarith)) ?_
    intro z hz hn
    rw [mem_cut] at hz hn
    have ht : R - 1 < ‖z - c‖ := lt_of_not_ge fun h' ↦ hn ⟨hz.1, h'⟩
    exact sub_nonpos.mpr ((sq_le_sq₀ (by linarith) (norm_nonneg _)).mpr ht.le)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hle ⊢
  linarith

/-- Every old pair gains exactly `2R - 1`; a new pair gains at most that much. -/
theorem deficit_step (hR : 1 ≤ R) :
    h.deficit R - h.deficit (R - 1) ≤ (2 * R - 1) * h.pairCount R := by
  unfold deficit pairCount
  rw [mul_add, add_sub_add_comm]
  exact add_le_add (h.cut_deficit_step 0 hR) (h.cut_deficit_step 1 hR)

private theorem recurrence (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g)
    (hR : 7 ≤ R) :
    (R - 6) * h.deficit R ≤ (R - 2) * h.deficit (R - 1) := by
  have hlo := (h.deficit_bounds hs hf hg (by linarith : 1 ≤ R)).1
  have hstep := h.deficit_step (by linarith : 1 ≤ R)
  have hpos : 0 < R * (R - 1) := mul_pos (by linarith) (by linarith)
  have hrec : (R ^ 2 - 5 * R + 2) * h.deficit R ≤ R * (R - 1) * h.deficit (R - 1) := by
    linarith only [mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ 2 * R - 1),
      mul_le_mul_of_nonneg_left hstep hpos.le]
  have hm : 0 ≤ h.deficit R := by
    linarith only [hlo, mul_nonneg hpos.le (h.pairCount_nonneg R)]
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  linarith only [mul_le_mul_of_nonneg_left hrec (by linarith : 0 ≤ R - 2),
    mul_nonneg (by linarith : 0 ≤ 6 * R - 4) hm]

/-- A shifted fourth power majorizes the discrete recurrence. -/
theorem deficit_le_quartic (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g)
    (hC : 0 < C) (hbase : h.deficit 6 ≤ C) {j : ℕ} (hj : 6 ≤ j) :
    h.deficit j ≤ C * (j - 5 : ℝ) ^ 4 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num; exact hbase
  | succ j hj ih =>
    push_cast
    have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
    have hrec := h.recurrence hs hf hg (by linarith : 7 ≤ (j : ℝ) + 1)
    rw [add_sub_cancel_right] at hrec
    have hpoly (x : ℝ) (hx : 0 ≤ x) : (x + 4) * x ^ 3 ≤ (x + 1) ^ 4 := by
      linarith only [sq_nonneg x, hx]
    have hx : 0 < (j : ℝ) - 5 := by linarith
    apply (mul_le_mul_iff_of_pos_left (show 0 < (j : ℝ) + 1 - 6 by linarith)).mp
    refine hrec.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (hpoly _ hx.le) (mul_pos hC hx).le]

private theorem count_bound (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g)
    (hC : 0 < C) (hbase : h.deficit 6 ≤ C) {j : ℕ} (hj : 6 ≤ j) :
    h.pairCount j ≤ 4 * C * (j : ℝ) ^ 2 := by
  have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
  have hlo := (h.deficit_bounds hs hf hg (by linarith : 1 ≤ (j : ℝ))).1
  have hm : h.deficit j ≤ C * (j : ℝ) ^ 4 :=
    (h.deficit_le_quartic hs hf hg hC hbase hj).trans (by gcongr <;> linarith)
  have hp : (0 : ℝ) < j := by linarith
  apply (mul_le_mul_iff_of_pos_left (pow_pos hp 2)).mp
  linarith only [hlo, hm,
    mul_nonneg (mul_nonneg hp.le (by linarith : 0 ≤ (j : ℝ) - 2)) (h.pairCount_nonneg j)]

/-- Ball and unit shell bounds, in the normalized metric. -/
theorem pairCount_growth (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 6 ≤ j →
      h.pairCount j ≤ K * (j : ℝ) ^ 2 ∧
      h.pairCount j - h.pairCount (j - 1 : ℝ) ≤ K * j := by
  let C := |h.deficit 6| + 1
  have hC : 0 < C := by unfold C; positivity
  have hbase : h.deficit 6 ≤ C := by unfold C; linarith [le_abs_self (h.deficit 6)]
  refine ⟨32 * C, by positivity, fun j hj ↦ ?_⟩
  have hc := h.count_bound hs hf hg hC hbase hj
  have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0 : ℝ) < j := by linarith
  refine ⟨hc.trans (by gcongr; linarith), ?_⟩
  have hlo := (h.deficit_bounds hs hf hg (by linarith : 1 ≤ (j : ℝ))).1
  have hhi := (h.deficit_bounds hs hf hg (by linarith : 1 ≤ (j : ℝ) - 1)).2
  have hstep := h.deficit_step (by linarith : 1 ≤ (j : ℝ))
  apply (mul_le_mul_iff_of_pos_left (mul_pos hp (by linarith : 0 < (j : ℝ) - 1))).mp
  linarith only [hlo, hhi, hstep, mul_le_mul_of_nonneg_left hc hp.le,
    h.pairCount_nonneg j,
    mul_nonneg (mul_nonneg hC.le (sq_nonneg (j : ℝ))) (by linarith : 0 ≤ (j : ℝ) - 2)]

end

end TDCSG.Smoothing.FiniteOnBalls
