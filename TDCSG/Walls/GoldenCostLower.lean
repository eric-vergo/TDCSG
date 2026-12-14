/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenModes
public import TDCSG.CriticalRadius.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A lower bound on the cost of approaching a quarter

The real-axis term of a golden mode with odd Fibonacci value is
antipodal at zero and a quarter. Its phase alone controls the tolerance.
The full sum controls the cost of a signed disk word at every radius.
-/

public section

open Complex
open scoped goldenRatio Real

namespace TDCSG.Five

private theorem letter_defect (n : ℕ) (r : ℝ) (l : Letter) (z : ℂ) :
    ‖goldenMode n (l.perm 5 r z) - goldenMode n z‖ ≤ 20 * π * |ψ| ^ n := by
  have hinv (g : Equiv.Perm ℂ)
      (hg : ∀ x, ‖goldenMode n (g x) - goldenMode n x‖ ≤ 20 * π * |ψ| ^ n) :
      ‖goldenMode n (g⁻¹ z) - goldenMode n z‖ ≤ 20 * π * |ψ| ^ n := by
    rw [norm_sub_rev]
    simpa using hg (g⁻¹ z)
  cases l
  · exact (goldenMode_defect_le n r z).1
  · exact hinv (permA 5 r) fun x ↦ (goldenMode_defect_le n r x).1
  · exact (goldenMode_defect_le n r z).2
  · exact hinv (permB 5 r) fun x ↦ (goldenMode_defect_le n r x).2

/-- Each letter, including an inverse or an idle letter, costs at most one defect. -/
theorem goldenMode_word_defect (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    ‖goldenMode n (applyWord 5 r w z) - goldenMode n z‖ ≤ w.length * (20 * π * |ψ| ^ n) := by
  induction w generalizing z with
  | nil => simp [applyWord]
  | cons l w ih =>
    rw [applyWord, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (goldenMode n (l.perm 5 r z)) _).trans
      (add_le_add (ih _) (letter_defect n r l z))

private theorem odd_fib_three_mul_add_one (k : ℕ) : Odd (Nat.fib (3 * k + 1)) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + Nat.fib (3 * k + 1 + 1), ?_⟩
    rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 2 by omega,
      Nat.fib_add_two (n := 3 * k + 1 + 1),
      show 3 * k + 1 + 1 + 1 = 3 * k + 1 + 2 by omega, Nat.fib_add_two (n := 3 * k + 1)]
    rw [ha]
    ring

private theorem quarter_phase {n : ℕ} (hn : Odd (Nat.fib n)) :
    planeWave (goldenFrequency n) (1 / 4) = -1 := by
  obtain ⟨m, hm⟩ := hn
  have he : 2 * π * I * (((goldenFrequency n : ℂ) * (1 / 4)).re : ℂ) =
      π * I + m * (2 * π * I) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ofReal_re,
      goldenFrequency, hm]
    push_cast
    ring
  rw [planeWave, he, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem real_wave_bound (k : ℝ) (hk : 0 ≤ k) (z : ℂ) :
    ‖planeWave k z - 1‖ ≤ 2 * π * k * ‖z‖ := by
  have he : 2 * π * I * (((k : ℂ) * z).re : ℂ) = I * ((2 * π * k * z.re : ℝ) : ℂ) := by
    rw [mul_re, ofReal_re, ofReal_im]
    push_cast
    ring
  rw [planeWave, he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * k)]
  exact mul_le_mul_of_nonneg_left (abs_re_le_norm z) (by positivity)

/-- At odd Fibonacci values the real-axis wave loses at least one unit of
real part near the target. All four other terms have real part at most one. -/
theorem goldenMode_quarter {n : ℕ} (hn : Odd (Nat.fib n)) {z : ℂ}
    (hz : 4 * π * φ ^ n * dist z (1 / 4) ≤ 1) :
    1 ≤ ‖goldenMode n z - goldenMode n 0‖ := by
  have hf : (Nat.fib n : ℝ) ≤ φ ^ n := by
    rw [← Real.fib_succ_sub_goldenConj_mul_fib]
    exact le_sub_iff_add_le.mpr (by
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg Real.goldenConj_neg.le
        (by positivity))).trans (Nat.cast_le.mpr (Nat.fib_mono (Nat.le_succ n))))
  have hzero : (planeWave (goldenFrequency n) z).re ≤ 0 := by
    have h := real_wave_bound (goldenFrequency n) (by unfold goldenFrequency; positivity)
      (z - 1 / 4)
    have hd : ‖planeWave (goldenFrequency n) z - -1‖ ≤ 1 := by
      calc
        _ = ‖planeWave (goldenFrequency n) (z - 1 / 4) - 1‖ := by
          have he := planeWave_add (goldenFrequency n) (z - 1 / 4) (1 / 4)
          rw [sub_add_cancel, quarter_phase hn] at he
          rw [he, mul_neg_one, norm_sub_rev]
          congr 1
          ring
        _ ≤ _ := h.trans (by
          rw [← dist_eq_norm_sub, goldenFrequency,
            show 2 * π * (2 * Nat.fib n) = 4 * π * Nat.fib n by ring]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity))
            dist_nonneg).trans hz)
    have h' := (re_le_norm _).trans hd
    simp only [sub_re, neg_re, one_re] at h'
    linarith
  have hsum : (goldenMode n z).re ≤ 4 := by
    rw [goldenMode, waveSum, Fin.sum_univ_succ, dir_zero, mul_one, add_re, re_sum]
    have h : ∑ j : Fin 4, (planeWave (goldenFrequency n * dir j.succ) z).re ≤
        ∑ _j : Fin 4, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ (re_le_norm _).trans (norm_planeWave _ _).le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    norm_num at h
    linarith
  have h5 : (goldenMode n 0).re = 5 := by simp [goldenMode, waveSum, planeWave]
  rw [norm_sub_rev]
  exact le_trans (by rw [sub_re]; linarith) (re_le_norm _)

private theorem odd_scale {ε : ℝ} (hε : 0 < ε) (hs : 4 * π * φ * ε ≤ 1) :
    ∃ n : ℕ, Odd (Nat.fib n) ∧ 4 * π * φ ^ n * ε ≤ 1 ∧
      1 < 4 * π * φ ^ n * ε * φ ^ 3 := by
  have hp := Real.goldenRatio_pos
  have hh : 1 ≤ 1 / (4 * π * φ * ε) := (one_le_div (by positivity)).mpr hs
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hh (one_lt_pow₀ Real.one_lt_goldenRatio
    (by decide : (3 : ℕ) ≠ 0))
  refine ⟨3 * k + 1, odd_fib_three_mul_add_one k, ?_, ?_⟩
  · rw [pow_succ, pow_mul]
    convert (le_div_iff₀ (by positivity)).mp hk using 1
    ring
  · rw [pow_succ, pow_mul]
    rw [pow_succ] at hk'
    convert (div_lt_iff₀ (by positivity)).mp hk' using 1
    ring

/-- Every signed disk word that reaches a closed tolerance ball about a quarter
from zero pays at least a constant times the reciprocal tolerance. -/
theorem goldenCost_lower {r ε : ℝ} (hε : 0 < ε) (hs : 4 * π * φ * ε ≤ 1)
    {w : List Letter} (hw : dist (applyWord 5 r w 0) (1 / 4) ≤ ε) :
    1 / (80 * π ^ 2 * φ ^ 3) ≤ ε * w.length := by
  have hp := Real.goldenRatio_pos
  obtain ⟨n, hn, hsmall, hlarge⟩ := odd_scale hε hs
  have hl := (goldenMode_quarter hn ((mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 4 * π * φ ^ n)).trans hsmall)).trans (goldenMode_word_defect n r w 0)
  rw [abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio, inv_pow, ← div_eq_mul_inv,
    ← mul_div_assoc, one_le_div (by positivity)] at hl
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := hlarge.le
    _ ≤ 4 * π * (w.length * (20 * π)) * ε * φ ^ 3 := by gcongr
    _ = _ := by ring

end TDCSG.Five
