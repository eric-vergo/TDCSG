/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleDistanceCertified
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytic enclosures for the four sample nodes
-/

@[expose] public section

open Complex Finset Polynomial

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

private theorem log_two_bounds : 0.69314718 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69314719 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 3) (by norm_num) 10
  rw [show (1 + 1 / 3) / (1 - 1 / 3) = (2 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_three_halves_bounds :
    0.40546510 ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ 0.40546511 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 5) (by norm_num) 7
  rw [show (1 + 1 / 5) / (1 - 1 / 5) = (3 / 2 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_five_quarters_bounds :
    0.22314355 ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ 0.22314356 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 9) (by norm_num) 5
  rw [show (1 + 1 / 9) / (1 - 1 / 9) = (5 / 4 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_eight_sevenths_bounds :
    0.13353139 ≤ Real.log (8 / 7) ∧ Real.log (8 / 7) ≤ 0.13353140 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 15) (by norm_num) 4
  rw [show (1 + 1 / 15) / (1 - 1 / 15) = (8 / 7 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

-- The angles of the four nodes after shifts by whole or partial turns.
private noncomputable def reducedAngle (j : Fin 4) : ℝ :=
  Real.pi *
    ![(2 * Real.log 2 - 4 * Real.log (3 / 2)) / (6 * Real.log 2),
      (Real.log 2 - 4 * Real.log (5 / 4)) / (6 * Real.log 2),
      (4 * Real.log 2 - 4 * Real.log (3 / 2)) / (6 * Real.log 2),
      4 * Real.log (8 / 7) / (6 * Real.log 2)] j

private def quarterTurns (j : Fin 4) : ℂ := ![-1, I, 1, 1] j

private noncomputable def angleCenter (j : Fin 4) : ℝ :=
  ![-0.177945, -0.150646, 0.869253, 0.403475] j

private theorem node_cube_eq_exp (n : ℕ) :
    node 512 n ^ 3 = exp ((↑(-2 * Real.pi * Real.log n / (3 * Real.log 2)) : ℂ) * I) := by
  have hlog : Real.log (↑(512 : ℕ) : ℝ) = 9 * Real.log 2 := by
    change Real.log 512 = 9 * Real.log 2
    rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [node, term, ← exp_nat_mul, mode, hlog]
  push_cast
  congr 1
  ring

private theorem log_three :
    Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_five :
    Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
  have h : Real.log (2 ^ (2 : ℕ)) = 2 * Real.log 2 := by exact Real.log_pow 2 2
  rw [← h, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_six :
    Real.log 6 = 2 * Real.log 2 + Real.log (3 / 2) := by
  have h : Real.log (2 ^ (2 : ℕ)) = 2 * Real.log 2 := by exact Real.log_pow 2 2
  rw [← h, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_seven :
    Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
  have h : Real.log (2 ^ (3 : ℕ)) = 3 * Real.log 2 := by exact Real.log_pow 2 3
  rw [← h, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

private theorem oddNodes_eq_reduced (j : Fin 4) :
    oddNodes j = quarterTurns j * exp ((reducedAngle j : ℂ) * I) := by
  have h₀ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have shift (x y : ℝ) : exp (↑(x + y) * I) = exp ((x : ℂ) * I) * exp ((y : ℂ) * I) := by
    rw [ofReal_add, add_mul, exp_add]
  have h₃ : -2 * Real.pi * Real.log 3 / (3 * Real.log 2) =
      -Real.pi + reducedAngle 0 := by
    rw [log_three]
    simp [reducedAngle]
    field_simp
    ring
  have h₅ : -2 * Real.pi * Real.log 5 / (3 * Real.log 2) =
      Real.pi / 2 + (-2 * Real.pi + reducedAngle 1) := by
    rw [log_five]
    simp [reducedAngle]
    field_simp
    ring
  have h₆ : -2 * Real.pi * Real.log 6 / (3 * Real.log 2) =
      -2 * Real.pi + reducedAngle 2 := by
    rw [log_six]
    simp [reducedAngle]
    field_simp
    ring
  have h₇ : -2 * Real.pi * Real.log 7 / (3 * Real.log 2) =
      -2 * Real.pi + reducedAngle 3 := by
    rw [log_seven]
    simp [reducedAngle]
    field_simp
    ring
  have hperiod : exp (↑(-2 * Real.pi : ℝ) * I) = 1 := by
    push_cast
    rw [show (-2 : ℂ) * (Real.pi : ℂ) * I = -(2 * (Real.pi : ℂ) * I) by ring]
    simp [exp_neg]
  fin_cases j
  · change node 512 3 ^ 3 = -1 * exp ((reducedAngle 0 : ℂ) * I)
    rw [node_cube_eq_exp, Nat.cast_ofNat, h₃, shift]
    simp
  · change node 512 5 ^ 3 = I * exp ((reducedAngle 1 : ℂ) * I)
    rw [node_cube_eq_exp, Nat.cast_ofNat, h₅, shift, shift, hperiod]
    simp
  · change node 512 6 ^ 3 = 1 * exp ((reducedAngle 2 : ℂ) * I)
    rw [node_cube_eq_exp, Nat.cast_ofNat, h₆, shift, hperiod]
  · change node 512 7 ^ 3 = 1 * exp ((reducedAngle 3 : ℂ) * I)
    rw [node_cube_eq_exp, Nat.cast_ofNat, h₇, shift, hperiod]

private theorem mul_pi_bounds {a l u : ℝ} (hl : 0 ≤ l) (hla : l ≤ a) (hau : a ≤ u) :
    3.141592 * l ≤ Real.pi * a ∧ Real.pi * a ≤ 3.141593 * u :=
  ⟨(mul_le_mul_of_nonneg_right Real.pi_gt_d6.le hl).trans
      (mul_le_mul_of_nonneg_left hla Real.pi_pos.le),
    (mul_le_mul_of_nonneg_left hau Real.pi_pos.le).trans
      (mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (hl.trans (hla.trans hau)))⟩

private theorem reducedAngle_error (j : Fin 4) : |reducedAngle j - angleCenter j| ≤ 1 / 100000 := by
  have hd : 0 < 6 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨hL, hU⟩ := log_two_bounds
  obtain ⟨hAL, hAU⟩ := log_three_halves_bounds
  obtain ⟨hBL, hBU⟩ := log_five_quarters_bounds
  obtain ⟨hCL, hCU⟩ := log_eight_sevenths_bounds
  fin_cases j
  · have ha : 0.0566416 ≤ (4 * Real.log (3 / 2) - 2 * Real.log 2) / (6 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by linarith)
    have hb : (4 * Real.log (3 / 2) - 2 * Real.log 2) / (6 * Real.log 2) ≤ 0.0566418 :=
      (div_le_iff₀ hd).2 (by linarith)
    obtain ⟨hl, hu⟩ := mul_pi_bounds (by norm_num) ha hb
    change |Real.pi * ((2 * Real.log 2 - 4 * Real.log (3 / 2)) / (6 * Real.log 2)) -
      (-0.177945)| ≤ _
    rw [← neg_sub (4 * Real.log (3 / 2)), neg_div, mul_neg, abs_le]
    constructor <;> linarith
  · have ha : 0.0479520 ≤ (4 * Real.log (5 / 4) - Real.log 2) / (6 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by linarith)
    have hb : (4 * Real.log (5 / 4) - Real.log 2) / (6 * Real.log 2) ≤ 0.0479522 :=
      (div_le_iff₀ hd).2 (by linarith)
    obtain ⟨hl, hu⟩ := mul_pi_bounds (by norm_num) ha hb
    change |Real.pi * ((Real.log 2 - 4 * Real.log (5 / 4)) / (6 * Real.log 2)) -
      (-0.150646)| ≤ _
    rw [← neg_sub (4 * Real.log (5 / 4)), neg_div, mul_neg, abs_le]
    constructor <;> linarith
  · have ha : 0.2766916 ≤ (4 * Real.log 2 - 4 * Real.log (3 / 2)) / (6 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by linarith)
    have hb : (4 * Real.log 2 - 4 * Real.log (3 / 2)) / (6 * Real.log 2) ≤ 0.2766918 :=
      (div_le_iff₀ hd).2 (by linarith)
    obtain ⟨hl, hu⟩ := mul_pi_bounds (by norm_num) ha hb
    change |Real.pi * ((4 * Real.log 2 - 4 * Real.log (3 / 2)) / (6 * Real.log 2)) - 0.869253| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · have ha : 0.1284300 ≤ 4 * Real.log (8 / 7) / (6 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by linarith)
    have hb : 4 * Real.log (8 / 7) / (6 * Real.log 2) ≤ 0.1284302 :=
      (div_le_iff₀ hd).2 (by linarith)
    obtain ⟨hl, hu⟩ := mul_pi_bounds (by norm_num) ha hb
    change |Real.pi * (4 * Real.log (8 / 7) / (6 * Real.log 2)) - 0.403475| ≤ _
    rw [abs_le]
    constructor <;> linarith

private theorem norm_ofReal_mul_I (x : ℝ) : ‖(x : ℂ) * I‖ = |x| := by
  simp [Complex.norm_real, Real.norm_eq_abs]

private theorem exp_angle_error {x y : ℝ} (h : |x - y| ≤ 1 / 100000) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ 2 / 100000 := by
  have he : exp ((x : ℂ) * I) = exp ((↑(x - y) : ℂ) * I) * exp ((y : ℂ) * I) := by
    rw [← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
  rw [he, ← sub_one_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hδ : ‖(↑(x - y) : ℂ) * I‖ ≤ 1 := by
    rw [norm_ofReal_mul_I]
    linarith
  have ht := exp_bound hδ (n := 1) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, norm_ofReal_mul_I] at ht
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
  linarith only [h, ht]

private noncomputable def taylorEight (z : ℂ) : ℂ :=
  ∑ m ∈ range 9, z ^ m / m.factorial

private theorem exp_taylorEight_error {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exp z - taylorEight z‖ ≤ 4 / 1000000 := by
  refine (exp_bound hz (n := 9) (by decide)).trans ?_
  have hp : ‖z‖ ^ 9 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  norm_num [Nat.factorial]
  linarith

private theorem angleCenter_norm (j : Fin 4) : ‖(angleCenter j : ℂ) * I‖ ≤ 1 := by
  rw [norm_ofReal_mul_I]
  fin_cases j
  · change |(-0.177945 : ℝ)| ≤ 1
    norm_num
  · change |(-0.150646 : ℝ)| ≤ 1
    norm_num
  · change |(0.869253 : ℝ)| ≤ 1
    norm_num
  · change |(0.403475 : ℝ)| ≤ 1
    norm_num

private theorem quarterTurns_norm (j : Fin 4) : ‖quarterTurns j‖ = 1 := by
  fin_cases j
  · change ‖(-1 : ℂ)‖ = 1
    simp
  · change ‖I‖ = 1
    simp
  · change ‖(1 : ℂ)‖ = 1
    simp
  · change ‖(1 : ℂ)‖ = 1
    simp

private theorem taylorEight_rounding (j : Fin 4) :
    ‖quarterTurns j * taylorEight ((angleCenter j : ℂ) * I) - roundedNode j‖ ≤ 4 / 1000000 := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  -- Both coordinates of the Taylor polynomial are rational at the chosen centers.
  fin_cases j <;>
    norm_num [quarterTurns, angleCenter, taylorEight, roundedNode, roundedNumerator,
      GaussianInt.toComplex_def, Finset.sum_range_succ, Nat.factorial, pow_succ,
      Complex.mul_re, Complex.mul_im, Complex.div_natCast_re, Complex.div_natCast_im]

/-- Each rounded frequency lies within one ten-thousandth of the exact sample node. -/
theorem oddNodes_rounding_error (j : Fin 4) : ‖oddNodes j - roundedNode j‖ ≤ 1 / 10000 := by
  let a := reducedAngle j
  let c := angleCenter j
  let u := quarterTurns j
  rw [oddNodes_eq_reduced]
  change ‖u * exp ((a : ℂ) * I) - roundedNode j‖ ≤ _
  have h₁ : ‖u * exp ((a : ℂ) * I) - u * exp ((c : ℂ) * I)‖ ≤ 2 / 100000 := by
    rw [← mul_sub, norm_mul, quarterTurns_norm j, one_mul]
    exact exp_angle_error (reducedAngle_error j)
  have h₂ : ‖u * exp ((c : ℂ) * I) - u * taylorEight ((c : ℂ) * I)‖ ≤ 4 / 1000000 := by
    rw [← mul_sub, norm_mul, quarterTurns_norm j, one_mul]
    exact exp_taylorEight_error (angleCenter_norm j)
  have h₃ := taylorEight_rounding j
  change ‖u * taylorEight ((c : ℂ) * I) - roundedNode j‖ ≤ _ at h₃
  have h₄ := dist_triangle (u * exp ((a : ℂ) * I)) (u * exp ((c : ℂ) * I)) (roundedNode j)
  have h₅ := dist_triangle (u * exp ((c : ℂ) * I)) (u * taylorEight ((c : ℂ) * I)) (roundedNode j)
  simp only [dist_eq_norm] at h₄ h₅
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- The exact stride-three nodes pass the seven-zero determinant test. -/
theorem difference_certificate : DifferenceCertificate :=
  differenceCertificate_of_node_error oddNodes_rounding_error

/-- Twelve is the minimum sample distance between distinct cap-eight chain totals. -/
theorem sample_distance_least :
    (∀ p q : E[X], Valid 8 p → Valid 8 q → totals 512 (mapped p) ≠ totals 512 (mapped q) →
      12 ≤ sampleDistance p q) ∧
      ∃ p q : E[X], Valid 8 p ∧ Valid 8 q ∧
        totals 512 (mapped p) ≠ totals 512 (mapped q) ∧ sampleDistance p q = 12 :=
  sample_distance_least_of_node_error oddNodes_rounding_error

/-- Any thirteen surviving sample positions determine the cap-eight chain totals. -/
theorem recover_of_thirteen {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    {T : Finset ℕ} (hT : T ⊆ times) (hc : 13 ≤ T.card)
    (hagree : ∀ t ∈ T, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) :
    totals 512 (mapped p) = totals 512 (mapped q) :=
  recover_of_node_error oddNodes_rounding_error hp hq hT hc hagree

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
