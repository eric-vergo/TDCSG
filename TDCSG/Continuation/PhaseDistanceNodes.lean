/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleNodes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Enclosures for the four nonperiodic sample frequencies
-/

@[expose] public section

open Complex Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

/-- The original, unpowered frequencies of the four nonperiodic columns. -/
noncomputable def frequency (j : Fin 4) : ℂ := node 512 (oddIndices j)

/-- An inward Gaussian rational approximation to each frequency. -/
def frequencyNumerator (j : Fin 4) : GaussianInt :=
  ![⟨4477824961, -8941425144⟩, ⟨-501941822, -9987394775⟩,
    ⟨-2317224366, -9727819449⟩, ⟨-3793624490, -9252481462⟩] j

/-- The rounded frequencies at scale ten billion. -/
noncomputable def roundedFrequency (j : Fin 4) : ℂ :=
  (frequencyNumerator j : ℂ) / 10000000000

theorem norm_frequency (j : Fin 4) : ‖frequency j‖ = 1 := by
  simp only [frequency, node, term, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mode_re, neg_zero, zero_mul, mul_zero, sub_zero,
    Real.exp_zero]

theorem norm_roundedFrequency_le_one (j : Fin 4) : ‖roundedFrequency j‖ ≤ 1 := by
  rw [roundedFrequency, norm_div, div_le_iff₀ (by norm_num : 0 < ‖(10000000000 : ℂ)‖),
    one_mul]
  have hn := norm_nonneg (frequencyNumerator j : ℂ)
  have hd := norm_nonneg (10000000000 : ℂ)
  rw [← sq_le_sq₀ hn hd, Complex.sq_norm, Complex.sq_norm]
  fin_cases j <;>
    norm_num [frequencyNumerator, Complex.normSq_apply, GaussianInt.toComplex_def]

private theorem log_two :
    0.693147180559945 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693147180559946 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 3) (by norm_num) 18
  rw [show (1 + 1 / 3) / (1 - 1 / 3) = (2 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_three_halves :
    0.405465108108164 ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ 0.405465108108165 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 5) (by norm_num) 13
  rw [show (1 + 1 / 5) / (1 - 1 / 5) = (3 / 2 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_five_quarters :
    0.223143551314209 ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ 0.223143551314210 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 9) (by norm_num) 10
  rw [show (1 + 1 / 9) / (1 - 1 / 9) = (5 / 4 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_eight_sevenths :
    0.133531392624522 ≤ Real.log (8 / 7) ∧ Real.log (8 / 7) ≤ 0.133531392624523 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 15) (by norm_num) 8
  rw [show (1 + 1 / 15) / (1 - 1 / 15) = (8 / 7 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ, abs_le] at h
  constructor <;> linarith

private theorem log_three : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_five : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
  rw [← show Real.log (2 ^ (2 : ℕ)) = 2 * Real.log 2 from Real.log_pow 2 2,
    ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_six : Real.log 6 = 2 * Real.log 2 + Real.log (3 / 2) := by
  rw [← show Real.log (2 ^ (2 : ℕ)) = 2 * Real.log 2 from Real.log_pow 2 2,
    ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_seven : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
  rw [← show Real.log (2 ^ (3 : ℕ)) = 3 * Real.log 2 from Real.log_pow 2 3,
    ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

private noncomputable def angle (j : Fin 4) : ℝ :=
  Real.pi * ((9 * Real.log 2 - 4 * Real.log (oddIndices j : ℕ)) / (18 * Real.log 2))

private noncomputable def center (j : Fin 4) : ℝ :=
  ![0.464283760466, -0.050215283219, -0.233847940332, -0.389107139684] j

private theorem frequency_eq_exp (j : Fin 4) :
    frequency j = -I * exp ((angle j : ℂ) * I) := by
  have hd := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  have hlog : Real.log (512 : ℝ) = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hshift : exp ((↑(-Real.pi / 2) : ℂ) * I) = -I := by
    push_cast
    rw [neg_div, neg_mul, exp_neg, exp_pi_div_two_mul_I]
    simp
  have ha : -2 * Real.pi * Real.log (oddIndices j : ℕ) / (9 * Real.log 2) =
      -Real.pi / 2 + angle j := by
    unfold angle
    field_simp
    ring
  rw [frequency, node, term, mode, ← hshift, ← exp_add, ← add_mul, ← ofReal_add, ← ha]
  norm_num only [Int.cast_one, mul_one, Nat.cast_ofNat, hlog]
  push_cast
  congr 1
  ring

private theorem mul_pi_bounds {x a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ b) :
    3.14159265358979323846 * a ≤ Real.pi * x ∧
      Real.pi * x ≤ 3.14159265358979323847 * b :=
  ⟨(mul_le_mul_of_nonneg_right Real.pi_gt_d20.le ha).trans
      (mul_le_mul_of_nonneg_left hl Real.pi_pos.le),
    (mul_le_mul_of_nonneg_left hu Real.pi_pos.le).trans
      (mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (ha.trans (hl.trans hu)))⟩

private theorem angle_error (j : Fin 4) : |angle j - center j| ≤ 1 / 100000000000 := by
  have hd : 0 < 18 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨hl, hu⟩ := log_two
  obtain ⟨hal, hau⟩ := log_three_halves
  obtain ⟨hbl, hbu⟩ := log_five_quarters
  obtain ⟨hcl, hcu⟩ := log_eight_sevenths
  fin_cases j
  · have h1 : 0.1477861109508 ≤ (9 * Real.log 2 - 4 * Real.log 3) / (18 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by rw [log_three]; linarith)
    have h2 : (9 * Real.log 2 - 4 * Real.log 3) / (18 * Real.log 2) ≤ 0.1477861109510 :=
      (div_le_iff₀ hd).2 (by rw [log_three]; linarith)
    obtain ⟨h1, h2⟩ := mul_pi_bounds (by norm_num) h1 h2
    change |Real.pi * ((9 * Real.log 2 - 4 * Real.log 3) / (18 * Real.log 2)) -
      0.464283760466| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · have h1 : 0.0159840210860 ≤ (4 * Real.log 5 - 9 * Real.log 2) / (18 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by rw [log_five]; linarith)
    have h2 : (4 * Real.log 5 - 9 * Real.log 2) / (18 * Real.log 2) ≤ 0.0159840210862 :=
      (div_le_iff₀ hd).2 (by rw [log_five]; linarith)
    obtain ⟨h1, h2⟩ := mul_pi_bounds (by norm_num) h1 h2
    change |Real.pi * ((9 * Real.log 2 - 4 * Real.log 5) / (18 * Real.log 2)) -
      (-0.050215283219)| ≤ _
    rw [← neg_sub (4 * Real.log 5), neg_div, mul_neg, abs_le]
    constructor <;> linarith
  · have h1 : 0.0744361112713 ≤ (4 * Real.log 6 - 9 * Real.log 2) / (18 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by rw [log_six]; linarith)
    have h2 : (4 * Real.log 6 - 9 * Real.log 2) / (18 * Real.log 2) ≤ 0.0744361112715 :=
      (div_le_iff₀ hd).2 (by rw [log_six]; linarith)
    obtain ⟨h1, h2⟩ := mul_pi_bounds (by norm_num) h1 h2
    change |Real.pi * ((9 * Real.log 2 - 4 * Real.log 6) / (18 * Real.log 2)) -
      (-0.233847940332)| ≤ _
    rw [← neg_sub (4 * Real.log 6), neg_div, mul_neg, abs_le]
    constructor <;> linarith
  · have h1 : 0.1238566493460 ≤ (4 * Real.log 7 - 9 * Real.log 2) / (18 * Real.log 2) :=
      (le_div_iff₀ hd).2 (by rw [log_seven]; linarith)
    have h2 : (4 * Real.log 7 - 9 * Real.log 2) / (18 * Real.log 2) ≤ 0.1238566493462 :=
      (div_le_iff₀ hd).2 (by rw [log_seven]; linarith)
    obtain ⟨h1, h2⟩ := mul_pi_bounds (by norm_num) h1 h2
    change |Real.pi * ((9 * Real.log 2 - 4 * Real.log 7) / (18 * Real.log 2)) -
      (-0.389107139684)| ≤ _
    rw [← neg_sub (4 * Real.log 7), neg_div, mul_neg, abs_le]
    constructor <;> linarith

private theorem norm_ofReal_mul_I (x : ℝ) : ‖(x : ℂ) * I‖ = |x| := by
  simp [Complex.norm_real, Real.norm_eq_abs]

private theorem exp_angle_error {x y : ℝ} {e : ℝ} (h : |x - y| ≤ e) (he : e ≤ 1) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ 2 * e := by
  have hx : exp ((x : ℂ) * I) = exp ((↑(x - y) : ℂ) * I) * exp ((y : ℂ) * I) := by
    rw [← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
  rw [hx, ← sub_one_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hd : ‖(↑(x - y) : ℂ) * I‖ ≤ 1 := by
    rw [norm_ofReal_mul_I]
    exact h.trans he
  have ht := exp_bound hd (n := 1) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, norm_ofReal_mul_I] at ht
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
  linarith only [h, ht]

private noncomputable def taylor (z : ℂ) : ℂ := ∑ m ∈ range 12, z ^ m / m.factorial

private theorem taylor_error (j : Fin 4) :
    ‖exp ((center j : ℂ) * I) - taylor ((center j : ℂ) * I)‖ ≤ 1 / 100000000000 := by
  have h : ‖(center j : ℂ) * I‖ ≤ 1 / 2 := by
    rw [norm_ofReal_mul_I]
    fin_cases j <;> norm_num [center]
  refine (exp_bound (h.trans (by norm_num)) (n := 12) (by decide)).trans ?_
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 12
  norm_num [Nat.factorial] at hp ⊢
  linarith

private theorem taylor_rounding (j : Fin 4) :
    ‖-I * taylor ((center j : ℂ) * I) - roundedFrequency j‖ ≤ 1 / 2000000000 := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  fin_cases j <;>
    norm_num [center, taylor, roundedFrequency, frequencyNumerator, GaussianInt.toComplex_def,
      Finset.sum_range_succ, Nat.factorial, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.div_natCast_re, Complex.div_natCast_im]

/-- Each original frequency lies within one billionth of its rounded value. -/
theorem frequency_rounding_error (j : Fin 4) :
    ‖frequency j - roundedFrequency j‖ ≤ 1 / 1000000000 := by
  rw [frequency_eq_exp]
  let a := -I * exp ((angle j : ℂ) * I)
  let b := -I * exp ((center j : ℂ) * I)
  let c := -I * taylor ((center j : ℂ) * I)
  change ‖a - roundedFrequency j‖ ≤ _
  have h₁ : ‖a - b‖ ≤ 2 / 100000000000 := by
    dsimp [a, b]
    rw [← mul_sub, norm_mul, norm_neg, norm_I, one_mul]
    simpa only [mul_one_div] using exp_angle_error (angle_error j) (by norm_num)
  have h₂ : ‖b - c‖ ≤ 1 / 100000000000 := by
    dsimp [b, c]
    rw [← mul_sub, norm_mul, norm_neg, norm_I, one_mul]
    exact taylor_error j
  have h₃ : ‖c - roundedFrequency j‖ ≤ 1 / 2000000000 := taylor_rounding j
  have h₄ := dist_triangle a b (roundedFrequency j)
  have h₅ := dist_triangle b c (roundedFrequency j)
  simp only [dist_eq_norm] at h₄ h₅
  linarith only [h₁, h₂, h₃, h₄, h₅]

end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
