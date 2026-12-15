/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonanceWindow
public import TDCSG.Smoothing.CollarTransportPulse

/-!
# Logistic realization at a fixed turning radius
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.SlowResonance

open Real CollarTransport OuterEntry

/-- The noncentral circle on which the opposite unit disk subtends `w` turns. -/
def radius (w : ℝ) := 2 * cos (π*w)

/-- Phase measured from the rise of the closed arc. -/
def seed (w a : ℝ) : ℂ := (radius w : ℂ) * phase (a-w/2)

/-- Common squared-radius logistic width. -/
def width (w c : ℝ) := (radius w ^ 2 - 1) / log ((1-c)/c)

/-- Calibrated slowdown at an excess of `d` tick spacings per block. -/
def speed (d : ℝ) := 3 / 4 * (1 + d / 8)

def profile (w d : ℝ) (n : ℕ) := logisticTurns (· ^ 2) 1 n 1 (width w (speed d))

variable {w d : ℝ}

theorem radius_mem (hw : 1 / 3 < w) (hw' : w < 1 / 2) :
    0 < radius w ∧ radius w < 1 := by
  have h₁ : π / 3 < π*w := by nlinarith [pi_pos]
  have h₂ : π*w < π / 2 := by nlinarith [pi_pos]
  have h₃ := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / 3)
    (show π*w ≤ π by linarith [pi_pos]) h₁
  have h₄ := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π*w by linarith [pi_pos])
    (show π / 2 ≤ π by linarith [pi_pos]) h₂
  rw [cos_pi_div_three] at h₃
  rw [cos_pi_div_two] at h₄
  unfold radius
  constructor <;> linarith

theorem norm_seed (hw : 1 / 3 < w) (hw' : w < 1 / 2) (a : ℝ) :
    ‖seed w a‖ = radius w := by
  simp [seed, abs_of_pos (radius_mem hw hw').1]

private theorem dist_sq (w a : ℝ) :
    dist (seed w a) 1 ^ 2 = radius w ^ 2 + 1 -
      2 * radius w * cos (2 * π * (a-w/2)) := by
  have e : (phase (a-w/2)).re = cos (2 * π * (a-w/2)) := by
    simp [phase, Circle.coe_exp, Complex.exp_re]
  have h := Complex.sq_norm_sub_sq_re (phase (a-w/2))
  rw [norm_phase, e] at h
  rw [dist_eq_norm, ← sub_add_cancel (‖seed w a - 1‖ ^ 2) ((seed w a - 1).re ^ 2),
    Complex.sq_norm_sub_sq_re]
  simp only [seed, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, e, mul_pow, ← h]
  ring

private theorem closed_arc (hw : 1 / 3 < w) (hw' : w < 1 / 2) (a : ℝ)
    (ha : |a - w / 2| ≤ 1 / 2) : dist (seed w a) 1 ≤ 1 ↔ |a-w/2| ≤ w/2 := by
  have h := (radius_mem hw hw').1
  have hc : cos (π*w) ≤ cos (2*π*(a-w/2)) ↔ |a-w/2| ≤ w/2 := by
    rw [← cos_abs (2*π*(a-w/2)), abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    have he := strictAntiOn_cos.le_iff_ge
      (show π*w ∈ Set.Icc 0 π by constructor <;> nlinarith [pi_pos])
      (show 2*π*|a-w/2| ∈ Set.Icc 0 π by
        constructor
        · positivity
        nlinarith [pi_pos])
    rw [he]
    constructor <;> intro hh <;> nlinarith [pi_pos]
  rw [← hc, ← sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1), dist_sq]
  have ht : radius w = 2*cos (π*w) := rfl
  constructor <;> intro hh <;> nlinarith [congrArg (fun x ↦ radius w * x) ht]

private theorem flag_seed (hw : 1 / 3 < w) (hw' : w < 1 / 2) (a : ℝ) :
    diskFlag 1 1 (seed w a) = bit w a := by
  have hs (k : ℤ) : seed w (a-k) = seed w a := by
    unfold seed
    rw [show a-k-w/2 = (a-w/2) + ↑(-k : ℤ) by push_cast; ring,
      phase_add, phase_eq_one_iff.mpr ⟨-k, rfl⟩, mul_one]
  have h₁ := Int.fract_nonneg a
  have h₂ := Int.fract_lt_one a
  apply Bool.eq_iff_iff.mpr
  simp only [diskFlag, bit, decide_eq_true_eq]
  by_cases h : Int.fract a - w/2 ≤ 1/2
  · rw [← hs ⌊a⌋, Int.self_sub_floor,
      closed_arc hw hw' _ (by rw [abs_le]; constructor <;> linarith),
      abs_le]
    constructor
    · exact fun e ↦ by linarith [e.2]
    intro
    constructor <;> linarith
  rw [← hs (⌊a⌋+1), Int.cast_add, Int.cast_one, ← sub_sub, Int.self_sub_floor,
    closed_arc hw hw' _ (by rw [abs_le]; constructor <;> linarith), abs_le]
  constructor
  · exact fun e ↦ by linarith [e.1]
  intro
  constructor <;> linarith

theorem calibration (hw : 1 / 3 < w) (hw' : w < 1 / 2) (hd : |d| ≤ 1) :
    0 < width w (speed d) ∧ ∀ n : ℕ, profile w d n (radius w) = speed d / n := by
  have hr := radius_mem hw hw'
  have hc : 1 / 2 < speed d ∧ speed d < 1 := by
    unfold speed
    rw [abs_le] at hd
    constructor <;> linarith
  have hp : 0 < speed d := by linarith
  have hs : 0 < (1-speed d)/speed d := div_pos (by linarith) hp
  have hlog := log_neg hs ((div_lt_one hp).mpr (by linarith))
  have hn : radius w ^ 2 - 1 < 0 := by nlinarith [hr.1, hr.2]
  refine ⟨div_pos_of_neg_of_neg hn hlog, fun n ↦ ?_⟩
  simp only [profile, logisticTurns, one_pow, width]
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hn.ne, exp_log hs]
  rw [show 1 + (1-speed d)/speed d = 1/speed d by field_simp; ring]
  simp [div_eq_mul_inv, mul_comm]

/-- The two actual logistic records use the same radius and width and arbitrary
independent phases. -/
theorem logistic (hw : 1 / 3 < w) (hw' : w < 1 / 2) (hd : |d| ≤ 1) (x y : ℝ) :
    flag 1 (seed w (x/4)) 1 (profile w d 3) = signal w x d 4 ∧
    flag 1 (seed w (y/8)) 1 (profile w d 6) = signal w y d 8 := by
  have h (a : ℝ) (n i : ℕ) :
      flag 1 (seed w a) 1 (profile w d n) i = bit w (a+i*(speed d/n)) := by
    unfold flag
    rw [iterate_twist, sub_zero, norm_seed hw hw', (calibration hw hw' hd).2, zero_add,
      ← flag_seed hw hw']
    unfold seed
    rw [mul_left_comm, ← phase_add, show ↑i * (speed d/n) + (a-w/2) =
      a+i*(speed d/n)-w/2 by ring]
  constructor <;> funext i <;> rw [h, signal] <;> congr 1 <;> unfold speed <;> push_cast <;> ring

end TDCSG.Smoothing.SlowResonance
