/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.OuterEntryPulse
public import TDCSG.Smoothing.Profiles
public import TDCSG.Walls.EdgeCrossover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Radius-two decoding after detuning

Each power is compared with the corresponding hard power on its actual
turning circle. Bad ticks cost one substitution apiece, even outside the
initial interval of exact replay.
-/

@[expose] public noncomputable section

open Finset Real

namespace TDCSG.Smoothing.CollarTransport

open OuterEntry Walls.EdgeCrossover Walls.PulseDuration

variable {L K t n m u v a b : ℕ} {f g : ℝ → ℝ} {c z : ℂ} {R : ℝ}

/-- Bound the chord by the traversed arc at the same tick, allowing several turns. -/
theorem iterate_distance (f g : ℝ → ℝ) (z : ℂ) (i : ℕ) :
    dist ((twist 0 f)^[i] z) ((twist 0 g)^[i] z) ≤
      2 * π * ‖z‖ * (i : ℝ) * |f ‖z‖ - g ‖z‖| := by
  let x := (i : ℝ) * f ‖z‖
  let y := (i : ℝ) * g ‖z‖
  have he : ‖phase (x - y) - 1‖ ≤ 2 * π * |x - y| := by
    rw [phase, Circle.coe_exp, mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have hd : phase x * z - phase y * z = (phase (x - y) - 1) * phase y * z := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul, sub_mul]
  simp only [iterate_twist, zero_add, sub_zero, dist_eq_norm]
  rw [hd, norm_mul, norm_mul, norm_phase, mul_one]
  apply (mul_le_mul_of_nonneg_right he (norm_nonneg z)).trans_eq
  dsimp [x, y]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
  ring

/-- The same-index flag at a power of the turning letter. -/
def flag (c z : ℂ) (R : ℝ) (f : ℝ → ℝ) (i : ℕ) : Bool :=
  diskFlag c R ((twist 0 f)^[i] z)

/-- Count ticks where the arc bound reaches the hard radial clearance.
Equality is charged to allow closed flags and both signs of detuning. -/
def susceptible (L : ℕ) (c z : ℂ) (R : ℝ) (f g : ℝ → ℝ) : ℕ :=
  count L (fun i ↦ |dist ((twist 0 f)^[i] z) c - R| ≤
    2 * π * ‖z‖ * (i : ℝ) * |f ‖z‖ - g ‖z‖|)

/-- Hard errors are bounded by the clearance count plus raw smooth errors. -/
theorem detuned_errors (w : ℕ → Bool) :
    errors L (flag c z R f) w ≤ susceptible L c z R f g + errors L (flag c z R g) w := by
  unfold errors susceptible count
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i
  simp only [mem_filter, mem_range, mem_union]
  rintro ⟨hi, hw⟩
  by_cases h : flag c z R g i = w i
  · refine Or.inl ⟨hi, le_of_not_gt fun hs ↦ hw ?_⟩
    exact (diskFlag_eq ((iterate_distance f g z i).trans_lt hs)).trans h
  exact Or.inr ⟨hi, h⟩

/-- One candidate consists of its turning point and its two radial profiles.
Coordinates use separation one, so the radius-two observation disk has radius one. -/
structure Candidate where
  seed : ℂ
  hard : ℝ → ℝ
  smooth : ℝ → ℝ

/-- A finite radius-two certificate rules out distinct orders after detuning. -/
theorem detuned_unique (x y : Candidate) (w : ℕ → Bool)
    (hc : certificate K t L = true) (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ K)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v)
    (hx : flag 1 x.seed 1 x.hard = pulse n u a)
    (hy : flag 1 y.seed 1 y.hard = pulse m v b)
    (hX : susceptible L 1 x.seed 1 x.hard x.smooth + errors L (flag 1 x.seed 1 x.smooth) w ≤ t)
    (hY : susceptible L 1 y.seed 1 y.hard y.smooth + errors L (flag 1 y.seed 1 y.smooth) w ≤ t) :
    False := by
  apply certificate_iff.mp hc hn hnm hm hu hv w
  · rw [← hx]
    exact (detuned_errors w).trans hX
  rw [← hy]
  exact (detuned_errors w).trans hY

/-- A logistic turn can have a larger exact period than its hard reference. -/
theorem tuned_period {h r : ℝ} (hn : 0 < n) (hnm : n < m) (hh : 0 < h)
    (hr : r ^ 2 = 1 + h * log (((m : ℝ) - n) / n)) :
    logisticTurns (· ^ 2) 1 n 1 h r = 1 / (m : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hd : 0 < ((m : ℝ) - n) / n := div_pos (sub_pos.mpr hm') hn'
  simp only [logisticTurns]
  rw [hr, one_pow, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne', exp_log hd]
  congr 1
  field_simp
  ring

end TDCSG.Smoothing.CollarTransport
