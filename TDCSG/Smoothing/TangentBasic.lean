/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Circle intersections at two tangent logistic rims

The centres are zero and one, the common radius is one half, and angles are
in revolutions. The radial coordinate is the activation in the unit interval.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Tangent

noncomputable section

/-- The activation evaluated at a distance from a centre. -/
def activation (h r : ℝ) : ℝ := 1 / (1 + Real.exp ((r ^ 2 - 1 / 4) / h))

/-- The scaled squared radius associated with an activation. -/
def logOdds (x : ℝ) : ℝ := Real.log ((1 - x) / x)

def horizontal (h x y : ℝ) : ℝ := 1 / 2 + h * (logOdds x - logOdds y) / 2

/-- The squared height inferred from the two squared distances. -/
def heightSq (h x y : ℝ) : ℝ :=
  h * (logOdds x + logOdds y) / 2 - (h * (logOdds x - logOdds y) / 2) ^ 2

/-- `true` selects the upper point and `false` selects the lower point. -/
def side (upper : Bool) : ℝ := if upper then 1 else -1

def vertex (h : ℝ) (upper : Bool) (x y : ℝ) : ℂ :=
  ⟨horizontal h x y, side upper * √(heightSq h x y)⟩

/-- Principal argument in revolutions. On the coding boxes the real part is positive. -/
def angle (z : ℂ) : ℝ := z.arg / (2 * π)

/-- Positive half-step, with interchange of the centres after one block. -/
def step (N : ℕ) (h : ℝ) : ℂ → ℂ :=
  Horseshoe.step 1 (fun r ↦ N * activation h r)

/-- The physical word of two blocks of `q * N` single twists, first about zero. -/
def word (q N : ℕ) (h : ℝ) : ℂ → ℂ :=
  (twist 1 (logisticTurns (· ^ 2) 1 q (1 / 2) h))^[q * N] ∘
    (twist 0 (logisticTurns (· ^ 2) 1 q (1 / 2) h))^[q * N]

/-- The winding and the side of the source point at each integer half-step. -/
abbrev Path := ℤ → ℤ × Bool

def Legal (N : ℕ) (p : Path) : Prop :=
  ∀ i, 1 ≤ (p i).1 ∧ (p i).1 ≤ (N : ℤ) - 2 ∧ (p (i - 1)).1 + (p i).1 ≤ (N : ℤ) - 1

/-- The uniformly separated part of the triangle used to control both circles. -/
def Admissible (N x y : ℝ) : Prop :=
  x ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)) ∧
    y ∈ Icc (1 / (2 * N)) (1 - 1 / (2 * N)) ∧ x + y ≤ 1 - 1 / (2 * N)

/-- A physical two-sided trajectory of the half-step. -/
def Orbit (N : ℕ) (h : ℝ) (z : ℤ → ℂ) : Prop :=
  ∀ i, step N h (z i) = z (i + 1)

/-- The boxed activation, the actual side and the lifted winding of a physical trajectory. -/
def Reads (N : ℕ) (h : ℝ) (p : Path) (z : ℤ → ℂ) : Prop :=
  ∀ i, |N * activation h ‖z i‖ - (p i).1| ≤ 1 / 4 ∧
    0 < side (p i).2 * (z i).im ∧
    N * activation h ‖z i‖ = (p i).1 + angle (1 - z (i + 1)) - angle (z i)

variable {h x y : ℝ}

theorem activation_mem (h r : ℝ) : activation h r ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by unfold activation; positivity, ?_⟩
  rw [activation, div_lt_iff₀ (by positivity)]
  linarith [Real.exp_pos ((r ^ 2 - 1 / 4) / h)]

theorem logOdds_activation (h r : ℝ) :
    logOdds (activation h r) = (r ^ 2 - 1 / 4) / h := by
  have he := Real.exp_pos ((r ^ 2 - 1 / 4) / h)
  have heq : (1 - activation h r) / activation h r = Real.exp ((r ^ 2 - 1 / 4) / h) := by
    unfold activation
    field_simp
    ring
  rw [logOdds, heq, Real.log_exp]

theorem activation_of_sq (hh : 0 < h) (hx : x ∈ Ioo (0 : ℝ) 1) {r : ℝ}
    (hr : r ^ 2 = 1 / 4 + h * logOdds x) : activation h r = x := by
  have he : (r ^ 2 - 1 / 4) / h = logOdds x := by
    rw [hr, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
  rw [activation, he, logOdds, Real.exp_log (div_pos (by linarith [hx.2]) hx.1)]
  field_simp [hx.1.ne']
  ring

theorem activation_sq (hh : 0 < h) (r : ℝ) :
    r ^ 2 = 1 / 4 + h * logOdds (activation h r) := by
  rw [logOdds_activation, mul_div_cancel₀ _ hh.ne']
  ring

theorem logOdds_reflect (x : ℝ) : logOdds (1 - x) = -logOdds x := by
  have he : (1 - (1 - x)) / (1 - x) = ((1 - x) / x)⁻¹ := by
    rw [inv_div]
    congr 1
    ring
  rw [logOdds, he, Real.log_inv, logOdds]

theorem logOdds_lt (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    logOdds y < logOdds x := by
  apply Real.log_lt_log (div_pos (by linarith [hy.2]) hy.1)
  rw [div_lt_div_iff₀ hy.1 hx.1]
  linarith

/-- A nonnegative sum of log odds is equivalent to the triangular activation test. -/
theorem logOdds_sum_nonneg_iff (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 ≤ logOdds x + logOdds y ↔ x + y ≤ 1 := by
  have hcy : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have he := logOdds_reflect y
  constructor
  · intro hs
    by_contra! hn
    linarith [logOdds_lt hcy hx (show 1 - y < x by linarith)]
  · intro hs
    rcases lt_or_eq_of_le (show x ≤ 1 - y by linarith) with hl | hl
    · linarith [logOdds_lt hx hcy hl]
    · rw [hl, he, neg_add_cancel]

theorem Orbit.prev {N : ℕ} {z : ℤ → ℂ} (hz : Orbit N h z) (i : ℤ) :
    ‖1 - z i‖ = ‖z (i - 1)‖ := by
  have he := hz (i - 1)
  rw [sub_add_cancel] at he
  rw [← he]
  simp [step, Horseshoe.step, twist]

/-- Every physical trajectory satisfies the triangle constraint at every width. -/
theorem Orbit.triangle {N : ℕ} {z : ℤ → ℂ} (hh : 0 < h) (hz : Orbit N h z) (i : ℤ) :
    activation h ‖z (i - 1)‖ + activation h ‖z i‖ ≤ 1 := by
  have hsq : 1 / 2 ≤ ‖z (i - 1)‖ ^ 2 + ‖z i‖ ^ 2 := by
    rw [← hz.prev i, Horseshoe.Rim.opposite_sq, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg ((z i).re - 1 / 2), sq_nonneg (z i).im]
  rw [activation_sq hh ‖z (i - 1)‖, activation_sq hh ‖z i‖] at hsq
  apply (logOdds_sum_nonneg_iff (activation_mem ..) (activation_mem ..)).mp
  apply nonneg_of_mul_nonneg_left _ hh
  linarith

theorem block_eq_twist {q : ℕ} (hq : q ≠ 0) (N : ℕ) (h : ℝ) (c z : ℂ) :
    (twist c (logisticTurns (· ^ 2) 1 q (1 / 2) h))^[q * N] z =
      twist c (fun r ↦ N * activation h r) z := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [iterate_twist, twist]
  congr 3
  simp only [logisticTurns, activation, Nat.cast_mul,
    show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  field_simp

/-- The physical point after the first block is the reflection of the next half-step site. -/
theorem Orbit.block_point {q N : ℕ} {z : ℤ → ℂ} (hq : q ≠ 0) (hz : Orbit N h z) (i : ℤ) :
    (twist 0 (logisticTurns (· ^ 2) 1 q (1 / 2) h))^[q * N] (z i) = 1 - z (i + 1) := by
  rw [block_eq_twist hq, ← hz i]
  simp [step, Horseshoe.step]

theorem word_eq_step_sq {q : ℕ} (hq : q ≠ 0) (N : ℕ) (h : ℝ) :
    word q N h = (step N h)^[2] := by
  funext z
  simp only [word, Function.comp_apply, block_eq_twist hq, Function.iterate_succ_apply',
    Function.iterate_zero_apply, step, Horseshoe.step, one_mul, twist, sub_zero, zero_add]
  rw [norm_sub_rev _ (1 : ℂ)]
  ring

end

end TDCSG.Smoothing.Tangent
