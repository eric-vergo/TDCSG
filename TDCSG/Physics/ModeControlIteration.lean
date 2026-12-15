/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ModeControlMaximum
import Mathlib.Tactic

/-! # Geometric convergence of alternating normalizations -/

@[expose] public noncomputable section

namespace TDCSG.Physics.ModeControl

open Filter Topology

/-- Squared Euclidean distance on a real pair. -/
def distSq (z w : ℝ × ℝ) : ℝ := (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2

/-- Normalize a nonzero coefficient vector. -/
def normalize (x y : ℝ) : ℝ × ℝ :=
  (x / Real.sqrt (x ^ 2 + y ^ 2), y / Real.sqrt (x ^ 2 + y ^ 2))

/-- Update the antisymmetric mode at fixed symmetric amplitudes. -/
def first (q : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  normalize (K + w.1) ((1 - 2 * q) * (K + w.2))

/-- Update the symmetric mode at fixed antisymmetric amplitudes. -/
def second (q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  normalize (K + z.1) (K + (1 - 2 * q) * z.2)

/-- One full alternation on the symmetric pair. -/
def step (q : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := second q (first q w)

variable {q u v b c x y s t μ : ℝ} {w z : ℝ × ℝ}

private theorem K_pos : 0 < K - 1 := by linarith only [two_lt_K]

private theorem norm_spec (hx : K - 1 ≤ x) (y : ℝ) :
    let z := normalize x y
    z.1 ^ 2 + z.2 ^ 2 = 1 ∧
      ∃ μ : ℝ, K - 1 ≤ μ ∧ μ * z.1 = x ∧ μ * z.2 = y := by
  let μ := Real.sqrt (x ^ 2 + y ^ 2)
  have hm : K - 1 ≤ μ := hx.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y]))
  have hp := K_pos.trans_le hm
  have he : μ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, μ, hm, ?_, ?_⟩
  · change (x / μ) ^ 2 + (y / μ) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, ← he, div_self (by positivity)]
  · exact mul_div_cancel₀ x hp.ne'
  · exact mul_div_cancel₀ y hp.ne'

private theorem norm_unique (huv : u ^ 2 + v ^ 2 = 1) (hm : K - 1 ≤ μ)
    (hu : μ * u = x) (hv : μ * v = y) : normalize x y = (u, v) := by
  have hp := K_pos.trans_le hm
  have he : x ^ 2 + y ^ 2 = μ ^ 2 := by
    rw [← hu, ← hv, mul_pow, mul_pow, ← mul_add, huv, mul_one]
  rw [normalize, he, Real.sqrt_sq hp.le, ← hu, ← hv,
    mul_div_cancel_left₀ _ hp.ne', mul_div_cancel_left₀ _ hp.ne']

/-- A uniform bound for normalization away from zero. -/
theorem normalize_bound (hx : K - 1 ≤ x) (hs : K - 1 ≤ s) (y t : ℝ) :
    (K - 1) ^ 2 * distSq (normalize x y) (normalize s t) ≤ (x - s) ^ 2 + (y - t) ^ 2 := by
  obtain ⟨huv, μ, hm, hu, hv⟩ := norm_spec hx y
  obtain ⟨hbc, ν, hn, hb, hc⟩ := norm_spec hs t
  have hp := mul_le_mul hm hn K_pos.le (K_pos.le.trans hm)
  calc
    _ ≤ μ * ν * distSq (normalize x y) (normalize s t) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hp (by unfold distSq; positivity)
    _ ≤ _ := by
      generalize normalize x y = z, normalize s t = w at *
      unfold distSq
      rw [← hu, ← hv, ← hb, ← hc]
      linarith only [sq_nonneg (μ - ν), congrArg (μ ^ 2 * ·) huv, congrArg (ν ^ 2 * ·) hbc,
        congrArg (μ * ν * ·) huv, congrArg (μ * ν * ·) hbc]

theorem first_unit (q : ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    (first q w).1 ^ 2 + (first q w).2 ^ 2 = 1 :=
  (norm_spec (lower hw) _).1

theorem second_unit (q : ℝ) (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    (second q z).1 ^ 2 + (second q z).2 ^ 2 = 1 :=
  (norm_spec (lower hz) _).1

theorem Best.first_eq (h : Best q u v b c) : first q (b, c) = (u, v) := by
  obtain ⟨huv, -, μ, _, hm, -, hu, hv, -⟩ := h
  exact norm_unique huv hm hu hv

theorem Best.second_eq (h : Best q u v b c) : second q (u, v) = (b, c) := by
  obtain ⟨-, hbc, _, ν, -, hn, -, -, hb, hc⟩ := h
  exact norm_unique hbc hn hb hc

theorem first_bound (hq : q ∈ Set.Icc 0 1)
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    (K - 1) ^ 2 * distSq (first q w) (first q z) ≤ distSq w z := by
  refine (normalize_bound (lower hw) (lower hz) _ _).trans ?_
  unfold distSq
  linarith only [coeff_sq_le hq (w.2 - z.2)]

theorem second_bound (hq : q ∈ Set.Icc 0 1)
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    (K - 1) ^ 2 * distSq (second q w) (second q z) ≤ distSq w z := by
  refine (normalize_bound (lower hw) (lower hz) _ _).trans ?_
  unfold distSq
  linarith only [coeff_sq_le hq (w.2 - z.2)]

/-- One full alternation contracts Euclidean distances by at least the
factor `(K - 1)⁻²`. This estimate uses squared distances. -/
theorem step_bound (hq : q ∈ Set.Icc 0 1)
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    (K - 1) ^ 4 * distSq (step q w) (step q z) ≤ distSq w z := by
  have h := second_bound hq (first_unit q hw) (first_unit q hz)
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (first_bound hq hw hz)

theorem iterate_unit (q : ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (n : ℕ) :
    ((step q)^[n] w).1 ^ 2 + ((step q)^[n] w).2 ^ 2 = 1 := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact second_unit q (first_unit q ih)

/-- A finite-step certificate relative to the unique optimum. -/
theorem Best.iterate_bound (h : Best q u v b c) (hq : q ∈ Set.Icc 0 1)
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (n : ℕ) :
    distSq ((step q)^[n] w) (b, c) ≤ ((K - 1) ^ 4)⁻¹ ^ n * distSq w (b, c) := by
  have hp : 0 < (K - 1) ^ 4 := pow_pos K_pos _
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : step q (b, c) = (b, c) := by rw [step, h.first_eq, h.second_eq]
    have hg := step_bound (z := (b, c)) hq (iterate_unit q hw n) h.2.1
    rw [hs] at hg
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, le_inv_mul_iff₀ hp]
    exact hg.trans ih

private theorem tendsto_of_distSq {f : ℕ → ℝ × ℝ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ n, distSq (f n) z ≤ g n) :
    Tendsto f atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hs := hg.sqrt
  rw [Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n ↦ dist_nonneg) (fun n ↦ ?_)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs]
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h n)
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h n)

/-- Starting from any unit symmetric pair, both modes converge to the unique optimum. -/
theorem Best.tendsto (h : Best q u v b c) (hq : q ∈ Set.Icc 0 1)
    (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    Tendsto (fun n : ℕ ↦ (first q ((step q)^[n] w), (step q)^[n] w)) atTop
      (𝓝 ((u, v), b, c)) := by
  have hk : 1 < K - 1 := by linarith only [two_lt_K]
  have hp := one_lt_pow₀ hk (show (4 : ℕ) ≠ 0 by decide)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hp.le))
    (inv_lt_one_of_one_lt₀ hp)
  have hg := ht.mul_const (distSq w (b, c))
  rw [zero_mul] at hg
  refine Tendsto.prodMk_nhds (tendsto_of_distSq hg ?_)
    (tendsto_of_distSq hg (h.iterate_bound hq hw))
  intro n
  have hf := first_bound (z := (b, c)) hq (iterate_unit q hw n) h.2.1
  rw [h.first_eq] at hf
  exact ((le_mul_of_one_le_left (by unfold distSq; positivity)
    (one_lt_pow₀ hk (show (2 : ℕ) ≠ 0 by decide)).le).trans hf).trans (h.iterate_bound hq hw n)

end TDCSG.Physics.ModeControl
