/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimum
import Mathlib.Tactic

/-! # Bounds and certificates for two real modes -/

@[expose] public noncomputable section

namespace TDCSG.Physics.ModeControl

open MarkerTilt

/-- Trace contributed by the eight untouched columns in each sector. -/
def K : ℝ := 8 * Real.sqrt (1 / 2)

/-- Unit mode vectors aligned with their respective linear coefficients.
The multiplier bounds distinguish the maximizing directions. -/
def Best (q u v b c : ℝ) : Prop :=
  u ^ 2 + v ^ 2 = 1 ∧ b ^ 2 + c ^ 2 = 1 ∧ ∃ μ ν : ℝ,
    K - 1 ≤ μ ∧ K - 1 ≤ ν ∧
    μ * u = K + b ∧ μ * v = (1 - 2 * q) * (K + c) ∧
    ν * b = K + u ∧ ν * c = K + (1 - 2 * q) * v

theorem two_lt_K : 2 < K := by
  have h := Real.sqrt_nonneg (1 / 2)
  unfold K
  nlinarith only [h, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

variable {q u v b c x y s t μ ν : ℝ}

theorem abs_le_one (huv : u ^ 2 + v ^ 2 = 1) : |u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith only [huv, sq_nonneg v]

theorem lower (huv : u ^ 2 + v ^ 2 = 1) : K - 1 ≤ K + u := by
  linarith only [(abs_le.mp (abs_le_one huv)).1]

theorem coeff_sq_le (hq : q ∈ Set.Icc 0 1) (y : ℝ) :
    ((1 - 2 * q) * y) ^ 2 ≤ y ^ 2 := by
  have h := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  linarith only [mul_nonneg h (sq_nonneg y)]

/-- At marker errors at most one half the maximizing amplitudes are nonnegative. -/
theorem Best.nonneg (h : Best q u v b c) (hq : q ∈ Set.Icc 0 (1 / 2)) :
    0 < u ∧ 0 ≤ v ∧ 0 < b ∧ 0 < c := by
  obtain ⟨huv, hbc, μ, ν, hm, hn, hu, hv, hb, hc⟩ := h
  have hp : 0 < K - 1 := by linarith only [two_lt_K]
  have ht : 0 ≤ 1 - 2 * q := by linarith only [hq.2]
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_right
    (hv.symm ▸ mul_nonneg ht (hp.le.trans (lower (by rwa [add_comm] : c ^ 2 + b ^ 2 = 1))))
    (hp.trans_le hm)
  refine ⟨pos_of_mul_pos_right ?_ (hp.le.trans hm), hv',
    pos_of_mul_pos_right ?_ (hp.le.trans hn), pos_of_mul_pos_right ?_ (hp.le.trans hn)⟩
  · exact hu.symm ▸ hp.trans_le (lower hbc)
  · exact hb.symm ▸ hp.trans_le (lower huv)
  · rw [hc]
    linarith only [two_lt_K, mul_nonneg ht hv']

/-- The symmetric mode strictly favors sector zero away from deterministic tests. -/
theorem Best.c_lt_b (h : Best q u v b c) (hp : 0 < q) (hl : q < 1) : c < b := by
  obtain ⟨-, hbc, μ, ν, hm, hn, hu, hv, hb, hc⟩ := h
  have hm' : 1 < μ := by linarith only [hm, two_lt_K]
  have hn' : 1 < ν := by linarith only [hn, two_lt_K]
  have hprod : 0 < μ * ν - 1 := by nlinarith only [hm', hn']
  have hK : 0 < K + c := by
    linarith only [two_lt_K, lower (show c ^ 2 + b ^ 2 = 1 by rwa [add_comm])]
  have h : (μ * ν - 1) * (b - c) = 4 * q * (1 - q) * (K + c) := by
    linear_combination μ * hb - μ * hc + hu - (1 - 2 * q) * hv
  have hpos : 0 < (μ * ν - 1) * (b - c) := h.symm ▸
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hl)) hK
  exact sub_pos.mp (pos_of_mul_pos_right hpos hprod.le)

private theorem mixed_bound (hq : q ∈ Set.Icc 0 1) (x y s t : ℝ) :
    2 * (x * s + (1 - 2 * q) * y * t) ≤ x ^ 2 + y ^ 2 + s ^ 2 + t ^ 2 := by
  linarith only [sq_nonneg (x - s), sq_nonneg ((1 - 2 * q) * y - t), coeff_sq_le hq y]

private theorem gain_bound (hq : q ∈ Set.Icc 0 1) (hm : K - 1 ≤ μ) (hn : K - 1 ≤ ν)
    (huv : u ^ 2 + v ^ 2 = 1) (hbc : b ^ 2 + c ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1) :
    rating q x y s t - rating q u v b c +
      (K - 2) * ((x - u) ^ 2 + (y - v) ^ 2 + (s - b) ^ 2 + (t - c) ^ 2) ≤
    2 * ((K + b - μ * u) * (x - u) + ((1 - 2 * q) * (K + c) - μ * v) * (y - v) +
      (K + u - ν * b) * (s - b) + (K + (1 - 2 * q) * v - ν * c) * (t - c)) := by
  have h₁ := mul_le_mul_of_nonneg_right hm
    (add_nonneg (sq_nonneg (x - u)) (sq_nonneg (y - v)))
  have h₂ := mul_le_mul_of_nonneg_right hn
    (add_nonneg (sq_nonneg (s - b)) (sq_nonneg (t - c)))
  have h₃ := mixed_bound hq (x - u) (y - v) (s - b) (t - c)
  simp only [rating, show 8 * Real.sqrt (1 / 2) = K from rfl]
  linarith only [h₁, h₂, h₃, huv, hbc, hxy, hst,
    congrArg (μ * ·) huv, congrArg (μ * ·) hxy, congrArg (ν * ·) hbc, congrArg (ν * ·) hst]

/-- Global quadratic score loss, with no choice of signs imposed. -/
theorem Best.gap (h : Best q u v b c) (hq : q ∈ Set.Icc 0 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1) :
    (K - 2) * ((x - u) ^ 2 + (y - v) ^ 2 + (s - b) ^ 2 + (t - c) ^ 2) ≤
      rating q u v b c - rating q x y s t := by
  obtain ⟨huv, hbc, μ, ν, hm, hn, hu, hv, hb, hc⟩ := h
  have hg := gain_bound hq hm hn huv hbc hxy hst
  rw [hu, hv, hb, hc] at hg
  linarith only [hg]

theorem Best.maximal (h : Best q u v b c) (hq : q ∈ Set.Icc 0 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1) :
    rating q x y s t ≤ rating q u v b c :=
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr two_lt_K.le) (by positivity)).trans
    (h.gap hq hxy hst))

theorem Best.eq_of_ge (h : Best q u v b c) (hq : q ∈ Set.Icc 0 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1)
    (he : rating q u v b c ≤ rating q x y s t) :
    x = u ∧ y = v ∧ s = b ∧ t = c := by
  have hz := nonpos_of_mul_nonpos_right
    ((h.gap hq hxy hst).trans (sub_nonpos.mpr he)) (sub_pos.mpr two_lt_K)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [hz, sq_nonneg (x - u), sq_nonneg (y - v), sq_nonneg (s - b),
      sq_nonneg (t - c)]

/-- An a posteriori certificate for arbitrary unit vectors and approximate multipliers. -/
theorem residual (hq : q ∈ Set.Icc 0 1) (hm : K - 1 ≤ μ) (hn : K - 1 ≤ ν)
    (huv : u ^ 2 + v ^ 2 = 1) (hbc : b ^ 2 + c ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1) :
    (K - 2) * (rating q x y s t - rating q u v b c) ≤
      (K + b - μ * u) ^ 2 + ((1 - 2 * q) * (K + c) - μ * v) ^ 2 +
      (K + u - ν * b) ^ 2 + (K + (1 - 2 * q) * v - ν * c) ^ 2 := by
  have hg := gain_bound hq hm hn huv hbc hxy hst
  generalize K + b - μ * u = a, (1 - 2 * q) * (K + c) - μ * v = d,
    K + u - ν * b = e, K + (1 - 2 * q) * v - ν * c = f at hg ⊢
  linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr two_lt_K.le),
    sq_nonneg (a - (K - 2) * (x - u)), sq_nonneg (d - (K - 2) * (y - v)),
    sq_nonneg (e - (K - 2) * (s - b)), sq_nonneg (f - (K - 2) * (t - c))]

end TDCSG.Physics.ModeControl
