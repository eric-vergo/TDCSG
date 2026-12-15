/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ModeControlBasic
import Mathlib.Tactic

/-! # A unique maximizer on the product of unit circles -/

@[expose] public noncomputable section

namespace TDCSG.Physics.ModeControl

open MarkerTilt

variable {q u v b c x y : ℝ}

private theorem aligned (hx : K - 1 ≤ x) (huv : u ^ 2 + v ^ 2 = 1)
    (hmax : ∀ s t : ℝ, s ^ 2 + t ^ 2 = 1 → x * s + y * t ≤ x * u + y * v) :
    ∃ μ : ℝ, K - 1 ≤ μ ∧ μ * u = x ∧ μ * v = y := by
  let μ := Real.sqrt (x ^ 2 + y ^ 2)
  have hb : K - 1 ≤ μ := hx.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y]))
  have hp : 0 < μ := by linarith only [hb, two_lt_K]
  have he : μ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hw : (x / μ) ^ 2 + (y / μ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← he, div_self (by positivity)]
  have hh := hmax _ _ hw
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sq, ← sq, ← he, sq,
    mul_div_cancel_right₀ _ hp.ne'] at hh
  have hz : (μ * u - x) ^ 2 + (μ * v - y) ^ 2 ≤ 0 := by
    linarith only [he, mul_le_mul_of_nonneg_left hh hp.le, congrArg (μ ^ 2 * ·) huv]
  refine ⟨μ, hb, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [hz, sq_nonneg (μ * u - x), sq_nonneg (μ * v - y)]

/-- A unit quadruple maximizes the score precisely when both coefficient
vectors point along the corresponding unit vectors. -/
theorem best_iff (hq : q ∈ Set.Icc 0 1) :
    Best q u v b c ↔ u ^ 2 + v ^ 2 = 1 ∧ b ^ 2 + c ^ 2 = 1 ∧
      ∀ x y s t : ℝ, x ^ 2 + y ^ 2 = 1 → s ^ 2 + t ^ 2 = 1 →
        rating q x y s t ≤ rating q u v b c := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun _ _ _ _ ↦ h.maximal hq⟩, ?_⟩
  rintro ⟨huv, hbc, hmax⟩
  obtain ⟨μ, hm, hu, hv⟩ := aligned (y := (1 - 2 * q) * (K + c)) (lower hbc) huv (by
    intro x y hxy
    have h := hmax x y b c hxy hbc
    unfold rating at h
    unfold K
    linarith only [huv, hxy, h])
  obtain ⟨ν, hn, hb, hc⟩ := aligned (y := K + (1 - 2 * q) * v) (lower huv) hbc (by
    intro s t hst
    have h := hmax u v s t huv hst
    unfold rating at h
    unfold K
    linarith only [hbc, hst, h])
  exact ⟨huv, hbc, μ, ν, hm, hn, hu, hv, hb, hc⟩

private def circle : Set (ℝ × ℝ) := {w | w.1 ^ 2 + w.2 ^ 2 = 1}

private theorem compact_circle : IsCompact circle := by
  apply (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1))).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · rintro ⟨u, v⟩ (h : u ^ 2 + v ^ 2 = 1)
    have hu := abs_le.mp (abs_le_one h)
    have hv := abs_le.mp (abs_le_one (show v ^ 2 + u ^ 2 = 1 by rwa [add_comm]))
    exact ⟨⟨hu.1, hv.1⟩, hu.2, hv.2⟩

/-- Exactly one pair of maximizing unit vectors, even at the endpoints. -/
theorem existsUnique_best (hq : q ∈ Set.Icc 0 1) :
    ∃! z : ℝ × ℝ × ℝ × ℝ, Best q z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  let f (w : (ℝ × ℝ) × (ℝ × ℝ)) := rating q w.1.1 w.1.2 w.2.1 w.2.2
  have h₀ : circle.Nonempty := ⟨(1, 0), by norm_num [circle]⟩
  obtain ⟨⟨⟨u, v⟩, b, c⟩, ⟨huv, hbc⟩, hmax⟩ :=
    (compact_circle.prod compact_circle).exists_isMaxOn (h₀.prod h₀)
      (show ContinuousOn f _ from (show Continuous f by unfold f rating; fun_prop).continuousOn)
  have h : Best q u v b c := (best_iff hq).mpr ⟨huv, hbc, fun x y s t hxy hst ↦
    hmax (show ((x, y), s, t) ∈ circle ×ˢ circle from ⟨hxy, hst⟩)⟩
  refine ⟨(u, v, b, c), h, ?_⟩
  rintro ⟨x, y, s, t⟩ (g : Best q x y s t)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.eq_of_ge hq g.1 g.2.1 (g.maximal hq h.1 h.2.1)
  rfl

end TDCSG.Physics.ModeControl
