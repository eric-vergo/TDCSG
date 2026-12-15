/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.CriticalRadius.ReturnGapComplexity
import TDCSG.CriticalRadius.RestrictedCycleSeven
import TDCSG.CriticalRadius.SevenFrontier
import TDCSG.CriticalRadius.SevenUpper
import TDCSG.Supercritical.OtherOrders

/-!
# A six-switch return in the reduced sevenfold bridge
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.ReturnGapSeven

open FoldedWalk ProjectionHeight ActiveTriple

local notation "ζ" => zeta 7

/-- The folded displacement between the fifth and eleventh cuts in the bridge. -/
noncomputable def bridgeReturn : ℂ := word 7 [0, 6, 5, 4, 3, 1] 0

theorem word_bridge_return (z : ℂ) :
    word 7 [0, 6, 5, 4, 3, 1] z - z = bridgeReturn := by
  simp only [bridgeReturn, word_cons, word_nil, step_apply]
  ring

private theorem conj_zeta_sq : conj (ζ ^ 2) = ζ ^ 5 := by
  rw [map_pow, Seven.Coeffs.conj_zeta, ← pow_mul, show 6 * 2 = 7 + 5 by decide,
    pow_add, zeta_pow_order (by decide : 7 ≠ 0), one_mul]

private theorem conj_zeta_cube : conj (ζ ^ 3) = ζ ^ 4 := by
  rw [map_pow, Seven.Coeffs.conj_zeta, ← pow_mul, show 6 * 3 = 7 * 2 + 4 by decide,
    pow_add, pow_mul, zeta_pow_order (by decide : 7 ≠ 0), one_pow, one_mul]

local notation "θ" => (2 * Real.cos (2 * Real.pi / 7) : ℝ)

private theorem zeta_sq_re : (ζ ^ 2).re = θ ^ 2 / 2 - 1 := by
  have hunit : (ζ).re ^ 2 + (ζ).im ^ 2 = 1 := by
    simp only [sq, ← normSq_apply]
    rw [← Complex.sq_norm, FoldedWalk.zeta, Letter.norm_factor, one_pow]
  rw [pow_two, mul_re, Seven.Coeffs.zeta_re]
  rw [Seven.Coeffs.zeta_re] at hunit
  nlinarith

/-- A rational lower bound on the modulus of the exact bridge return. -/
theorem bridgeReturn_norm_lower : (23 / 50 : ℝ) < ‖bridgeReturn‖ := by
  have hre : bridgeReturn.re = θ - θ ^ 2 / 2 := by
    simp only [bridgeReturn, word_cons, word_nil, step_apply, pow_zero, pow_one, sub_zero, sub_re,
      one_re, ← Seven.Coeffs.conj_zeta, ← conj_zeta_sq, ← conj_zeta_cube, conj_re,
      Seven.Coeffs.zeta_re, zeta_sq_re]
    ring
  have hlow : 1.246 < θ := (by norm_num : (1.246 : ℝ) < 1.246979603717467).trans
    Seven.Coeffs.theta_bounds.1
  have hhigh : θ < 1.248 := Seven.Coeffs.theta_bounds.2.trans (by norm_num)
  have hsq := pow_le_pow_left₀ (show 0 ≤ θ by linarith) hhigh.le 2
  have h : (23 / 50 : ℝ) < bridgeReturn.re := by rw [hre]; linarith
  exact h.trans_le (re_le_norm _)

/-- Any mixed supporting triple in a repeated window with the bridge return
has radius below `1.56` at the stated upper budget. The displacement test is
invariant under rotating or reflecting the registration. -/
theorem radius_lt_of_bridgeReturn {p : ℂ} {R r : ℝ} {b s t : ℕ}
    (a : ActiveFrameRay 7 14 p R) (u : Fin 3 → Fin b)
    (hR : R ≤ 203 / 125) (hr : 0 ≤ r) (hu : (a.frame s).1 = (a.frame t).1)
    (hw : a.centerWord b s = a.centerWord b t)
    (hd : ‖(a.test t - a.test s) / 2‖ = ‖bridgeReturn‖)
    (hs : Supports (fun j ↦ a.test (s + u j)) r) :
    r < 39 / 25 := by
  have hg := a.support_sq_add_return_sq_le (by decide) hu hw u hr hs
  have hR₀ : 0 ≤ R := dist_nonneg.trans (mem_closedBall.mp (a.active s))
  have h₁ := pow_le_pow_left₀ hR₀ hR 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 23 / 50) bridgeReturn_norm_lower.le 2
  rw [hd] at hg
  exact (sq_lt_sq₀ hr (by norm_num)).mp (by linarith)

private theorem seven : Admissible 7 7 := by unfold Admissible; decide

private theorem mixed : Admissible 7 14 := by unfold Admissible; decide

/-- A seventh turn is still available at the disk of order fourteen, so the
mixed first radius inherits the sevenfold upper bound. -/
theorem firstRadius_mixed_le_restricted : firstRadius 7 14 ≤ 1.6235761558844 := by
  have hle : firstRadius 7 14 ≤ firstRadius 7 7 := by
    obtain ⟨p, hp, hi⟩ := hasInfinite_firstRadius seven
    refine (hasInfinite_iff_firstRadius_le mixed).mp ⟨p, hp, hi.mono ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, GG_le_of_dvd (by decide) (by decide) (by decide) (by decide) _ _ hg, rfl⟩
  refine hle.trans ?_
  rw [firstRadius_eq_criticalRadius]
  exact RestrictedCycle.criticalRadius_le_restricted

/-- A critical sevenfold limiting support cannot be registered in the specified
mixed return window. The constraint concerns this return window only. -/
theorem no_seven_limit_in_bridge_window {p q : ℂ} {b s t : ℕ}
    (a : ActiveFrameRay 7 14 p (firstRadius 7 14)) (u : Fin 3 → Fin b)
    (hu : (a.frame s).1 = (a.frame t).1) (hw : a.centerWord b s = a.centerWord b t)
    (hd : ‖(a.test t - a.test s) / 2‖ = ‖bridgeReturn‖)
    {a₇ : ActiveFrameRay 7 7 q (firstRadius 7 7)} {x : ReducedPair.Triple} {starts : ℕ → ℕ}
    (hx : Along a₇ starts x) (f : ℂ ≃ᵢ ℂ) :
    f ∘ x ≠ fun j ↦ a.test (s + u j) := by
  intro he
  have hs : Supports (fun j ↦ a.test (s + u j)) (firstRadius 7 7) := by
    intro c
    obtain ⟨j, hj⟩ := (hx.tight seven).1 (f.symm c)
    refine ⟨j, ?_⟩
    change firstRadius 7 7 ≤ dist (a.test (s + u j)) c
    rw [← congrFun he j, Function.comp_apply, ← f.apply_symm_apply c, f.dist_eq]
    exact hj
  have hl := radius_lt_of_bridgeReturn a u (firstRadius_mixed_le_restricted.trans (by norm_num))
    (zero_le_one.trans (one_lt_firstRadius seven).le) hu hw hd hs
  rw [firstRadius_eq_criticalRadius] at hl
  linarith [Seven.frontier_lt_criticalRadius]

end TDCSG.CriticalRadius.ReturnGapSeven

end
