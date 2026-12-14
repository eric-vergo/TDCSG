/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverPath
public import TDCSG.Smoothing.Profiles

/-!
# Real exterior measurements and the algebraic cover
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

open Smoothing

/-- Normalized squared-distance logistic turn, in the chosen odds coordinate. -/
theorem fermi_logistic (R h r : ℝ) :
    fermi (Real.exp (-((r ^ 2 - R ^ 2) / h))) =
      (logisticTurns (· ^ 2) 1 1 R h r : ℂ) := by
  have he : 0 < Real.exp ((r ^ 2 - R ^ 2) / h) := Real.exp_pos _
  rw [fermi, Real.exp_neg, logisticTurns]
  norm_num
  norm_cast
  field_simp
  ring

/-- The exterior marking on the bisector of the centres `c ± d e/2`. -/
def mark (c e : ℂ) (d R u : ℝ) : ℂ :=
  c + e * (↑(Real.sqrt (R ^ 2 - d ^ 2 / 4 + u)) * Complex.I)

theorem mark_dist (c e : ℂ) (he : ‖e‖ = 1) (d R u : ℝ)
    (h : d ^ 2 / 4 ≤ R ^ 2) (hu : 0 < u) :
    dist (mark c e d R u) (c + e * (d / 2)) ^ 2 = R ^ 2 + u := by
  rw [mark, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, he, one_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith [Real.sq_sqrt (show 0 ≤ R ^ 2 - d ^ 2 / 4 + u by linarith)]

/-- Either sign of `d` gives the same point and the same normalized probe.
Continuation starts in the odds coordinate on this real exterior family. -/
theorem exterior (c e : ℂ) (he : ‖e‖ = 1) (d R u : ℝ)
    (h : d ^ 2 / 4 ≤ R ^ 2) (hu : 0 < u) :
    let r := dist (mark c e d R u) (c + e * (d / 2))
    R < r ∧ (Real.exp (-u) : ℂ) ≠ 0 ∧ ‖(Real.exp (-u) : ℂ)‖ < 1 ∧
      fermi (Real.exp (-u)) = (logisticTurns (· ^ 2) 1 1 R 1 r : ℂ) := by
  intro r
  have hr : r ^ 2 = R ^ 2 + u := mark_dist c e he d R u h hu
  refine ⟨?_, by exact_mod_cast (Real.exp_pos (-u)).ne', ?_, ?_⟩
  · have hr₀ : 0 ≤ r := dist_nonneg
    nlinarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  · rw [← fermi_logistic, hr, add_sub_cancel_left, div_one]

theorem fermi_relation (hd : ‖x‖ < 1) (D : ℕ) :
    fermi x ^ D = x ^ D * (1 - fermi x) ^ D := by
  have ha : 1 + x ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr (regular (a := -1) (by simp) hd).symm
  rw [← mul_pow]
  congr 1
  rw [fermi]
  field_simp
  ring

/-- Each unshifted logistic branch is attained by positive loops alone. -/
theorem unshifted (j : ZMod N) (hx : x ≠ 0) (hd : ‖x‖ < 1) :
    ∃ h : AnalyticAt ℂ (fun z ↦ fermi (stdAddChar j * z)) x,
      Transport N x (angle j) fermi (view N hx (fermi_analytic hd)) (view N hx h) := by
  have hn : stdAddChar j * x ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp ((norm_phase j).symm ▸ one_ne_zero)) hx
  have hm : ‖stdAddChar j * x‖ < 1 := by rwa [norm_mul, norm_phase, one_mul]
  have hf : AnalyticAt ℂ (fun z ↦ fermi (stdAddChar j * z)) x :=
    (fermi_analytic hm).comp (analyticAt_const.mul analyticAt_id)
  refine ⟨hf, ?_⟩
  rw [← view_rotate j hx hn (fermi_analytic hm) hf .rfl]
  exact transport N hx hd _ (fun _ ↦ fermi_analytic) hn (by rw [angle_exp]) hm

end

end TDCSG.Continuation.ThermalCover
