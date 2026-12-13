/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ParameterDisks
public import TDCSG.Continuation.Germ
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Affine pullbacks and analytic branches in a moving family

Pullback by a fixed word returns with the physical data. An independently
continued square root of a moving centre can change branch on the same loop.
-/

@[expose] public section

open Complex TDCSG.Family Filter Topology

namespace TDCSG.Continuation.DiskFamily

noncomputable section

variable {I T : Type*} [TopologicalSpace T] (F : DiskFamily I T)

theorem analytic_back (w : List I) (t : T) (y : ℂ) : AnalyticAt ℂ (F.back w t) y :=
  analyticAt_const.mul (analyticAt_id.sub analyticAt_const)

/-- Push a germ along the fixed affine formula to a specified endpoint. -/
def transport (w : List I) (t : T) {x y : ℂ} (h : F.eval w t x = y)
    (p : HolGerm x) : HolGerm y := by
  have he : F.back w t y = x := h ▸ F.back_eval w t x
  have ht : Tendsto (F.back w t) (𝓝 y) (𝓝 x) := he ▸ (F.analytic_back w t y).continuousAt
  refine ⟨p.val.compTendsto _ ht, ?_⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  exact ⟨_, AnalyticAt.comp (by rwa [he] : AnalyticAt ℂ f (F.back w t y))
    (F.analytic_back w t y), rfl⟩

theorem transport_return {s t : T} (hc : ∀ i, F.center i s = F.center i t)
    (hr : ∀ i, F.radius i s = F.radius i t) (hu : ∀ i, F.phase i s = F.phase i t)
    (w : List I) {x y : ℂ} (h : F.eval w s x = y) (p : HolGerm x) :
    F.transport w s h p = F.transport w t
      (by rw [← (F.return_of_data hc hr hu w (· < ·)).1]; exact h) p := by
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  apply HolGerm.ext
  change ((f ∘ F.back w s : ℂ → ℂ) : Germ (𝓝 y) ℂ) =
    ((f ∘ F.back w t : ℂ → ℂ) : Germ (𝓝 y) ℂ)
  rw [(F.return_of_data hc hr hu w (· < ·)).2.1]

/-- The moving centre completes a clockwise circle as the real parameter
runs from zero to π. -/
def movingCenter (t : ℝ) : ℂ := clockwiseSpinPhase t ^ 2

theorem continuous_movingCenter : Continuous movingCenter :=
  continuous_clockwiseSpinPhase.pow 2

/-- A local formula at the centre for a chosen square root. -/
def branch (t : ℝ) (z : ℂ) : ℂ :=
  clockwiseSpinPhase t * exp (log (z / movingCenter t) / 2)

private theorem center_ne (t : ℝ) : movingCenter t ≠ 0 :=
  pow_ne_zero _ (exp_ne_zero _)

theorem branch_value (t : ℝ) : branch t (movingCenter t) = clockwiseSpinPhase t := by
  simp [branch, div_self (center_ne t)]

theorem branch_analytic (t : ℝ) : AnalyticAt ℂ (branch t) (movingCenter t) := by
  have h : AnalyticAt ℂ (fun z ↦ z / movingCenter t) (movingCenter t) :=
    analyticAt_id.div_const
  exact analyticAt_const.mul ((h.clog (by simp [div_self (center_ne t)])).div_const).cexp

theorem branch_sq (t : ℝ) {z : ℂ} (hz : z ≠ 0) : branch t z ^ 2 = z := by
  rw [branch, mul_pow, ← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), exp_log (div_ne_zero hz (center_ne t))]
  exact mul_div_cancel₀ _ (center_ne t)

/-- A genuine chain of analytic continuations. Around each parameter, a
single analytic formula represents the moving germs throughout a neighborhood. -/
theorem branch_continuation (t : ℝ) :
    ∀ᶠ u in 𝓝 t, AnalyticAt ℂ (branch t) (movingCenter u) ∧
      branch t =ᶠ[𝓝 (movingCenter u)] branch u := by
  have h := (branch_analytic t).eventually_analyticAt
  have hc := continuous_movingCenter.continuousAt (x := t)
  have hn : branch t (movingCenter t) + clockwiseSpinPhase t ≠ 0 := by
    rw [branch_value, ← two_mul]
    exact mul_ne_zero (by norm_num) (exp_ne_zero _)
  filter_upwards [hc.eventually h, (((branch_analytic t).continuousAt.comp hc).add
    continuous_clockwiseSpinPhase.continuousAt).eventually_ne hn] with u hu he
  refine ⟨hu, ?_⟩
  have hu' : branch t (movingCenter u) + branch u (movingCenter u) ≠ 0 := by
    rw [branch_value]
    exact he
  filter_upwards [(hu.continuousAt.add (branch_analytic u).continuousAt).eventually_ne hu',
    eventually_ne_nhds (center_ne u)] with z hz hnz
  exact (eq_or_eq_neg_of_sq_eq_sq _ _
    ((branch_sq t hnz).trans (branch_sq u hnz).symm)).resolve_right
    (fun e ↦ hz (eq_neg_iff_add_eq_zero.mp e))

/-- The same physical parameter supports two different final germs. -/
theorem branch_change : movingCenter 0 = movingCenter Real.pi ∧
    ¬ (branch 0 =ᶠ[𝓝 (1 : ℂ)] branch Real.pi) := by
  refine ⟨by simp [movingCenter, clockwise_pi], fun h ↦ ?_⟩
  have he := h.eq_of_nhds
  norm_num [branch, movingCenter, clockwise_pi] at he

end

end TDCSG.Continuation.DiskFamily
