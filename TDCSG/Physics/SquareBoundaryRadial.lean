/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundarySeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Irrational rotation and reduction to radial means
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology

/-- Directions testing the positive even harmonics. -/
def step : Circle := (turn ^ 2)⁻¹

theorem step_value : (step : ℂ) = ⟨-3 / 5, -4 / 5⟩ := by
  have hs : (rho : ℂ) ^ 2 = 20 := by exact_mod_cast rho_sq
  rw [step, Circle.coe_inv_eq_conj, Circle.coe_pow]
  change conj ((zeta / rho) ^ 2) = _
  rw [div_pow, hs]
  apply Complex.ext
  · rw [Complex.conj_re, Complex.div_re]
    norm_num [zeta, sq, Complex.normSq_apply]
  · rw [Complex.conj_im, Complex.div_im]
    norm_num [zeta, sq, Complex.normSq_apply]

theorem step_infinite {n : ℕ} (hn : 0 < n) : step ^ n ≠ 1 := by
  intro h
  have he : (step : ℂ) ^ n = 1 := by rw [← Circle.coe_pow, h, Circle.coe_one]
  have hi : IsIntegral ℤ (step : ℂ) := .of_pow hn (by rw [he]; exact isIntegral_one)
  have hj : IsIntegral ℤ (conj (step : ℂ)) := .of_pow hn (by
    rw [← map_pow, he, map_one]
    exact isIntegral_one)
  obtain ⟨k, hk⟩ := (hi.add hj).mem_range_ratCast_iff.mp
    ⟨-6 / 5, by push_cast; apply Complex.ext <;> norm_num [step_value]⟩
  have hr := congrArg Complex.re hk
  norm_num [step_value] at hr
  have h₁ : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith)
  have h₂ : k < (-1 : ℤ) := by exact_mod_cast (show (k : ℝ) < -1 by linarith)
  omega

theorem dense_step (N : ℕ) : DenseRange (fun n : ℕ ↦ step ^ (N + n)) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨x, hx⟩ := e.surjective step
  rw [AddCircle.homeomorphCircle_apply] at hx
  have ho : addOrderOf x = 0 := by
    by_contra h
    apply step_infinite (Nat.pos_of_ne_zero h)
    rw [← hx, ← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero, AddCircle.toCircle_zero]
  have hd := e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ho) e.continuous
  have ht : DenseRange (fun n : ℕ ↦ step ^ n) := by
    rw [← denseRange_zpow_iff_pow]
    simpa [Function.comp_def, e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
      hx] using hd
  let m := Homeomorph.mulLeft (step ^ N)
  simpa [m, Function.comp_def, pow_add] using m.surjective.denseRange.comp ht m.continuous

theorem near_step (w : Circle) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ dist (step ^ n) w < r ∧ step ^ n ≠ w := by
  obtain ⟨j, hj⟩ := (dense_step 1).exists_dist_lt w hr
  rw [dist_comm] at hj
  by_cases h : step ^ (1 + j) = w
  · obtain ⟨k, hk⟩ := (dense_step (1 + j + 1)).exists_dist_lt w hr
    refine ⟨_, by omega, (dist_comm _ _).trans_lt hk, ?_⟩
    rw [← h, add_assoc (1 + j), pow_add]
    intro he
    exact step_infinite (show 0 < 1 + k by omega) (mul_left_cancel (he.trans (mul_one _).symm))
  · exact ⟨1 + j, by omega, hj, h⟩

/-- Nonzero radial means suffice. This statement depends only on the two explicit triangles. -/
def Radial : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Tendsto
    (fun t : ℝ ↦ (1 - (t : ℂ)) * series signal (t * ((step ^ n : Circle) : ℂ)))
    (𝓝[<] 1) (𝓝 0)

theorem no_signal_germ (h : Radial) {w : ℂ} (hw : ‖w‖ = 1) {F : ℂ → ℂ}
    (hf : MeromorphicAt F w) : ¬ F =ᶠ[𝓝[{u | ‖u‖ < 1}] w] series signal := by
  intro he
  rw [EventuallyEq, eventually_nhdsWithin_iff] at he
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp hf.eventually_analyticAt).and he.eventually_nhds)
  let p : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  obtain ⟨n, hn, hd, hne⟩ := near_step p hr
  let v : ℂ := (step ^ n : Circle)
  obtain ⟨ha, hb⟩ := hball (show dist v w < r from hd)
  have hc := (ha (fun e ↦ hne (Subtype.ext e))).continuousAt
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) * v) (𝓝[<] 1) (𝓝 v) := by
    have ht : Continuous (fun t : ℝ ↦ (t : ℂ) * v) := by fun_prop
    simpa using (ht.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have ht' : Tendsto (fun t : ℝ ↦ 1 - (t : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ ↦ 1 - (t : ℂ)) := by fun_prop
    simpa using (ht.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  apply h n hn
  have ht'' := ht'.mul (hc.tendsto.comp ht)
  rw [zero_mul] at ht''
  apply ht''.congr'
  filter_upwards [ht.eventually hb, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht₁ ht₂
  have hm : ‖(t : ℂ) * v‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₂.1.le, show ‖v‖ = 1 from
      Circle.norm_coe _, mul_one]
    exact ht₂.2
  exact congrArg (fun y ↦ (1 - (t : ℂ)) * y) (ht₁ hm)

/-- A meromorphic continuation of the actual dimensions would continue the angular signal. -/
theorem no_chart_germ (h : Radial) {z : ℂ} (hz : rho * ‖z‖ = 1) {F : ℂ → ℂ}
    (hf : MeromorphicAt F z) : ¬ F =ᶠ[𝓝[{u | rho * ‖u‖ < 1}] z] chart := by
  intro he
  let w := (rho : ℂ) * z
  let g (v : ℂ) := v / rho
  have hr : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_pos.ne'
  have heq : g w = z := mul_div_cancel_left₀ _ hr
  have hi (v : ℂ) : (rho : ℂ) * g v = v := mul_div_cancel₀ _ hr
  have hg : AnalyticAt ℂ g w := analyticAt_id.div_const
  have ht : Tendsto g (𝓝[{v | ‖v‖ < 1}] w) (𝓝[{u | rho * ‖u‖ < 1}] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact heq ▸ hg.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rwa [← norm_scale, hi]
  have ha : MeromorphicAt (fun u ↦ (F u - series residual u - pole u) * 30720) (g w) := by
    rw [heq]
    exact ((hf.fun_sub (residual_series (residual_domain hz.le)).2.meromorphicAt).fun_sub
      (pole_meromorphic z)).fun_mul (by fun_prop)
  apply no_signal_germ h ((norm_scale z).trans hz) (ha.comp_analyticAt hg)
  filter_upwards [he.comp_tendsto ht] with v hv
  simp only [Function.comp_apply, chart] at hv ⊢
  rw [hv, hi]
  ring

end TDCSG.Physics.ActionReadout.Square.Census.Boundary
