/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TrigDistributionThin
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Existence of the small-value distribution

First average polynomials in the squared modulus. A continuous approximation of
the sublevel indicator differs substantially only on a narrow strip, whose
upper density tends to zero by `shell`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace TDCSG.Continuation.TrigDistribution

open Polynomial

private inductive SumOfWaves : (ℝ → ℂ) → Prop
  | atom (c : ℂ) (x : ℝ) : SumOfWaves (fun t ↦ c * wave x t)
  | add {f g : ℝ → ℂ} (hf : SumOfWaves f) (hg : SumOfWaves g) :
      SumOfWaves (fun t ↦ f t + g t)

private theorem SumOfWaves.const (c : ℂ) : SumOfWaves (fun _ ↦ c) := by
  simpa using SumOfWaves.atom c 0

private theorem SumOfWaves.continuous {f : ℝ → ℂ} (hf : SumOfWaves f) : Continuous f := by
  induction hf with
  | atom => fun_prop
  | add _ _ ih ik => exact ih.add ik

private theorem SumOfWaves.mul {f g : ℝ → ℂ} (hf : SumOfWaves f) (hg : SumOfWaves g) :
    SumOfWaves (fun t ↦ f t * g t) := by
  induction hf with
  | atom a x =>
    induction hg with
    | atom b y =>
      convert SumOfWaves.atom (a * b) (x + y) using 1
      funext t
      rw [wave_add]
      ring
    | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik

private theorem SumOfWaves.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i, SumOfWaves (f i)) : SumOfWaves (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SumOfWaves.const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem SumOfWaves.converges {f : ℝ → ℂ} (hf : SumOfWaves f) :
    ∃ z : ℂ, Tendsto (mean f) atTop (𝓝 z) := by
  induction hf with
  | atom a x =>
    by_cases hx : x = 0
    · subst x
      simp only [wave_zero, mul_one]
      exact ⟨a, tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono
        fun _ hL ↦ (mean_const _ hL).symm)⟩
    · exact ⟨_, ((tendsto_mean_wave hx).const_mul a).congr (fun L ↦ (mean_const_mul a _ L).symm)⟩
  | @add f g hf hg ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    refine ⟨_, (ha.add hb).congr (fun L ↦ ?_)⟩
    rw [mean, mean, mean, integral_add hf.continuous.integrableOn_Icc
      hg.continuous.integrableOn_Icc, add_div]

variable {n : ℕ}

private theorem poly_eval (a : Fin n → ℂ) (w : Fin n → ℝ) (p : ℝ[X]) :
    SumOfWaves (fun t ↦ ((p.eval (‖poly a w t‖ ^ 2) : ℝ) : ℂ)) := by
  have h : SumOfWaves (fun t ↦ ((‖poly a w t‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [norm_sq_poly]
    exact SumOfWaves.sum _ fun i ↦ SumOfWaves.sum _ fun j ↦ SumOfWaves.atom _ _
  induction p using Polynomial.induction_on with
  | C a => simpa only [eval_C] using SumOfWaves.const (a : ℂ)
  | add p q ih ik => simpa only [eval_add, Complex.ofReal_add] using ih.add ik
  | monomial m b ih =>
    rw [pow_succ, ← mul_assoc]
    simpa only [eval_mul, eval_X, Complex.ofReal_mul] using ih.mul h

private theorem approx_mean {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {u δ e L : ℝ} (hL : 0 < L)
    (h : ∀ t, ‖{s | ‖f s‖ < u}.indicator (fun _ ↦ (1 : ℂ)) t - g t‖ ≤
      e + {s | |‖f s‖ ^ 2 - u ^ 2| < δ}.indicator (fun _ ↦ (1 : ℝ)) t) :
    dist (frac f u L : ℂ) (mean g L) ≤
      e + frac (fun t ↦ ((‖f t‖ ^ 2 - u ^ 2 : ℝ) : ℂ)) δ L := by
  let U := {s | ‖f s‖ < u}
  let V := {s | |‖f s‖ ^ 2 - u ^ 2| < δ}
  have hU : MeasurableSet U := (isOpen_lt hf.norm continuous_const).measurableSet
  have hV : MeasurableSet V :=
    (isOpen_lt ((hf.norm.pow 2).sub continuous_const).abs continuous_const).measurableSet
  let μ := volume.restrict (Icc (-L) L)
  have he : Integrable (fun _ ↦ e) μ := integrableOn_const measure_Icc_lt_top.ne
  have hv : Integrable (V.indicator (fun _ ↦ (1 : ℝ))) μ :=
    IntegrableOn.indicator (integrableOn_const measure_Icc_lt_top.ne) hV
  have hu : Integrable (U.indicator (fun _ ↦ (1 : ℂ))) μ :=
    IntegrableOn.indicator (integrableOn_const measure_Icc_lt_top.ne) hU
  have hn := norm_integral_le_of_norm_le (he.add hv) (ae_of_all μ h)
  simp only [Pi.add_apply] at hn
  unfold μ at hn hu he hv
  rw [integral_sub hu hg.integrableOn_Icc, integral_add he hv, setIntegral_indicator hU,
    setIntegral_indicator hV, setIntegral_const, setIntegral_const, setIntegral_const,
    Complex.real_smul, mul_one, smul_eq_mul, smul_eq_mul, mul_one, volume_window hL] at hn
  rw [dist_eq_norm, frac, mean, Complex.ofReal_div, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L)]
  refine (div_le_div_of_nonneg_right hn (by positivity)).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : 2 * L ≠ 0)]
  simp only [frac, Complex.norm_real, Real.norm_eq_abs]
  exact le_rfl

private theorem approx_sublevel (a : Fin n → ℂ) (w : Fin n → ℝ)
    {u δ e : ℝ} (hu : 0 < u) (hδ : 0 < δ) (he : 0 < e) :
    ∃ g : ℝ → ℂ, SumOfWaves g ∧ ∀ t,
      ‖{s | ‖poly a w s‖ < u}.indicator (fun _ ↦ (1 : ℂ)) t - g t‖ ≤
        e + {s | |‖poly a w s‖ ^ 2 - u ^ 2| < δ}.indicator (fun _ ↦ (1 : ℝ)) t := by
  let M := ∑ i, ‖a i‖
  let r (x : ℝ) := min 1 (max 0 ((u ^ 2 - x) / δ))
  have hr : Continuous r := by unfold r; fun_prop
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (M ^ 2) r hr.continuousOn e he
  refine ⟨_, poly_eval a w p, fun t ↦ ?_⟩
  have hM : ‖poly a w t‖ ≤ M := by
    unfold poly
    exact (norm_sum_le _ _).trans (by simp [M])
  let x := ‖poly a w t‖ ^ 2
  have hx : x ∈ Icc 0 (M ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hM _⟩
  have h := abs_lt.mp (hp x hx)
  by_cases ht : ‖poly a w t‖ < u
  · rw [indicator_of_mem (show t ∈ {s | ‖poly a w s‖ < u} from ht), ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hx' : x < u ^ 2 := pow_lt_pow_left₀ ht (norm_nonneg _) (by decide)
    by_cases hv : |x - u ^ 2| < δ
    · rw [indicator_of_mem (show t ∈ {s | |‖poly a w s‖ ^ 2 - u ^ 2| < δ} from hv)]
      have hr₀ : 0 ≤ r x := le_min zero_le_one (le_max_left _ _)
      have hr₁ : r x ≤ 1 := min_le_left _ _
      change |1 - p.eval x| ≤ e + 1
      rw [abs_le]
      constructor <;> linarith
    · rw [indicator_of_notMem (show t ∉ {s | |‖poly a w s‖ ^ 2 - u ^ 2| < δ} from hv)]
      rw [abs_of_neg (sub_neg.mpr hx')] at hv
      have hr₁ : r x = 1 := min_eq_left (le_max_of_le_right ((le_div_iff₀ hδ).mpr (by linarith)))
      change |1 - p.eval x| ≤ e + 0
      rw [abs_le]
      constructor <;> linarith
  · rw [indicator_of_notMem (show t ∉ {s | ‖poly a w s‖ < u} from ht), zero_sub,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hx' : u ^ 2 ≤ x := pow_le_pow_left₀ hu.le (le_of_not_gt ht) _
    have hr₀ : r x = 0 := by
      unfold r
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hδ.le),
        min_eq_right zero_le_one]
    refine le_trans ?_ (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    exact (show |p.eval x| < e by simpa only [hr₀, sub_zero] using hp x hx).le

/-- Every positive sublevel has a limiting relative length. -/
theorem exists_density (hn : 0 < n) {a : Fin (n + 1) → ℂ} {w : Fin (n + 1) → ℝ}
    (ha : ∀ i, a i ≠ 0) (hw : Function.Injective w) {u : ℝ} (hu : 0 < u) :
    ∃ d ∈ Icc (0 : ℝ) 1, Tendsto (frac (poly a w) u) atTop (𝓝 d) := by
  let F (L : ℝ) := (frac (poly a w) u L : ℂ)
  have hc : Cauchy (map F atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
    have he : 0 < ε / 8 := by positivity
    obtain ⟨δ, hδ, hL⟩ := (eventually_mem_nhdsWithin.and (shell hn ha hw u _ he)).exists
    obtain ⟨g, hg, h⟩ := approx_sublevel a w hu (show 0 < δ from hδ) he
    obtain ⟨z, hz⟩ := hg.converges
    have hF : ∀ᶠ L in atTop, dist (F L) z < ε / 2 := by
      filter_upwards [hL, eventually_gt_atTop (0 : ℝ),
        Metric.tendsto_nhds.mp hz _ he] with L hl hpos ht
      refine lt_of_le_of_lt (dist_triangle _ (mean g L) _) ?_
      have h' : dist (F L) (mean g L) ≤ ε / 8 + ε / 8 :=
        (approx_mean (continuous_poly a w) hg.continuous hpos h).trans (add_le_add le_rfl hl)
      linarith
    refine ⟨Metric.ball z (ε / 2), hF, fun x hx y hy ↦ ?_⟩
    exact (dist_triangle_right x y z).trans_lt (by
      simpa only [add_halves] using add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))
  obtain ⟨z, hz⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hd : Tendsto (frac (poly a w) u) atTop (𝓝 z.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hz
  exact ⟨_, isClosed_Icc.mem_of_tendsto hd ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ hL ↦ frac_mem _ _ hL), hd⟩

theorem Estimate.distribution {A : ℝ} (h : Estimate A) : Distribution A := by
  intro n hn a w hw ha u hu
  obtain ⟨d, hd, ht⟩ := exists_density hn ha hw hu
  refine ⟨d, hd, ht, fun i ↦ ?_⟩
  rw [← ht.limsup_eq]
  exact h.limsup_le hn a hw hu i

end TDCSG.Continuation.TrigDistribution
