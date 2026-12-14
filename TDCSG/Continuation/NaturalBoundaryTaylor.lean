/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.NaturalBoundarySeries
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A positive tail obstructs continuation

Each individual frequency would give a lower bound on the absolute Taylor sum
at a fixed positive displacement. Those lower bounds are unbounded.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.NaturalBoundary

noncomputable section

variable {a : ℝ} {s : ℂ} {f : ℂ → ℂ} {k : ℕ}

private theorem boundary_deriv (hs : s.re = a) (hf : AnalyticAt ℂ f s)
    (he : f =ᶠ[𝓝[{z | z.re < a}] s] jet a k 0) (j : ℕ) :
    iteratedDeriv j f s = jet a k j s := by
  have ha : AnalyticAt ℂ (iteratedDeriv j f) s := by
    induction j with
    | zero => simpa
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have : (𝓝[{z : ℂ | z.re < a}] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_re_lt]
    exact hs.le
  have hc := (continuousOn_jet a k j s hs.le).mono
    (show {z : ℂ | z.re < a} ⊆ {z | z.re ≤ a} from fun _ hz ↦ (show _ < a from hz).le)
  refine tendsto_nhds_unique_of_eventuallyEq ha.continuousAt.continuousWithinAt hc ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff] at he ⊢
  filter_upwards [he.eventually_nhds] with z hz hza
  have ht : f =ᶠ[𝓝 z] jet a k 0 :=
    ((isOpen_left a).eventually_mem hza).mp hz
  exact (ht.iteratedDeriv_eq j).trans (iteratedDeriv_jet a k j hza)

private theorem lower (hs : s.re = a)
    (hp : ∀ n, Complex.exp ((s - a) * freq (n + k)) = 1) (j n : ℕ) :
    freq (n + k) ^ j * Real.exp (-Real.sqrt (freq (n + k))) ≤ ‖jet a k j s‖ := by
  have ht (m : ℕ) : (term a j (m + k) s).re =
      freq (m + k) ^ j * Real.exp (-Real.sqrt (freq (m + k))) := by
    rw [term, sub_eq_add_neg, Complex.exp_add, hp m, one_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [← ht n, jet, Complex.re_tsum (summable_term hs.le j k)]
  refine (Complex.hasSum_re (summable_term hs.le j k).hasSum).summable.le_tsum n ?_
  intro m _
  rw [ht]
  have := freq_pos (m + k)
  positivity

/-- Any analytic germ admits a positive displacement where the absolute Taylor sum
bounds every exponential whose derivatives are dominated by the germ's derivatives. -/
theorem taylor_bound (hf : AnalyticAt ℂ f s) :
    ∃ h : ℝ, 0 < h ∧ ∃ B : ℝ, ∀ y : ℝ, 0 ≤ y →
      (∀ j : ℕ, y ^ j * Real.exp (-Real.sqrt y) ≤ ‖iteratedDeriv j f s‖) →
        Real.exp (h * y - Real.sqrt y) ≤ B := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨h, hh, hh'⟩ := exists_between hr
  have hd : DifferentiableOn ℂ f (Metric.ball s r) :=
    fun _ hz ↦ (hr' hz : AnalyticAt ℂ f _).differentiableAt.differentiableWithinAt
  have hm : s + (h : ℂ) ∈ Metric.ball s r := by
    simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have ht := (Complex.hasSum_taylorSeries_on_ball hd hm).summable.norm
  simp only [smul_eq_mul, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_natCast,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le] at ht
  refine ⟨h, hh, ∑' j : ℕ, (j.factorial : ℝ)⁻¹ * (h ^ j * ‖iteratedDeriv j f s‖),
    fun y _ hb ↦ ?_⟩
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (h * y)).mul_right (Real.exp (-Real.sqrt y))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, ← sub_eq_add_neg] at hexp
  rw [← hexp.tsum_eq]
  apply hexp.summable.tsum_le_tsum _ ht
  intro j
  calc
    _ = (j.factorial : ℝ)⁻¹ * (h ^ j * (y ^ j * Real.exp (-Real.sqrt y))) := by
      rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact hb j

private theorem large_term {h : ℝ} (hh : 0 < h) (B : ℝ) (k : ℕ) :
    ∃ n, B < Real.exp (h * freq (n + k) - Real.sqrt (freq (n + k))) := by
  have hy : Tendsto (fun n ↦ Real.sqrt (freq (n + k))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ))
      (by norm_num)).comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat k)))
  obtain ⟨n, hn, hn'⟩ := ((hy.eventually (eventually_ge_atTop (2 / h))).and
    ((Real.tendsto_exp_atTop.comp hy).eventually (eventually_gt_atTop B))).exists
  refine ⟨n, hn'.trans_le (Real.exp_le_exp.mpr ?_)⟩
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mp hn)
    (Real.sqrt_nonneg (freq (n + k)))
  change 2 * Real.sqrt (freq (n + k)) ≤ Real.sqrt (freq (n + k)) * h *
    Real.sqrt (freq (n + k)) at ht
  rw [mul_comm _ h, mul_assoc, ← sq, Real.sq_sqrt (freq_pos _).le] at ht
  linarith

/-- At an eventual phase of one, the series admits no analytic extension from the left. -/
theorem no_extension_of_phase (hs : s.re = a)
    (hp : ∀ n, Complex.exp ((s - a) * freq (n + k)) = 1) (hf : AnalyticAt ℂ f s) :
    ¬ f =ᶠ[𝓝[{z | z.re < a}] s] series a := by
  intro he
  let p : ℂ → ℂ := ∑ n ∈ Finset.range k, term a 0 n
  have ha : AnalyticAt ℂ (f - p) s :=
    hf.sub (Finset.analyticAt_sum _ fun n _ ↦ Differentiable.analyticAt
      (fun z ↦ (hasDerivAt_term a 0 n z).differentiableAt) s)
  have ht : (f - p) =ᶠ[𝓝[{z | z.re < a}] s] jet a k 0 := by
    filter_upwards [he, self_mem_nhdsWithin] with z hz hz'
    rw [Pi.sub_apply, hz, series_eq (le_of_lt hz') k]
    simp [p]
  obtain ⟨h, hh, B, hb⟩ := taylor_bound ha
  obtain ⟨n, hn⟩ := large_term hh B k
  refine hn.not_ge (hb _ (freq_pos _).le fun j ↦ ?_)
  rw [boundary_deriv hs ha ht]
  exact lower hs hp j n

end

end TDCSG.Continuation.NaturalBoundary
