/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerTail
public import TDCSG.Continuation.MahlerValueSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Infinite return sets on a power orbit
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Filter Polynomial
open scoped Topology

variable {b : ℕ} {r : ℚ[X]} {x y : ℝ}

/-- The complex series defines an analytic germ at zero. -/
theorem analyticAt_weighted (hb : 2 ≤ b) (hr : r.coeff 0 = 0) :
    AnalyticAt ℂ (weighted (A := ℂ) b r) 0 := by
  let U := Metric.ball (0 : ℂ) (1 / 2)
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨C, _, hC⟩ := exists_sample_bound (A := ℂ) hb hr
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hs : Summable (fun j : ℕ ↦ C * (1 / 2 : ℝ) ^ (j + 1)) := by
    simpa only [pow_succ', mul_assoc] using hg.summable.mul_left (C * (1 / 2))
  have hd : DifferentiableOn ℂ (weighted b r) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hs (fun j ↦ ?_) hU (fun j z hz ↦ ?_)
    · have hp : Differentiable ℂ (fun w : ℂ ↦ w ^ b ^ j) := differentiable_id.pow _
      exact (r.differentiable_aeval.comp hp).differentiableOn
    · exact hC (by norm_num) (by
        rw [← dist_zero_right]
        exact (Metric.mem_ball.mp hz).le) j
  exact hd.analyticOnNhd hU 0 (by simp [U])

private theorem ofReal_aeval (t : ℝ) (p : ℚ[X]) :
    (↑(aeval t p) : ℂ) = aeval (t : ℂ) p :=
  (aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) t p).symm

private theorem ofReal_weighted (b : ℕ) (r : ℚ[X]) (t : ℝ) :
    (↑(weighted b r t) : ℂ) = weighted b r (t : ℂ) := by
  simp only [weighted, Complex.ofReal_tsum, ofReal_aeval, Complex.ofReal_pow]

private theorem ofReal_eval₂ (P : (ℚ[X])[X]) (t u : ℝ) :
    (↑(P.eval₂ (aeval t).toRingHom u) : ℂ) = P.eval₂ (aeval (t : ℂ)).toRingHom (u : ℂ) := by
  simp only [eval₂_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (· * (u : ℂ) ^ j) (ofReal_aeval t (P.coeff j))

/-- A relation with infinitely many hits holds at every sample, even when the starting
point and offset are arbitrary real numbers. -/
theorem all_of_infinite_hits (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) {P : (ℚ[X])[X]}
    (hh : {j | P.eval₂ (aeval (x ^ b ^ j)).toRingHom (trail b r x y j) = 0}.Infinite) :
    ∀ k : ℕ, P.eval₂ (aeval (x ^ b ^ k)).toRingHom (trail b r x y k) = 0 := by
  let c : ℝ := y - weighted b r x
  let F (z : ℂ) : ℂ := P.eval₂ (aeval z).toRingHom ((c : ℂ) + weighted b r z)
  have hF : AnalyticAt ℂ F 0 := by
    simp only [F, eval₂_eq_sum_range]
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    have hj : AnalyticAt ℂ (fun z : ℂ ↦ aeval z (P.coeff j)) 0 :=
      analyticAt_id.aeval_polynomial (P.coeff j)
    exact hj.mul ((analyticAt_const.add (analyticAt_weighted hb hr)).pow j)
  let z (j : ℕ) : ℂ := (↑(x ^ b ^ j : ℝ) : ℂ)
  have hsample (j : ℕ) :
      F (z j) = (↑(P.eval₂ (aeval (x ^ b ^ j)).toRingHom (trail b r x y j)) : ℂ) := by
    have he : trail b r x y j = c + weighted b r (x ^ b ^ j) := by
      rw [← trail_weighted hb hr hx]
      simp only [trail, c]
      ring
    rw [he, ofReal_eval₂, Complex.ofReal_add, ofReal_weighted]
  have hz : Tendsto z atTop (𝓝 0) := by
    have hc : ContinuousAt Complex.ofReal 0 := Complex.continuous_ofReal.continuousAt
    change Tendsto (Complex.ofReal ∘ fun k : ℕ ↦ x ^ b ^ k) atTop (𝓝 (Complex.ofReal 0))
    exact hc.tendsto.comp (tendsto_powerOrbit hx hb)
  rcases hF.eventually_eq_zero_or_eventually_ne_zero with hzero | hnonzero
  · have htail : zeroTail b r x y P :=
      (hz.eventually hzero).mono fun j hj ↦ by simpa only [hsample, Complex.ofReal_eq_zero] using hj
    exact htail.all hb hx
  have hz' : Tendsto z atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, .of_forall fun j ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, z, Complex.ofReal_eq_zero]
      exact (pow_pos hx.1 _).ne'⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hz'.eventually hnonzero)
  have hsub : {j | P.eval₂ (aeval (x ^ b ^ j)).toRingHom (trail b r x y j) = 0} ⊆ Set.Iio K := by
    intro j hj
    change j < K
    refine not_le.mp fun h ↦ ?_
    exact hK j h (by simpa only [hsample, Complex.ofReal_eq_zero] using Set.mem_ofPred_eq.mp hj)
  exact (hh ((Set.finite_Iio K).subset hsub)).elim

/-- For a summand that is not a polynomial difference, each nonzero relation hits only
finitely many orbit samples. -/
theorem finite_hits_of_not_coboundary (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) {P : (ℚ[X])[X]} (hP : P ≠ 0)
    (hc : ¬ ∃ q : ℚ[X], r = q - q.comp (X ^ b)) :
    {j | P.eval₂ (aeval (x ^ b ^ j)).toRingHom (trail b r x y j) = 0}.Finite := by
  by_contra hh
  have htail : zeroTail b r x y P := .of_forall (all_of_infinite_hits hb hr hx hh)
  exact hc (htail.coboundary hb hx hP)

end TDCSG.Continuation.Mahler
