/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.NaturalBoundaryPath
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# A dyadic law on interior cuts

The normalized weights give an actual countable sum of endpoint powers.
The transfer theorem for completed exit transforms assumes the analytic remainder
formula in the strip and analyticity of the transform on its initial half-plane.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.NaturalBoundary

noncomputable section

variable {a L : ℝ} {s : ℂ}

/-- Interior cuts accumulating at the left endpoint. -/
def cut (n : ℕ) : ℝ := Real.exp (-freq n)

theorem cut_mem (n : ℕ) : cut n ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨Real.exp_pos _, ?_⟩
  have h : 1 < freq n := one_lt_pow₀ (by norm_num) (by omega)
  rw [cut, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (freq n)])

/-- Unnormalized mass on the logarithmic scale. -/
def weight (a : ℝ) (n : ℕ) : ℝ := Real.exp (-a * freq n - Real.sqrt (freq n))

def total (a : ℝ) : ℝ := ∑' n, weight a n

/-- The probability of the cut `cut n`, for `a ≥ 0`. -/
def mass (a : ℝ) (n : ℕ) : ℝ := weight a n / total a

theorem summable_weight (ha : 0 ≤ a) : Summable (weight a) := by
  have h : Summable (fun n ↦ term a 0 n 0) := summable_term (s := 0) (by simpa) 0 0
  unfold weight
  simpa [term, Complex.norm_exp] using h.norm

theorem total_pos (ha : 0 ≤ a) : 0 < total a :=
  (summable_weight ha).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem mass_pos (ha : 0 ≤ a) (n : ℕ) : 0 < mass a n :=
  div_pos (Real.exp_pos _) (total_pos ha)

theorem hasSum_mass (ha : 0 ≤ a) : HasSum (mass a) 1 := by
  have h : HasSum (mass a) (total a / total a) :=
    (summable_weight ha).hasSum.div_const (total a)
  rwa [div_self (total_pos ha).ne'] at h

/-- The endpoint moment of the normalized law. -/
def moment (a : ℝ) (s : ℂ) : ℂ :=
  ∑' n, (mass a n : ℂ) * (cut n : ℂ) ^ (-s)

/-- The power sum converges even on the proposed natural line. -/
theorem hasSum_moment (hs : s.re ≤ a) :
    HasSum (fun n ↦ (mass a n : ℂ) * (cut n : ℂ) ^ (-s)) (series a s / total a) := by
  have h : HasSum (fun n ↦ term a 0 n s) (series a s) :=
    (summable_term hs 0 0).hasSum
  refine (h.div_const (total a : ℂ)).congr_fun fun n ↦ ?_
  have hp := (cut_mem n).1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, cut, Real.log_exp, mass, weight, term, pow_zero, one_mul]
  push_cast
  rw [div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  ring

theorem moment_eq (hs : s.re ≤ a) : moment a s = series a s / total a :=
  (hasSum_moment hs).tsum_eq

/-- Continuous extensions of every derivative of the endpoint moment. -/
theorem continuous_extension_moment (ha : 0 ≤ a) (j : ℕ) :
    ∃ g, ContinuousOn g {s : ℂ | s.re ≤ a} ∧ EqOn g (iteratedDeriv j (moment a))
      {s | s.re < a} := by
  refine ⟨fun s ↦ jet a 0 j s / total a, (continuousOn_jet a 0 j).div
    continuousOn_const (fun _ _ ↦ Complex.ofReal_ne_zero.mpr (total_pos ha).ne'), ?_⟩
  intro z hz
  have he : moment a =ᶠ[𝓝 z] (fun s ↦ series a s / total a) := by
    filter_upwards [(isOpen_left a).eventually_mem hz] with w hw
    exact moment_eq (show w.re < a from hw).le
  rw [he.iteratedDeriv_eq j, iteratedDeriv_div_const, series, iteratedDeriv_jet a 0 j hz]

/-- The probability law already has a natural line for its endpoint moment. -/
theorem naturalLine_moment (ha : 0 ≤ a) : NaturalLine a (moment a) := by
  have he (z : ℂ) (hz : z.re ≤ a) :
      moment a z = (total a : ℂ)⁻¹ * series a z + 0 := by
    rw [moment_eq hz, div_eq_inv_mul, add_zero]
  have hn := (inv_ne_zero (Complex.ofReal_ne_zero.mpr (total_pos ha).ne'))
  have h := naturalLine_mul_add (a := a) (P := fun _ ↦ (total a : ℂ)⁻¹) (R := fun _ ↦ 0)
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ hn)
  refine ⟨fun z hz ↦ (h.analytic z hz).congr ?_, fun s hs f hf he' ↦ h.obstruction hs hf ?_⟩
  · filter_upwards [(isOpen_left a).eventually_mem hz] with w hw
    exact (he w (show w.re < a from hw).le).symm
  · filter_upwards [he', self_mem_nhdsWithin] with w hw hw'
    exact hw.trans (he w (show w.re < a from hw').le)

/-- The gamma factor in the single-cut endpoint decomposition at scale `L`. -/
def factor (L : ℝ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s / 2) * Complex.Gamma (1 + s) /
    (((2 * L : ℝ) : ℂ) ^ s * Complex.Gamma (1 + s / 2))

private theorem analyticAt_gamma (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gamma s := by
  have h : DifferentiableOn ℂ Complex.Gamma {z | 0 < z.re} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma _ fun n hn ↦ ?_).differentiableWithinAt
    have hz' : 0 < z.re := hz
    rw [hn, Complex.neg_re, Complex.natCast_re] at hz'
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hz'
  exact h.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ hs

theorem factor_regular (hL : 0 < L) (hs : -1 < s.re) :
    AnalyticAt ℂ (factor L) s ∧ factor L s ≠ 0 := by
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (show 2 * L ≠ 0 by positivity)
  have h₁ : 0 < (1 + s).re := by simp; linarith
  have h₃ : 0 < (1 + s / 2).re := by simp; linarith
  have hd := mul_ne_zero ((Complex.cpow_ne_zero_iff (y := s)).mpr (Or.inl h₂))
    (Complex.Gamma_ne_zero_of_re_pos h₃)
  refine ⟨?_, div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hπ))
    (Complex.Gamma_ne_zero_of_re_pos h₁)) hd⟩
  have hp : AnalyticAt ℂ (fun z ↦ (Real.pi : ℂ) ^ (z / 2)) s :=
    ((differentiable_id.div_const 2).const_cpow (.inl hπ)).analyticAt s
  have ht : AnalyticAt ℂ (fun z ↦ ((2 * L : ℝ) : ℂ) ^ z) s :=
    (differentiable_id.const_cpow (.inl h₂)).analyticAt s
  exact (hp.mul ((analyticAt_gamma h₁).comp (analyticAt_const.add analyticAt_id))).div
    (ht.mul ((analyticAt_gamma h₃).comp (f := fun z : ℂ ↦ 1 + z / 2)
      (analyticAt_const.add analyticAt_id.div_const))) hd

/-- Transfer from the normalized endpoint moment to a completed transform. Only the
overlap strip needs the factorization. The right boundary itself is excluded. -/
theorem naturalLine_of_endpoint {F R : ℂ → ℂ} (ha : 0 ≤ a) (hL : 0 < L)
    (hF : AnalyticOnNhd ℂ F {z | z.re < a}) (hR : AnalyticOnNhd ℂ R {z | -1 < z.re})
    (he : ∀ z : ℂ, -1 < z.re → z.re < a → F z = factor L z * moment a z + R z) :
    NaturalLine a F := by
  apply naturalLine_of_local hF
  intro s hs
  have hs' : -1 < s.re := by linarith
  obtain ⟨hC, hn⟩ := factor_regular hL hs'
  have ht := Complex.ofReal_ne_zero.mpr (total_pos ha).ne'
  have hp : AnalyticAt ℂ (fun z ↦ factor L z / total a) s := hC.div_const
  refine ⟨_, R, hp.meromorphicAt, ?_, (hR _ hs').meromorphicAt, ?_⟩
  · intro hz
    have hne := hp.continuousAt.eventually_ne (div_ne_zero hn ht)
    exact (hz.and (eventually_nhdsWithin_of_eventually_nhds hne)).exists.elim
      (fun _ h ↦ h.2 h.1)
  · rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hs']
      with z hz hz'
    rw [he z hz hz', moment_eq (show z.re < a from hz').le]
    ring

end

end TDCSG.Continuation.NaturalBoundary
