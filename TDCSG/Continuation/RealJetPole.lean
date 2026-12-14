/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealJetPeriodic
import Mathlib.Analysis.Analytic.Order

/-!
# Centered comparisons and Laurent coefficients

If the residues coincide, subtract the tables before evaluating the continued difference
at one. For arbitrary tables the residue itself supplies the missing coordinate.
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial Set Finset
open scoped Topology

namespace TDCSG.Continuation.RealJet

open StrideMellin

variable {N d : ℕ} [NeZero N] {a b : ZMod N → ℂ} {s : ℂ} {σ : ℝ}

private theorem centered_analytic (ha : (numerator a).eval 1 = 0) (s : ℂ) :
    AnalyticAt ℂ (series a) s := by
  apply PeriodicSeries.analyticAt_extension (NeZero.pos N) (periodic a) (.inl _)
  rw [PeriodicSeries.mean, ← numerator_one, ha, zero_div]

/-- The unmodified Mellin identity reaches every point of the open right half-plane
when the period sum is zero. -/
theorem centered_mellin (ha : (numerator a).eval 1 = 0) (hs : 0 < s.re) :
    mellin (ray N (numerator a)) s = Gamma s * series a s := by
  have hg : AnalyticOnNhd ℂ (Gamma * series a) {s | 0 < s.re} :=
    fun z hz ↦ (gamma_analytic z hz).mul (centered_analytic ha z)
  refine (bounds_centered N ha).analytic.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
    (show 1 < (2 : ℂ).re by norm_num)] with z hz
  exact ray_mellin _ hz

/-- Recovery for a centered table, including the value of its entire continuation at one. -/
theorem centered (hs : 0 < σ) (ha : (numerator a).eval 1 = 0)
    (hd : (numerator a).natDegree ≤ d)
    (hj : ∀ j < d, iteratedDeriv j (series a) (σ : ℂ) = 0) : a = 0 := by
  refine of_numerator_zero (ray_unique_centered N hs ha hd
    (jet_mul (gamma_analytic _ hs) (centered_analytic ha _) ?_ hj))
  filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
    (show 0 < (σ : ℂ).re from hs)] with z hz
  exact centered_mellin ha hz

omit [NeZero N] in
/-- Subtracting two period sums removes the constant Fourier mode. -/
theorem same_sum (ha : (numerator a).eval 1 = (numerator b).eval 1) :
    (numerator (a - b)).eval 1 = 0 := by
  simp only [numerator_one, Pi.sub_apply, sum_sub_distrib] at ha ⊢
  exact sub_eq_zero.mpr ha

/-- Away from one, one fewer reading suffices for fixed mean. -/
theorem fixed_mean (hs : 0 < σ) (hn : σ ≠ 1)
    (ha : (numerator a).eval 1 = (numerator b).eval 1)
    (hj : ∀ j < N - 1, iteratedDeriv j (series a) (σ : ℂ) =
      iteratedDeriv j (series b) (σ : ℂ)) : a = b :=
  sub_eq_zero.mp (centered hs (same_sum ha) (Nat.le_sub_one_of_lt (degree_lt _))
    (difference_jet (ofReal_ne_one.mpr hn) hj))

/-- Fixed mean and known final coefficient save two readings in total. -/
theorem fixed_last (hs : 0 < σ) (hn : σ ≠ 1)
    (ha : (numerator a).eval 1 = (numerator b).eval 1) (hl : a 0 = b 0)
    (hj : ∀ j < N - 2, iteratedDeriv j (series a) (σ : ℂ) =
      iteratedDeriv j (series b) (σ : ℂ)) : a = b :=
  sub_eq_zero.mp (centered hs (same_sum ha) (degree_last (sub_eq_zero.mpr hl))
    (difference_jet (ofReal_ne_one.mpr hn) hj))

/-- The analytic function whose Taylor data start with the residue. -/
def regular (a : ZMod N → ℂ) := PeriodicSeries.cleared N (fun i ↦ a i)

/-- The completed local coordinate product is entire. -/
theorem regular_analytic (a : ZMod N → ℂ) (s : ℂ) : AnalyticAt ℂ (regular a) s :=
  PeriodicSeries.analyticAt_cleared (NeZero.pos N) (periodic a) s

/-- Off the pole the filled function is the ordinary product. -/
theorem regular_eq (a : ZMod N → ℂ) (hs : s ≠ 1) :
    regular a s = (s - 1) * series a s := by
  rw [regular, PeriodicSeries.cleared, ite_eq_right hs, series,
    PeriodicSeries.extension_eq_quotient (NeZero.pos N) (periodic a) hs]

/-- A matched residue and `d` matched regular coefficients give a vanishing ordinary jet of
the entire difference. -/
theorem laurent_difference (hj : ∀ j < d + 1, iteratedDeriv j (regular a) 1 =
    iteratedDeriv j (regular b) 1) :
    (numerator (a - b)).eval 1 = 0 ∧ ∀ j < d, iteratedDeriv j (series (a - b)) 1 = 0 := by
  have h₀ := hj 0 (by omega)
  simp only [iteratedDeriv_zero, regular, PeriodicSeries.cleared, ite_true,
    PeriodicSeries.mean] at h₀
  have ha : (numerator (a - b)).eval 1 = 0 :=
    same_sum (by rw [numerator_one, numerator_one]; exact (div_left_inj₀ (NeZero.ne _)).mp h₀)
  have hg := centered_analytic ha
  have hF : AnalyticOnNhd ℂ (fun z ↦ regular a z - regular b z) univ :=
    fun z _ ↦ (regular_analytic _ z).fun_sub (regular_analytic _ z)
  have hG : AnalyticOnNhd ℂ ((fun z : ℂ ↦ z - 1) * series (a - b)) univ :=
    fun z _ ↦ (analyticAt_id.fun_sub analyticAt_const).mul (hg z)
  have he := hF.eq_of_eventuallyEq hG (z₀ := 2) (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hn : z ≠ 1 := by rintro rfl; simp at hz
    rw [regular_eq _ hn, regular_eq _ hn, ← mul_sub, Pi.mul_apply]
    exact congrArg ((z - 1) * ·) (((hasSum_series a hz).sub (hasSum_series b hz)).unique
      ((hasSum_series _ hz).congr_fun fun i ↦ by rw [Pi.sub_apply, sub_div])))
  refine ⟨ha, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg _)).mp ?_⟩
  have ho : ↑(d + 1 : ℕ) ≤ analyticOrderAt (fun z ↦ regular a z - regular b z) 1 := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF 1 trivial)).mpr
      fun i hi ↦ ?_
    rw [iteratedDeriv_fun_sub (regular_analytic _ _).contDiffAt
      (regular_analytic _ _).contDiffAt, hj i hi, sub_self]
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) 1 := analyticAt_id.fun_sub analyticAt_const
  rw [he, analyticOrderAt_mul hf (hg _),
    analyticOrderAt_id_sub_const_self, Nat.cast_add, Nat.cast_one, add_comm _ 1] at ho
  exact (ENat.add_le_add_iff_left (by simp)).mp ho

/-- At the pole use exactly `N` Laurent coefficients, starting with the residue. -/
theorem at_one (hj : ∀ j < N, iteratedDeriv j (regular a) 1 =
    iteratedDeriv j (regular b) 1) : a = b := by
  obtain ⟨ha, he⟩ := laurent_difference (d := N - 1) (a := a) (b := b)
    (by rwa [Nat.sub_add_cancel (NeZero.pos N)])
  exact sub_eq_zero.mp (centered zero_lt_one ha (Nat.le_sub_one_of_lt (degree_lt _))
    (by rwa [ofReal_one]))

end TDCSG.Continuation.RealJet
