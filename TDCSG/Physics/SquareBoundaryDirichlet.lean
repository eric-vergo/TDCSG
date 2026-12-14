/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryDirichletSeries

/-!
# Natural line and pole lattice of the inverse-dimension series
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology

namespace Dirichlet

private theorem log_ne : (Real.log 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr six_log_pos.ne'

/-- Local inverse to the change of variable at an arbitrary boundary point. -/
private def inverse (s v : ℂ) : ℂ := s - Complex.log (v / arg s) / Real.log 6

private theorem right_inv {s v : ℂ} (hs : arg s ≠ 0) (hv : v ≠ 0) :
    arg (inverse s v) = v := by
  have he : -inverse s v * Real.log 6 =
      -s * Real.log 6 + Complex.log (v / arg s) := by
    rw [inverse, neg_sub, sub_mul, div_mul_cancel₀ _ log_ne]
    ring
  change (b : ℂ) * Complex.exp (-inverse s v * Real.log 6) = v
  rw [he, Complex.exp_add, Complex.exp_log (div_ne_zero hv hs), ← mul_assoc]
  exact mul_div_cancel₀ _ hs

/-- No meromorphic germ through any point on the line Re s = log(√20/6) / log 6. -/
theorem natural_line {s : ℂ} (hs : s.re = line) {F : ℂ → ℂ} (hf : MeromorphicAt F s) :
    ¬ F =ᶠ[𝓝[{z | line < z.re}] s] continuation := by
  intro he
  have hw := (arg_eq s).mpr hs
  have hw' : arg s ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hs' : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact line_neg.ne hs.symm
  have hi : inverse s (arg s) = s := by simp [inverse, div_self hw']
  have ha : AnalyticAt ℂ (inverse s) (arg s) := by
    have hl : AnalyticAt ℂ (fun v ↦ Complex.log (v / arg s)) (arg s) :=
      (analyticAt_id.div_const).clog (by simp [div_self hw'])
    exact analyticAt_const.sub hl.div_const
  let G (z : ℂ) := ((1 - base z)⁻¹ + tail z - F z / scale z) / (2 * z)
  have hg : MeromorphicAt G (inverse s (arg s)) := by
    rw [hi]
    have ht := (tail_series hw.le).2.meromorphicAt
    apply MeromorphicAt.fun_div _ (by fun_prop)
    apply MeromorphicAt.fun_sub _ (hf.fun_div (by unfold scale; fun_prop))
    exact MeromorphicAt.fun_add (by unfold base; fun_prop) ht
  have hc : Tendsto (inverse s) (𝓝[{v | ‖v‖ < 1}] (arg s)) (𝓝 s) := by
    simpa only [hi] using ha.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {v | ‖v‖ < 1}))
  have hv : ∀ᶠ v in 𝓝[{v | ‖v‖ < 1}] (arg s), v ≠ 0 :=
    (eventually_ne_nhds hw').filter_mono nhdsWithin_le_nhds
  have ht : Tendsto (inverse s) (𝓝[{v | ‖v‖ < 1}] (arg s)) (𝓝[{z | line < z.re}] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc, ?_⟩
    filter_upwards [hv, self_mem_nhdsWithin] with v hne hl
    exact (arg_lt _).mp ((congrArg norm (right_inv hw' hne)).trans_lt hl)
  apply no_signal_germ radial hw (hg.comp_analyticAt ha)
  filter_upwards [hv, he.comp_tendsto ht, hc.eventually (eventually_ne_nhds hs')] with v hne he' hn
  have hn' : scale (inverse s v) ≠ 0 := Complex.exp_ne_zero _
  simp only [Function.comp_apply, G] at he' ⊢
  rw [he', continuation, mul_div_cancel_left₀ _ hn', right_inv hw' hne,
    div_eq_iff (mul_ne_zero (by norm_num) hn)]
  ring

/-- A geometric pole of the continued series. -/
def point (j : ℤ) : ℂ := j * (2 * Real.pi * Complex.I) / Real.log 6

theorem pole_iff (s : ℂ) : base s = 1 ↔ ∃ j : ℤ, s = point j := by
  rw [base, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j, he⟩
    refine ⟨-j, ?_⟩
    rw [point, eq_div_iff log_ne, Int.cast_neg]
    linear_combination -he
  · rintro ⟨j, rfl⟩
    refine ⟨-j, ?_⟩
    rw [point, Int.cast_neg, neg_mul, div_mul_cancel₀ _ log_ne, neg_mul]

private theorem regular {s : ℂ} (hs : line < s.re) :
    AnalyticAt ℂ (fun z ↦ 2 * z * series signal (arg z) - tail z) s := by
  have ha := (arg_lt _).mpr hs
  have hm := (signal_series ha).2.comp (f := arg) (by unfold arg base; fun_prop)
  exact ((show AnalyticAt ℂ (fun z ↦ 2 * z) s by fun_prop).fun_mul hm).sub
    (tail_series ha.le).2

theorem analytic_off {s : ℂ} (hs : line < s.re) (hp : ∀ j, s ≠ point j) :
    AnalyticAt ℂ continuation s := by
  have hn : 1 - base s ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (pole_iff s).mp (by simpa)))
  have hg : AnalyticAt ℂ (fun z ↦ (1 - base z)⁻¹) s :=
    (show AnalyticAt ℂ (fun z ↦ 1 - base z) s by unfold base; fun_prop).inv hn
  unfold continuation
  have he (a b c : ℂ) : a - b + c = a - (b - c) := by ring
  simp_rw [he]
  exact (show AnalyticAt ℂ scale s by unfold scale; fun_prop).fun_mul (hg.sub (regular hs))

/-- Simple-pole test, including the normalization of the residue. -/
theorem residue (j : ℤ) :
    Tendsto (fun z ↦ (z - point j) * continuation z) (𝓝[≠] (point j))
      (𝓝 (scale (point j) / Real.log 6)) ∧ scale (point j) / (Real.log 6 : ℂ) ≠ 0 := by
  let s := point j
  have hb : base s = 1 := (pole_iff _).mpr ⟨j, rfl⟩
  have hs : line < s.re := by
    rw [← arg_lt, norm_arg, hb, norm_one, mul_one]
    exact b_lt
  have hd : HasDerivAt (fun z ↦ 1 - base z) (Real.log 6 : ℂ) s := by
    have h := (((hasDerivAt_id' s).neg.mul_const (Real.log 6 : ℂ)).cexp).const_sub (1 : ℂ)
    change HasDerivAt (fun z ↦ 1 - base z) (-(base s * (-1 * (Real.log 6 : ℂ)))) s at h
    simpa [hb] using h
  have hi := hd.tendsto_slope.inv₀ log_ne
  have hr := (regular hs).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {s}ᶜ))
  have ht : Tendsto (fun z ↦ z - s) (𝓝[≠] s) (𝓝 0) := by
    simpa using (tendsto_id.sub_const s).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ) (a := s))
  have ha : Continuous scale := by unfold scale; fun_prop
  have hl := ((ha.tendsto s).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))).mul
    (hi.sub (ht.mul hr))
  rw [zero_mul, sub_zero, ← div_eq_mul_inv] at hl
  refine ⟨hl.congr' ?_, div_ne_zero (Complex.exp_ne_zero _) log_ne⟩
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [slope_def_field, hb, sub_self, sub_zero, inv_div, continuation, div_eq_mul_inv]
  unfold s
  ring

end Dirichlet

end TDCSG.Physics.ActionReadout.Square.Census.Boundary
