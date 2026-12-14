/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SeparationProfiles
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Excluding finite stationary laws by cutoff tests

The cutoff tests may have bounds that depend on the cutoff. The lower drift
has a fixed positive part and a negative part that moves outward.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace TDCSG.Smoothing.RandomTwist

variable {E : Type*}

/-- Mean after one letter, with (p) the weight of the first map. -/
def average (p : ℝ) (a b : E → E) (F : E → ℝ) (x : E) : ℝ :=
  p * F (a x) + (1 - p) * F (b x)

/-- The change in conditional mean during one step. -/
def drift (p : ℝ) (a b : E → E) (F : E → ℝ) (x : E) : ℝ :=
  average p a b F x - F x

/-- Where the clipped test is positive, taking a positive part after subtracting
a constant can only increase the drift. At every other point its drift is nonnegative. -/
theorem le_drift_posPart {p : ℝ} {a b : E → E} {F : E → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℝ) (x : E) :
    (if C < F x then drift p a b F x else 0) ≤
      drift p a b (fun y ↦ max (F y - C) 0) x := by
  by_cases hx : C < F x
  · have ha := mul_le_mul_of_nonneg_left (le_max_left (F (a x) - C) 0) hp
    have hb := mul_le_mul_of_nonneg_left (le_max_left (F (b x) - C) 0) (sub_nonneg.mpr hp')
    simp only [hx, ite_true, drift, average, max_eq_left (sub_nonneg.mpr hx.le)]
    linear_combination ha + hb
  · simp only [hx, ite_false, drift, average, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),
      sub_zero]
    exact add_nonneg (mul_nonneg hp (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr hp') (le_max_right _ _))

/-- Stationarity for the two-letter random action, as an equality of measures. -/
def Stationary [MeasurableSpace E] (p : ℝ) (a b : E → E) (μ : Measure E) : Prop :=
  ENNReal.ofReal p • μ.map a + ENNReal.ofReal (1 - p) • μ.map b = μ

/-- A sequence of bounded tests with fixed nonnegative lower drift up to
a uniformly bounded loss above the cutoff level. -/
structure CutoffTests [MeasurableSpace E] (p : ℝ) (a b : E → E) (u d : E → ℝ) where
  level_measurable : Measurable u
  weight_measurable : Measurable d
  weight_nonneg : ∀ x, 0 ≤ d x
  weight_bounded : ∃ D, ∀ x, ‖d x‖ ≤ D
  test : ℕ → E → ℝ
  test_measurable : ∀ n, Measurable (test n)
  test_bounded : ∀ n, ∃ D, ∀ x, ‖test n x‖ ≤ D
  loss : ℝ
  loss_nonneg : 0 ≤ loss
  lower : ∀ (n : ℕ) x, d x - (if (n : ℝ) ≤ u x then loss else 0) ≤ drift p a b (test n) x

section Measurable

variable [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {p : ℝ} {a b : E → E} {u d : E → ℝ}

private theorem integrable_of_bounded {F : E → ℝ} (hF : Measurable F)
    (h : ∃ D, ∀ x, ‖F x‖ ≤ D) : Integrable F μ := by
  obtain ⟨D, hD⟩ := h
  exact Integrable.of_bound hF.aestronglyMeasurable D (ae_of_all μ hD)

/-- A bounded measurable drift has zero integral under a finite stationary law. -/
theorem Stationary.integral_drift_eq_zero (hμ : Stationary p a b μ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : Measurable a) (hb : Measurable b)
    {F : E → ℝ} (hF : Measurable F) (hbd : ∃ D, ∀ x, ‖F x‖ ≤ D) :
    (∫ x, drift p a b F x ∂μ) = 0 := by
  have hmapA : Integrable F (μ.map a) := integrable_of_bounded hF hbd
  have hmapB : Integrable F (μ.map b) := integrable_of_bounded hF hbd
  have hA : Integrable (fun x ↦ F (a x)) μ := integrable_of_bounded (hF.comp ha) (by
    obtain ⟨D, hD⟩ := hbd
    exact ⟨D, fun x ↦ hD (a x)⟩)
  have hB : Integrable (fun x ↦ F (b x)) μ := integrable_of_bounded (hF.comp hb) (by
    obtain ⟨D, hD⟩ := hbd
    exact ⟨D, fun x ↦ hD (b x)⟩)
  have hstat := congrArg (fun ν : Measure E ↦ ∫ x, F x ∂ν) hμ
  change (∫ x, F x ∂(ENNReal.ofReal p • μ.map a +
    ENNReal.ofReal (1 - p) • μ.map b)) = _ at hstat
  rw [integral_add_measure (hmapA.smul_measure ENNReal.ofReal_ne_top)
    (hmapB.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp'),
    integral_map_of_stronglyMeasurable ha hF.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hb hF.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul] at hstat
  simp only [drift, average]
  rw [integral_sub (f := fun x ↦ p * F (a x) + (1 - p) * F (b x))
    ((hA.const_mul p).add (hB.const_mul (1 - p))) (integrable_of_bounded hF hbd),
    integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul, hstat,
    sub_self]

/-- The positive drift weight of a cutoff family vanishes almost everywhere
for every finite stationary law. -/
theorem CutoffTests.ae_weight_eq_zero (h : CutoffTests p a b u d)
    (hμ : Stationary p a b μ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : Measurable a) (hb : Measurable b) : d =ᵐ[μ] 0 := by
  let loss (n : ℕ) (x : E) := if (n : ℝ) ≤ u x then h.loss else 0
  have hm (n : ℕ) : Measurable (loss n) :=
    measurable_const.piecewise (measurableSet_le measurable_const h.level_measurable)
      measurable_const
  have hbdd (n : ℕ) (x : E) : ‖loss n x‖ ≤ h.loss := by
    simp only [loss]
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg h.loss_nonneg, h.loss_nonneg]
  have hd : Integrable d μ := integrable_of_bounded h.weight_measurable h.weight_bounded
  have hle (n : ℕ) : (∫ x, d x ∂μ) ≤ ∫ x, loss n x ∂μ := by
    let F := h.test n
    have hi : Integrable F μ := integrable_of_bounded (h.test_measurable n) (h.test_bounded n)
    have hiA : Integrable (fun x ↦ F (a x)) μ :=
      integrable_of_bounded ((h.test_measurable n).comp ha) (by
        obtain ⟨D, hD⟩ := h.test_bounded n
        exact ⟨D, fun x ↦ hD (a x)⟩)
    have hiB : Integrable (fun x ↦ F (b x)) μ :=
      integrable_of_bounded ((h.test_measurable n).comp hb) (by
        obtain ⟨D, hD⟩ := h.test_bounded n
        exact ⟨D, fun x ↦ hD (b x)⟩)
    have hl : Integrable (loss n) μ := integrable_of_bounded (hm n) ⟨_, hbdd n⟩
    have hle := integral_mono (hd.sub hl)
      (((hiA.const_mul p).add (hiB.const_mul (1 - p))).sub hi) (h.lower n)
    change (∫ x, d x - loss n x ∂μ) ≤ ∫ x, drift p a b (h.test n) x ∂μ at hle
    rw [integral_sub hd hl, hμ.integral_drift_eq_zero hp hp' ha hb
      (h.test_measurable n) (h.test_bounded n)] at hle
    exact sub_nonpos.mp hle
  have ht : Tendsto (fun n ↦ ∫ x, loss n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ h.loss)
      (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all μ (hbdd n)) (ae_of_all μ fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (u x)
    apply tendsto_const_nhds.congr' (f₂ := fun n ↦ loss n x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : u x < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    simp [loss, hlt.not_ge]
  exact (integral_eq_zero_iff_of_nonneg h.weight_nonneg hd).mp
    (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle)
      (integral_nonneg h.weight_nonneg))

end Measurable

section Topological

variable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {p : ℝ} {a b : E → E} {u d : E → ℝ}

/-- Both positively weighted maps preserve the topological support of a stationary law. -/
theorem Stationary.mapsTo_support (hμ : Stationary p a b μ) (hp : 0 < p) (hp' : p < 1)
    (ha : Continuous a) (hb : Continuous b) :
    MapsTo a μ.support μ.support ∧ MapsTo b μ.support μ.support := by
  have hmass (U : Set E) (hU : IsOpen U) :
      ENNReal.ofReal p * μ (a ⁻¹' U) + ENNReal.ofReal (1 - p) * μ (b ⁻¹' U) = μ U := by
    have he := congrArg (fun ν : Measure E ↦ ν U) hμ
    simpa only [add_apply, smul_apply, Measure.map_apply ha.measurable
      hU.measurableSet, Measure.map_apply hb.measurable hU.measurableSet, smul_eq_mul] using he
  constructor
  · intro x hx
    apply (nhds_basis_opens (a x)).mem_measureSupport.mpr
    intro U hU
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ ((hU.2.preimage ha).mem_nhds hU.1)
    rw [← hmass U hU.2]
    have hmul : 0 < ENNReal.ofReal p * μ (a ⁻¹' U) :=
      pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hp).ne' hpos.ne')
    exact hmul.trans_le le_self_add
  · intro x hx
    apply (nhds_basis_opens (b x)).mem_measureSupport.mpr
    intro U hU
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ ((hU.2.preimage hb).mem_nhds hU.1)
    rw [← hmass U hU.2]
    have hmul : 0 < ENNReal.ofReal (1 - p) * μ (b ⁻¹' U) :=
      pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp')).ne' hpos.ne')
    exact hmul.trans_le le_add_self

/-- A cutoff family excludes the support from every open set where its weight is positive. -/
theorem CutoffTests.disjoint_support [IsFiniteMeasure μ] (h : CutoffTests p a b u d)
    (hμ : Stationary p a b μ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : Continuous a)
    (hb : Continuous b) {U : Set E} (hU : IsOpen U) (hpos : ∀ x ∈ U, 0 < d x) :
    Disjoint U μ.support := by
  rw [Set.disjoint_left]
  intro x hx hs
  have hzero := h.ae_weight_eq_zero hμ hp hp' ha.measurable hb.measurable
  have hnull : μ U = 0 := by
    have hnot : ∀ᵐ y ∂μ, y ∉ U := by
      filter_upwards [hzero] with y hy hyU
      exact (hpos y hyU).ne' hy
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnot
  exact ((Measure.mem_support_iff_forall x).mp hs U (hU.mem_nhds hx)).ne' hnull

end Topological

/-- Cutoff tests exclude every nonzero finite stationary law for minimal radial twists. -/
theorem CutoffTests.eq_zero_of_smallTurns {μ : Measure ℂ} [IsFiniteMeasure μ]
    {p : ℝ} {f g : ℝ → ℝ} {level weight : ℂ → ℝ}
    (h : CutoffTests p (twist 0 f) (twist 1 g) level weight)
    (hμ : Stationary p (twist 0 f) (twist 1 g) μ) (hp : 0 < p) (hp' : p < 1)
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hpos : ∀ x ∈ U, 0 < weight x) : μ = 0 := by
  by_contra hn
  have hF : Forward f g μ.support :=
    hμ.mapsTo_support hp hp' (continuous_twist hcf 0) (continuous_twist hcg 1)
  have hd := hF.dense (Measure.nonempty_support hn) hcf hcg hif hig hf hg
  obtain ⟨x, hx, hs⟩ := dense_iff_inter_open.mp hd U hU hne
  exact (Set.disjoint_left.mp (h.disjoint_support hμ hp.le hp'.le
    (continuous_twist hcf 0) (continuous_twist hcg 1) hU hpos)) hx hs

/-- For squared-radius logistic twists, cutoff tests exclude stationary laws
with any finite mass, including singular ones. -/
theorem CutoffTests.eq_zero_of_logistic_sq_radius {μ : Measure ℂ} [IsFiniteMeasure μ]
    {p s t R T h k : ℝ} {m n : ℕ} {level weight : ℂ → ℝ}
    (hcut : CutoffTests p (twist 0 (logisticTurns (· ^ 2) s m R h))
      (twist 1 (logisticTurns (· ^ 2) t n T k)) level weight)
    (hμ : Stationary p (twist 0 (logisticTurns (· ^ 2) s m R h))
      (twist 1 (logisticTurns (· ^ 2) t n T k)) μ)
    (hp : 0 < p) (hp' : p < 1) (hs : |s| = 1) (ht : |t| = 1)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (hpos : ∀ x ∈ U, 0 < weight x) :
    μ = 0 := by
  have hmn : m ≠ 0 := by omega
  have hnn : n ≠ 0 := by omega
  have hsn : s ≠ 0 := abs_pos.mp (by rw [hs]; exact zero_lt_one)
  have htn : t ≠ 0 := abs_pos.mp (by rw [ht]; exact zero_lt_one)
  have hi : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) :=
    fun _ ha _ hb hab ↦ (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp hab
  exact hcut.eq_zero_of_smallTurns hμ hp hp'
    (continuous_logisticTurns (continuous_id.pow 2) hmn s R h)
    (continuous_logisticTurns (continuous_id.pow 2) hnn t T k)
    (injOn_logisticTurns hi hsn hmn hh.ne') (injOn_logisticTurns hi htn hnn hk.ne')
    (smallTurns_logisticTurns hs hm R h) (smallTurns_logisticTurns ht hn T k) hU hne hpos

end TDCSG.Smoothing.RandomTwist
