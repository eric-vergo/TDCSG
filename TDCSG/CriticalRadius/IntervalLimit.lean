/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalTransport
import TDCSG.CriticalRadius.IntervalAnchors
import TDCSG.CriticalRadius.IntervalInwardCutoff

/-!
# Stabilization of integrated interval component weights

The omitted reciprocal weight is uniformly small for large truncation bounds. At zero the
finite components have bounded size, so the intercepts of the truncated integrals stabilize.
The tally and the stabilized truncation then have the same affine integral near zero.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter MeasureTheory Set Topology
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}

private theorem weight_nonneg (t : ℝ) (v : ι × ℝ) : 0 ≤ G.weight t v := by
  classical
  unfold weight
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Truncation can only decrease the reciprocal component weight. -/
theorem truncated_le_weight (M : ℕ) (t : ℝ) (v : ι × ℝ) :
    G.truncated M t v ≤ G.weight t v := by
  classical
  unfold truncated
  split_ifs
  · exact le_rfl
  · exact G.weight_nonneg t v

private theorem weight_sub_truncated_le (hD : G.WeakInward D) (M : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) (x : ℝ)
    (hfin : ((G.deform D t).comp ((G.deform D t).edges 0) (i, x)).Finite) :
    (G.deform D t).weight 0 (i, x) - (G.deform D t).truncated M 0 (i, x) ≤
      (Icc (G.lo i) (G.hi i)).indicator (fun _ : ℝ ↦ ((M : ℝ) + 1)⁻¹) x := by
  classical
  by_cases hactive : (G.deform D t).Active 0 (i, x)
  · have hx : x ∈ Icc (G.lo i) (G.hi i) := by
      simp only [Active, deform, add_zero, sub_zero] at hactive
      exact ⟨(le_add_of_nonneg_right (mul_nonneg ht (hD.lo i))).trans hactive.1,
        hactive.2.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
          (hD.hi i)))⟩
    rw [indicator_of_mem hx]
    by_cases hsmall : (G.deform D t).Small 0 (i, x) M
    · simp only [truncated, ite_eq_left hsmall, sub_self]
      positivity
    · have hcard : M + 1 ≤ ((G.deform D t).comp ((G.deform D t).edges 0) (i, x)).ncard :=
        Nat.succ_le_of_lt (lt_of_not_ge fun h ↦ hsmall ⟨hfin, h⟩)
      have hcard' : (M : ℝ) + 1 ≤
          (((G.deform D t).comp ((G.deform D t).edges 0) (i, x)).ncard : ℝ) := by
        exact_mod_cast hcard
      simp only [truncated, ite_eq_right hsmall, weight, ite_eq_left hactive, sub_zero]
      exact inv_anti₀ (by positivity) hcard'
  · have hweight : (G.deform D t).weight 0 (i, x) = 0 := by simp [weight, hactive]
    simp only [truncated, hweight, ite_self, sub_self]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _

variable [Finite κ]

section

variable [Finite ι]

private theorem exists_truncated_eq_weight (t : ℝ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, G.truncated M t = G.weight t := by
  classical
  obtain ⟨M₀, hM₀⟩ := G.exists_uniform_bound_finite_components t
  refine ⟨M₀, fun M hM ↦ funext fun v ↦ ?_⟩
  by_cases hfinite : (G.comp (G.edges t) v).Finite
  · have hsmall : G.Small t v M := ⟨hfinite, (hM₀ v hfinite).trans hM⟩
    simp [truncated, hsmall]
  · have hcard : (G.comp (G.edges t) v).ncard = 0 := Set.Infinite.ncard hfinite
    have hweight : G.weight t v = 0 := by simp [weight, hcard]
    simp [truncated, hweight]

/-- The reciprocal component weight is integrable at every deformation parameter. -/
theorem WeakInward.integrable_weight_deform {G : IntervalSystem ι κ}
    (hD : G.WeakInward D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (t : ℝ) (i : ι) :
    Integrable (fun x ↦ (G.deform D t).weight 0 (i, x)) := by
  obtain ⟨M, hM⟩ := (G.deform D t).exists_truncated_eq_weight 0
  rw [← hM M le_rfl]
  exact (hD.hasMovingIntegral_truncated_deform ha i M).integrable t

/-- Integrability of the reciprocal component weight for strictly inward velocities. -/
theorem integrable_weight_deform (hD : G.Inward D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (t : ℝ) (i : ι) : Integrable (fun x ↦ (G.deform D t).weight 0 (i, x)) :=
  hD.weak.integrable_weight_deform ha t i

/-- At each parameter, the reciprocal component weight of a label is integrable. -/
theorem integrable_weight (hD : G.Velocity D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (t : ℝ) (i : ι) : Integrable (fun x ↦ G.weight t (i, x)) := by
  simpa only [hD.weight_deform] using G.integrable_weight_deform hD.inward ha t i

end

variable [Fintype ι]

private theorem integral_gap_le (hD : G.WeakInward D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (M : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hfin : ∀ v, ((G.deform D t).comp ((G.deform D t).edges 0) v).Finite) :
    (∑ i, ∫ x : ℝ, (G.deform D t).weight 0 (i, x)) -
      (∑ i, ∫ x : ℝ, (G.deform D t).truncated M 0 (i, x)) ≤
      (∑ i, max (G.hi i - G.lo i) 0) * ((M : ℝ) + 1)⁻¹ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw := hD.integrable_weight_deform ha t i
  have hm := (hD.hasMovingIntegral_truncated_deform ha i M).integrable t
  have hb : Integrable ((Icc (G.lo i) (G.hi i)).indicator (fun _ ↦ ((M : ℝ) + 1)⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have h := integral_mono (hw.sub hm) hb fun x ↦
    G.weight_sub_truncated_le hD M ht i x (hfin _)
  rwa [integral_sub' hw hm, integral_indicator_const _ measurableSet_Icc,
    smul_eq_mul, Real.volume_real_Icc] at h

private theorem eventually_sum_integral_eq {f : ι → ℝ → ℝ → ℝ}
    (hf : ∀ i, HasMovingIntegral D (f i)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i, ∫ x, f i t x) =
      (∑ i, ∫ x, f i 0 x) + t * D (∑ i, ∫ x, f i 0 x) := by
  filter_upwards [eventually_all.2 fun i ↦ (hf i).eventually_integral_eq] with t ht
  simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum, map_sum]

variable [LinearOrder κ]

/-- If components are finite under positive uniform erosion and positive weakly inward
deformation, one truncation bound captures the full integral for all small positive deformations. -/
theorem WeakInward.eventually_integral_weight_eq_truncated_deform {G : IntervalSystem ι κ}
    (hD : G.WeakInward D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite)
    (hdef : ∀ t > 0, ∀ v, ((G.deform D t).comp ((G.deform D t).edges 0) v).Finite) :
    ∃ M : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∑ i, ∫ x : ℝ, (G.deform D t).weight 0 (i, x)) =
        ∑ i, ∫ x : ℝ, (G.deform D t).truncated M 0 (i, x) := by
  choose cutoff hcutoff using hD.kept_deform_cutoff ha hfin
  obtain ⟨g, hg, hgm, htest⟩ := G.exists_hasMovingIntegral_tally_of_cutoff D cutoff
  let W (t : ℝ) := ∑ i, ∫ x : ℝ, (G.deform D t).weight 0 (i, x)
  let T (M : ℕ) (t : ℝ) := ∑ i, ∫ x : ℝ, (G.deform D t).truncated M 0 (i, x)
  let A := ∑ i, ∫ x : ℝ, g 0 (i, x)
  let C := ∑ i, max (G.hi i - G.lo i) 0
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  have hW : ∀ᶠ t in 𝓝[>] (0 : ℝ), W t = A + t * D A := by
    filter_upwards [(eventually_sum_integral_eq hgm).filter_mono nhdsWithin_le_nhds, hpos,
      eventually_all.2 hcutoff] with t hgt ht hcut
    have heq := hg t hcut
    have htest' := htest t
    rw [heq] at hgt htest'
    rw [(G.deform D t).integral_tallyWith_eq_integral_weight G.prior ha
      (hdef t ht) htest'] at hgt
    exact hgt
  have hT (M : ℕ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), T M t = T M 0 + t * D (T M 0) :=
    (eventually_sum_integral_eq fun i ↦ hD.hasMovingIntegral_truncated_deform ha i M).filter_mono
      nhdsWithin_le_nhds
  have haffine (a b : ℝ) :
      Tendsto (fun t : ℝ ↦ a + t * b) (𝓝[>] 0) (𝓝 a) := by
    have h : ContinuousAt (fun t : ℝ ↦ a + t * b) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    simpa only [zero_mul, add_zero] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 A) := (haffine A (D A)).congr' (EventuallyEq.symm hW)
  have hTlim (M : ℕ) : Tendsto (T M) (𝓝[>] 0) (𝓝 (T M 0)) :=
    (haffine (T M 0) (D (T M 0))).congr' (EventuallyEq.symm (hT M))
  have hlower (M : ℕ) : T M 0 ≤ A := by
    refine le_of_tendsto_of_tendsto (hTlim M) hWlim (Eventually.of_forall fun t ↦ ?_)
    exact Finset.sum_le_sum fun i _ ↦
      integral_mono ((hD.hasMovingIntegral_truncated_deform ha i M).integrable t)
        (hD.integrable_weight_deform ha t i)
        (fun x ↦ (G.deform D t).truncated_le_weight M 0 (i, x))
  have hupper (M : ℕ) : A - T M 0 ≤ C * ((M : ℝ) + 1)⁻¹ :=
    le_of_tendsto (hWlim.sub (hTlim M)) <| hpos.mono fun t ht ↦
      G.integral_gap_le hD ha M ht.le (hdef t ht)
  obtain ⟨M₀, hM₀⟩ := (G.deform D 0).exists_truncated_eq_weight 0
  have hstable (M : ℕ) (hM : M₀ ≤ M) : T M 0 = T M₀ 0 := by
    simp only [T, hM₀ M hM, hM₀ M₀ le_rfl]
  have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hlimit : Tendsto (fun M : ℕ ↦ C * ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul C
  have hz : A - T M₀ 0 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlimit <|
      (eventually_ge_atTop M₀).mono fun M hM ↦ hstable M hM ▸ hupper M
  have heq : A = T M₀ 0 := le_antisymm (sub_nonpos.mp hz) (hlower M₀)
  refine ⟨M₀, ?_⟩
  filter_upwards [hW, hT M₀] with t hw ht
  change W t = T M₀ t
  rw [hw, ht, heq]

/-- For strictly inward velocities, finiteness after positive uniform erosion suffices. -/
theorem eventually_integral_weight_eq_truncated_deform
    (hD : G.Inward D) (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite) :
    ∃ M : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∑ i, ∫ x : ℝ, (G.deform D t).weight 0 (i, x)) =
        ∑ i, ∫ x : ℝ, (G.deform D t).truncated M 0 (i, x) :=
  hD.weak.eventually_integral_weight_eq_truncated_deform ha hfin fun _ ht ↦
    hD.finite_comp_deform hfin ht

/-- When all components are finite at positive parameters, a single truncation bound
captures the full integral for all sufficiently small positive parameters. -/
theorem eventually_integral_weight_eq_truncated (hD : G.Velocity D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite) :
    ∃ M : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∑ i, ∫ x : ℝ, G.weight t (i, x)) = ∑ i, ∫ x : ℝ, G.truncated M t (i, x) := by
  simpa only [hD.weight_deform, hD.truncated_deform] using
    G.eventually_integral_weight_eq_truncated_deform hD.inward ha hfin

end TDCSG.CriticalRadius.IntervalSystem
