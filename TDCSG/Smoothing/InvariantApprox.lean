/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.InvariantNull

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Approximating twists and rotations on radial pieces

The targets are measure preservation under countable radial selection and under radial limits,
then measure preservation of each constant rotation from one twist irrational almost everywhere.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped CompactlySupported Topology

namespace TDCSG.Smoothing

variable {μ : Measure ℂ} {c : ℂ} {f : ℝ → ℝ}

/-- A measurable countable choice of measure-preserving maps, each preserving the distance
to the center, can depend on that distance. -/
theorem measurePreserving_radial_choice {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (a : ℝ → ι) (ha : Measurable a) (F : ι → ℂ → ℂ)
    (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (hr : ∀ i z, ‖F i z - c‖ = ‖z - c‖) :
    MeasurePreserving (fun z ↦ F (a ‖z - c‖) z) μ μ := by
  let A (i : ι) := {z : ℂ | a ‖z - c‖ = i}
  have hA (i : ι) : MeasurableSet (A i) :=
    (ha.comp (continuous_id.sub continuous_const).norm.measurable) (measurableSet_singleton i)
  let T (z : ℂ) := F (a ‖z - c‖) z
  have hpre (s : Set ℂ) : T ⁻¹' s = ⋃ i, A i ∩ F i ⁻¹' s := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, A, mem_ofPred_eq, T]
    exact ⟨fun hz ↦ ⟨_, rfl, hz⟩, by rintro ⟨i, hi, hz⟩; rwa [hi]⟩
  have hm : Measurable T := fun s hs ↦ by
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ (hA i).inter ((hF i).measurable hs)
  refine ⟨hm, ?_⟩
  ext s hs
  have hd (C : ι → Set ℂ) : Pairwise (Disjoint on fun i ↦ A i ∩ C i) := by
    intro i j hij
    refine disjoint_left.mpr fun z hz hw ↦ hij ?_
    exact hz.1.symm.trans hw.1
  have hsplit : s = ⋃ i, A i ∩ s := by
    ext z
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hz ↦ ⟨_, rfl, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  have hpiece (i : ι) : A i ∩ F i ⁻¹' s = F i ⁻¹' (A i ∩ s) := by
    ext z
    simp [A, hr]
  rw [Measure.map_apply hm hs, hpre, measure_iUnion (hd _) (fun i ↦
    (hA i).inter ((hF i).measurable hs))]
  conv_rhs => rw [hsplit, measure_iUnion (hd _) (fun i ↦ (hA i).inter hs)]
  congr 1
  funext i
  rw [hpiece, (hF i).measure_preimage ((hA i).inter hs).nullMeasurableSet]

/-- Measure preservation is closed under almost everywhere limits of radius-preserving maps
when the limit is measurable and preserves radii at every point. -/
theorem measurePreserving_of_tendsto_radial [IsLocallyFiniteMeasure μ]
    {F : ℕ → ℂ → ℂ} {T : ℂ → ℂ} (hF : ∀ n, MeasurePreserving (F n) μ μ)
    (hrF : ∀ n z, ‖F n z - c‖ = ‖z - c‖) (hm : Measurable T)
    (hrT : ∀ z, ‖T z - c‖ = ‖z - c‖)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun n ↦ F n z) atTop (𝓝 (T z))) :
    MeasurePreserving T μ μ := by
  have hmap : IsFiniteMeasureOnCompacts (μ.map T) := by
    constructor
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall c
    rw [Measure.map_apply hm hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono (t := closedBall c R) ?_)
      (isCompact_closedBall c R).measure_lt_top
    intro z hz
    simpa [mem_closedBall, dist_eq_norm, hrT] using hKR hz
  refine ⟨hm, Measure.ext_of_integral_eq_on_compactlySupported fun v ↦ ?_⟩
  rw [integral_map (f := fun z ↦ v z) hm.aemeasurable v.continuous.aestronglyMeasurable]
  obtain ⟨R, hR⟩ := v.hasCompactSupport.isBounded.subset_closedBall c
  let B := closedBall c R
  let C := ‖v.toBoundedContinuousFunction‖
  have hC (z : ℂ) : ‖v z‖ ≤ C := v.toBoundedContinuousFunction.norm_coe_le_norm z
  have hdom : Integrable (B.indicator (fun _ ↦ C)) μ :=
    (integrableOn_const (isCompact_closedBall c R).measure_ne_top).integrable_indicator
      isClosed_closedBall.measurableSet
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, ‖v (F n z)‖ ≤ B.indicator (fun _ ↦ C) z := by
    filter_upwards with z
    by_cases hz : z ∈ B
    · simpa only [indicator_of_mem hz] using hC (F n z)
    · have hnot : F n z ∉ tsupport (fun z ↦ v z) := fun h ↦ hz (by
        simpa [B, mem_closedBall, dist_eq_norm, hrF] using hR h)
      rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hnot, norm_zero]
  have hconv := tendsto_integral_of_dominated_convergence
    (F := fun n z ↦ v (F n z)) (f := fun z ↦ v (T z)) _ (fun n ↦
    (v.continuous.measurable.comp (hF n).measurable).aestronglyMeasurable) hdom hbound
    (hlim.mono fun z hz ↦ (v.continuous.tendsto _).comp hz)
  have he (n : ℕ) : (∫ z, v (F n z) ∂μ) = ∫ z, v z ∂μ := by
    rw [← integral_map (f := fun z ↦ v z) (hF n).measurable.aemeasurable
      v.continuous.aestronglyMeasurable,
      (hF n).map_eq]
  simp only [he] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

private noncomputable def firstIndex (P : ℕ → ℝ → Prop) (r : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, P n r then (Nat.find h).succ else 0

private theorem measurable_firstIndex (P : ℕ → ℝ → Prop)
    (hP : ∀ n, MeasurableSet {r | P n r}) : Measurable (firstIndex P) := by
  classical
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have he : firstIndex P ⁻¹' {0} = (⋃ i, {r | P i r})ᶜ := by
      ext r
      by_cases h : ∃ i, P i r
      · simp [firstIndex, h]
      · simpa [firstIndex, h] using not_exists.mp h
    rw [he]
    exact (MeasurableSet.iUnion hP).compl
  | succ n =>
    have he : firstIndex P ⁻¹' {n.succ} = {r | P n r} ∩ ⋂ i < n, {r | P i r}ᶜ := by
      ext r
      by_cases h : ∃ i, P i r
      · simp [firstIndex, h, Nat.find_eq_iff]
      · push Not at h
        simp [firstIndex, h]
    rw [he]
    exact (hP n).inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hP i).compl)

private theorem denseRange_turn_phase {t : ℝ} (ht : Irrational t) :
    ∀ u : Circle, (u : ℂ) ∈ closure (range (fun n : ℕ ↦ phase (n * t))) := by
  have hd : DenseRange (fun n : ℕ ↦ n • (t : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp <| AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using ht)
  intro u
  obtain ⟨v, hv⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective u
  rw [AddCircle.homeomorphCircle_apply] at hv
  let ψ (v : AddCircle (1 : ℝ)) : ℂ := (AddCircle.toCircle v : ℂ)
  have hψ : Continuous ψ := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have he : (fun n : ℕ ↦ phase (n * t)) =
      ψ ∘ (fun n : ℕ ↦ n • (t : AddCircle (1 : ℝ))) := by
    funext n
    simp only [ψ, Function.comp_apply, ← AddCircle.coe_nsmul, AddCircle.toCircle_apply_mk,
      div_one, nsmul_eq_mul, phase]
  rw [← hv, he, range_comp]
  exact image_closure_subset_closure_image hψ ⟨v, hd v, rfl⟩

private noncomputable def precision (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem precision_pos (k : ℕ) : 0 < precision k := by unfold precision; positivity

private theorem tendsto_precision : Tendsto precision atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Invariance under one measurable radial twist whose turn fraction is irrational
almost everywhere gives invariance under every rotation about its center. -/
theorem measurePreserving_rotation_of_ae_irrational [IsLocallyFiniteMeasure μ]
    (hf : Measurable f) (hμ : MeasurePreserving (twist c f) μ μ)
    (hi : ∀ᵐ z ∂μ, Irrational (f ‖z - c‖)) (u : Circle) :
    MeasurePreserving (rotation c u) μ μ := by
  classical
  let P (k n : ℕ) (r : ℝ) := dist (phase (n * f r)) (u : ℂ) < precision k
  have hP (k n : ℕ) : MeasurableSet {r | P k n r} :=
    measurableSet_lt ((continuous_phase.measurable.comp (measurable_const.mul hf)).dist
      measurable_const) measurable_const
  let G (i : ℕ) := (twist c f)^[i.pred]
  have hG (i : ℕ) (z : ℂ) : ‖G i z - c‖ = ‖z - c‖ := by simp [G, iterate_twist]
  apply measurePreserving_of_tendsto_radial
    (fun k ↦ measurePreserving_radial_choice _ (measurable_firstIndex _ (hP k)) G
      (fun i ↦ hμ.iterate i.pred) hG)
    (fun _ z ↦ hG _ z) (continuous_rotation c u).measurable (norm_rotation_sub c u)
  filter_upwards [hi] with z hz
  have hex (k : ℕ) : ∃ n, P k n ‖z - c‖ := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (denseRange_turn_phase hz u)
      (precision k) (precision_pos k)
    exact ⟨n, by simpa [P, dist_comm] using hn⟩
  have hbound (k : ℕ) :
      dist (phase ((firstIndex (P k) ‖z - c‖).pred * f ‖z - c‖)) (u : ℂ) < precision k := by
    simpa only [firstIndex, dite_eq_left (hex k), Nat.pred_succ] using Nat.find_spec (hex k)
  have hlim : Tendsto (fun k : ℕ ↦ phase ((firstIndex (P k) ‖z - c‖).pred * f ‖z - c‖))
      atTop (𝓝 (u : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_precision ε hε
    refine ⟨N, fun k hk ↦ (hbound k).trans ?_⟩
    simpa [dist_eq_norm, abs_of_pos (precision_pos k)] using hN k hk
  simpa only [G, iterate_twist, rotation] using tendsto_const_nhds.add (hlim.mul_const (z - c))

/-- Every measurable radial twist preserves a locally finite measure that is invariant under
all rotations about its center. -/
theorem measurePreserving_twist_of_rotations [IsLocallyFiniteMeasure μ]
    (hf : Measurable f) (hμ : ∀ u : Circle, MeasurePreserving (rotation c u) μ μ) :
    MeasurePreserving (twist c f) μ μ := by
  let q := TopologicalSpace.denseSeq ℝ
  let P (k n : ℕ) (r : ℝ) := dist (q n) (f r) < precision k
  have hP (k n : ℕ) : MeasurableSet {r | P k n r} :=
    measurableSet_lt (measurable_const.dist hf) measurable_const
  let G (i : ℕ) := twist c (fun _ ↦ q i.pred)
  have hG (i : ℕ) : MeasurePreserving (G i) μ μ :=
    hμ (Circle.exp (2 * Real.pi * q i.pred))
  refine measurePreserving_of_tendsto_radial (c := c)
    (fun k ↦ measurePreserving_radial_choice _ (measurable_firstIndex _ (hP k)) G hG
      (fun i z ↦ norm_twist_sub c (fun _ ↦ q i.pred) z))
    (fun k z ↦ norm_twist_sub c (fun _ ↦ q (firstIndex (P k) ‖z - c‖).pred) z)
    ?_ (norm_twist_sub c f) ?_
  · unfold twist
    exact measurable_const.add ((continuous_phase.measurable.comp
      (hf.comp (continuous_id.sub continuous_const).norm.measurable)).mul
      (measurable_id.sub_const _))
  · filter_upwards with z
    have hex (k : ℕ) : ∃ n, P k n ‖z - c‖ := by
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp
        (TopologicalSpace.denseRange_denseSeq ℝ (f ‖z - c‖)) (precision k) (precision_pos k)
      exact ⟨n, by simpa [P, q, dist_comm] using hn⟩
    classical
    have hlim : Tendsto (fun k ↦ q (firstIndex (P k) ‖z - c‖).pred)
        atTop (𝓝 (f ‖z - c‖)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_precision ε hε
      refine ⟨N, fun k hk ↦ lt_trans (b := precision k) ?_ ?_⟩
      · simpa only [P, firstIndex, dite_eq_left (hex k), Nat.pred_succ] using
          Nat.find_spec (hex k)
      · simpa [dist_eq_norm, abs_of_pos (precision_pos k)] using hN k hk
    simpa only [G, twist, Function.comp_apply] using tendsto_const_nhds.add
      (((continuous_phase.tendsto _).comp hlim).mul_const (z - c))

end TDCSG.Smoothing
