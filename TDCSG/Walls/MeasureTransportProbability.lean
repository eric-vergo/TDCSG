/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.LocalHaarFive
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Dynamics.Ergodic.Action.Basic
import TDCSG.Walls.FoldStable

/-!
# Unique invariant probability and ergodicity at the fivefold threshold

For `r > 0`, write `D = closedUnion r` and `P = diskProbability r` for normalized area on `D`.

* `P` is invariant at every positive radius.
* `(∃! μ : Measure ℂ, IsProbabilityMeasure μ ∧ DiskInvariant r μ ∧ μ Dᶜ = 0) ↔ necklaceRadius 5 ≤ r`.
* `ErgodicSMul (GG 5 5 r r) ℂ P ↔ necklaceRadius 5 ≤ r`.
* Below the threshold, an open interval indexes pairwise distinct invariant probabilities
  carried by `D`, all absolutely continuous with respect to planar area.
-/

@[expose] public section

open Set Metric Filter MeasureTheory ProbabilityTheory TDCSG.Supercritical

namespace TDCSG.Five

variable {r : ℝ} {μ : Measure ℂ}

/-- Normalized area on the two closed disks, a probability for every positive radius. -/
noncomputable def diskProbability (r : ℝ) : Measure ℂ :=
  ProbabilityTheory.cond volume (closedUnion r)

/-- The area of the union is finite and positive at every positive radius. -/
theorem isProbabilityMeasure_diskProbability (hr : 0 < r) :
    IsProbabilityMeasure (diskProbability r) :=
  cond_isProbabilityMeasure_of_finite (volume_closedUnion_pos hr).ne'
    (volume_closedUnion_ne_top r)

/-- The area probability assigns no mass outside the disks. -/
theorem diskProbability_compl (r : ℝ) : diskProbability r (closedUnion r)ᶜ = 0 := by
  rw [diskProbability, cond_apply (isClosed_closedUnion r).measurableSet]
  simp

/-- Normalization preserves invariance. -/
theorem diskInvariant_diskProbability (r : ℝ) : DiskInvariant r (diskProbability r) :=
  fun g ↦ (diskInvariant_restrict_volume r g).smul_measure (volume (closedUnion r))⁻¹

/-- Above and at the threshold, every invariant probability on the disks is normalized area. -/
theorem DiskInvariant.eq_diskProbability [IsProbabilityMeasure μ] (h : DiskInvariant r μ)
    (hr : necklaceRadius 5 ≤ r) (hs : μ (closedUnion r)ᶜ = 0) : μ = diskProbability r := by
  simpa only [measure_univ, ENNReal.div_eq_inv_mul, mul_one, diskProbability,
    ProbabilityTheory.cond] using h.eq_smul_volume hr hs

/-- Conditioning on a Borel set invariant up to a null set preserves disk invariance. -/
theorem DiskInvariant.cond (h : DiskInvariant r μ) {A : Set ℂ} (hm : MeasurableSet A)
    (hi : ∀ g : GG 5 5 r r, g.val ⁻¹' A =ᵐ[μ] A) :
    DiskInvariant r (ProbabilityTheory.cond μ A) := by
  intro g
  have he := (h g).restrict_preimage hm
  rw [Measure.restrict_congr_set (hi g)] at he
  exact he.smul_measure (μ A)⁻¹

/-- Invariant Borel sets are null or conull, even allowing a separate null exception
for each element of the disk group. -/
theorem DiskInvariant.ergodicSMul [IsProbabilityMeasure μ] (h : DiskInvariant r μ)
    (hr : necklaceRadius 5 ≤ r) (hs : μ (closedUnion r)ᶜ = 0) :
    ErgodicSMul (GG 5 5 r r) ℂ μ := by
  refine (ergodicSMul_iff ..).mpr ⟨⟨fun g _ hA ↦ (h g).measure_preimage hA.nullMeasurableSet⟩, ?_⟩
  intro A hm hi
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_cases hz : μ A = 0
  · exact Or.inl hz
  right
  let := cond_isProbabilityMeasure hz
  have he : ProbabilityTheory.cond μ A = μ :=
    ((h.cond hm hi).eq_diskProbability hr (cond_absolutelyContinuous hs)).trans
      (h.eq_diskProbability hr hs).symm
  rw [← he, cond_apply hm]
  simp

/-- Below the threshold, invariant strict sublevel sets have a positive probability gap
between any two distinct levels in a nontrivial interval. -/
private theorem invariant_sublevels (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ δ > (0 : ℝ), ∃ A : ℝ → Set ℂ, (∀ t, MeasurableSet (A t)) ∧
      (∀ t, ∀ g : GG 5 5 r r, g.val ⁻¹' A t = A t) ∧
      ∀ s t, 0 ≤ s → s < t → t ≤ δ → 0 < diskProbability r (A t ∩ (A s)ᶜ) := by
  obtain ⟨f, hf, hi, p, δ, hδ, hs⟩ := stable_readout_segment hr hlt
  let A (t : ℝ) := {x | f x < t}
  refine ⟨δ, hδ, A, fun _ ↦ (isOpen_lt hf.continuous continuous_const).measurableSet,
    fun t g ↦ ?_, ?_⟩
  · ext x
    exact show f (g.val x) < t ↔ f x < t by rw [hi g.val g.property]
  intro s t h₀ hst ht
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  obtain ⟨hp, he⟩ := hs u ⟨h₀.trans hsu.le, hut.le.trans ht⟩
  let U := ball leftCenter r ∩ f ⁻¹' Ioo s t
  have ho : IsOpen U := isOpen_ball.inter (isOpen_Ioo.preimage hf.continuous)
  have hn : U.Nonempty := ⟨p + u, hp, by simpa only [mem_preimage, he] using
    (show u ∈ Ioo s t from ⟨hsu, hut⟩)⟩
  rw [diskProbability, cond_apply (isClosed_closedUnion r).measurableSet]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (volume_closedUnion_ne_top r))
    ((ho.measure_pos volume hn).trans_le (measure_mono ?_)).ne'
  rintro x ⟨hx, hsx, hxt⟩
  exact ⟨Or.inl (ball_subset_closedBall hx), hxt, not_lt.mpr hsx.le⟩

/-- A real interval of distinct invariant probabilities carried by the disks below the
necklace radius. Each is absolutely continuous with respect to planar area. -/
theorem diskInvariant_probability_family (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ δ > (0 : ℝ), ∃ P : ℝ → Measure ℂ, InjOn P (Ioo 0 δ) ∧
      ∀ t ∈ Ioo 0 δ, IsProbabilityMeasure (P t) ∧ DiskInvariant r (P t) ∧
        P t (closedUnion r)ᶜ = 0 ∧ P t ≪ volume := by
  obtain ⟨δ, hδ, A, hm, hi, hgap⟩ := invariant_sublevels hr hlt
  let := isProbabilityMeasure_diskProbability hr
  let P (t : ℝ) := ProbabilityTheory.cond (diskProbability r) (A t)
  have hne {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < δ) : P s ≠ P t := by
    have hz : P s (A s)ᶜ = 0 := by
      unfold P
      rw [cond_apply (hm s)]
      simp
    have hp : 0 < P t (A s)ᶜ :=
      cond_pos_of_inter_ne_zero (hm t) (hgap s t hs.le hst ht.le).ne'
    exact fun h ↦ hp.ne' (h ▸ hz)
  refine ⟨δ, hδ, P, ?_, ?_⟩
  · intro s hs t ht he
    exact le_antisymm (le_of_not_gt fun h ↦ hne ht.1 h hs.2 he.symm)
      (le_of_not_gt fun h ↦ hne hs.1 h ht.2 he)
  intro t ht
  have hp := (hgap 0 t le_rfl ht.1 ht.2.le).trans_le (measure_mono inter_subset_left)
  have hac : P t ≪ diskProbability r := cond_absolutelyContinuous
  exact ⟨cond_isProbabilityMeasure hp.ne', (diskInvariant_diskProbability r).cond (hm t)
    (fun g ↦ (hi t g).eventuallyEqSet), hac (diskProbability_compl r),
    hac.trans cond_absolutelyContinuous⟩

/-- The necklace radius is the sharp threshold for uniqueness of the invariant probability
carried by the closed disks. -/
theorem unique_diskInvariant_probability_iff (hr : 0 < r) :
    (∃! μ : Measure ℂ, IsProbabilityMeasure μ ∧ DiskInvariant r μ ∧ μ (closedUnion r)ᶜ = 0) ↔
      necklaceRadius 5 ≤ r := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨δ, hδ, P, hi, hP⟩ := diskInvariant_probability_family hr hlt
    obtain ⟨t, ht, ht'⟩ := exists_between hδ
    obtain ⟨s, hs, hst⟩ := exists_between ht
    have hs' : s ∈ Ioo 0 δ := ⟨hs, hst.trans ht'⟩
    have ht'' : t ∈ Ioo 0 δ := ⟨ht, ht'⟩
    obtain ⟨ps, is, es, -⟩ := hP s hs'
    obtain ⟨pt, it, et, -⟩ := hP t ht''
    exact hst.ne (hi hs' ht'' (h.unique ⟨ps, is, es⟩ ⟨pt, it, et⟩))
  · intro h
    refine ⟨diskProbability r, ⟨isProbabilityMeasure_diskProbability hr,
      diskInvariant_diskProbability r, diskProbability_compl r⟩, ?_⟩
    rintro μ ⟨hμ, hi, hs⟩
    exact hi.eq_diskProbability h hs

/-- The group action on normalized area becomes ergodic exactly at the same threshold. -/
theorem ergodicSMul_diskProbability_iff (hr : 0 < r) :
    ErgodicSMul (GG 5 5 r r) ℂ (diskProbability r) ↔ necklaceRadius 5 ≤ r := by
  let := isProbabilityMeasure_diskProbability hr
  refine ⟨fun h ↦ ?_, fun h ↦
    (diskInvariant_diskProbability r).ergodicSMul h (diskProbability_compl r)⟩
  by_contra! hlt
  obtain ⟨δ, hδ, A, hm, hi, hgap⟩ := invariant_sublevels hr hlt
  obtain ⟨t, ht, ht'⟩ := exists_between hδ
  have he := ((ergodicSMul_iff ..).mp h).2 (hm t) fun g ↦ (hi t g).eventuallyEqSet
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] at he
  exact he.elim ((hgap 0 t le_rfl ht ht'.le).trans_le (measure_mono inter_subset_left)).ne'
    ((hgap t δ ht.le ht' le_rfl).trans_le (measure_mono inter_subset_right)).ne'

end TDCSG.Five

end
