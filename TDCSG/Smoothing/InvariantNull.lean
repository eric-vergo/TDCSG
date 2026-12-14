/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Minimality
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Null circles for common invariant measures

The targets are:
* Common locally finite invariant measures for the normalized density hypotheses have no atoms.
* An atomless, locally finite measure preserved by a radial twist injective in its turn fraction on
  positive radii gives measure zero to every circle about a distinct center.
* Consequently the turns of each twist are irrational almost everywhere for a common invariant
  measure.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TDCSG.Smoothing

variable {μ : Measure ℂ} {f g : ℝ → ℝ}

/-- Common invariant measures for dense radial twists have no atoms. -/
theorem nullSingletonClass_of_measurePreserving_twists [IsLocallyFiniteMeasure μ]
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g)
    (hμf : MeasurePreserving (twist 0 f) μ μ) (hμg : MeasurePreserving (twist 1 g) μ μ) :
    NullSingletonClass μ := by
  constructor
  intro p
  by_contra hp
  let S := {z : ℂ | μ {z} = μ {p}}
  have hstay {c : ℂ} {a : ℝ → ℝ} (ha : MeasurePreserving (twist c a) μ μ) :
      MapsTo (twist c a) S S := by
    intro z hz
    have hpre : (twist c a) ⁻¹' {twist c a z} = {z} := by
      ext w
      simp [twist_injective c a |>.eq_iff]
    simpa [S, ← ha.measure_preimage (measurableSet_singleton _).nullMeasurableSet, hpre] using hz
  apply not_finiteOnBalls_of_injOn hcf hcg hif hig hf hg ⟨hstay hμf, hstay hμg⟩ ⟨p, rfl⟩
  intro x R
  by_contra hi
  let e := Set.Infinite.natEmbedding _ hi
  have he (n : ℕ) : μ {(e n : ℂ)} = μ {p} := (e n).property.1
  have hdis : Pairwise (Disjoint on fun n : ℕ ↦ ({(e n : ℂ)} : Set ℂ)) := by
    intro i j hij
    simpa using fun h : (e i : ℂ) = e j ↦ hij (e.injective (Subtype.ext h))
  have htop : μ (⋃ n : ℕ, {(e n : ℂ)}) = ∞ := by
    rw [measure_iUnion hdis (fun _ ↦ measurableSet_singleton _)]
    simp [he, ENNReal.tsum_const_eq_top_of_ne_zero hp]
  have hsub : (⋃ n : ℕ, {(e n : ℂ)}) ⊆ closedBall x R := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    rw [mem_singleton_iff.mp hn]
    exact mem_closedBall.mpr (by simpa [dist_eq_norm] using (e n).property.2)
  exact (isCompact_closedBall x R).measure_ne_top (top_unique (htop ▸ measure_mono hsub))

private theorem countable_rational_on_sphere {c x : ℂ} {R : ℝ}
    (hxc : x ≠ c) (hf : InjOn f (Ioi 0)) :
    {z ∈ sphere x R | ¬ Irrational (f ‖z - c‖)}.Countable := by
  let A (q : ℚ) := {z ∈ sphere x R | 0 < ‖z - c‖ ∧ f ‖z - c‖ = q}
  have hfin (q : ℚ) : (A q).Finite := by
    rcases (A q).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · simp [he]
    refine (sphere_inter_sphere_finite hxc R ‖p - c‖).subset fun z hz ↦ ⟨hz.1, ?_⟩
    rw [mem_sphere, dist_eq_norm]
    exact hf hz.2.1 hp.2.1 (hz.2.2.trans hp.2.2.symm)
  refine Countable.mono ?_ ((countable_singleton c).union
    (countable_iUnion fun q ↦ (hfin q).countable))
  intro z hz
  by_cases hzc : z = c
  · exact Or.inl hzc
  obtain ⟨q, hq⟩ := not_not.mp hz.2
  exact Or.inr (mem_iUnion.mpr ⟨q, hz.1, norm_pos_iff.mpr (sub_ne_zero.mpr hzc), hq.symm⟩)

private theorem injective_iterate_of_irrational {c z : ℂ}
    (hz : z ≠ c) (hi : Irrational (f ‖z - c‖)) :
    Function.Injective (fun n : ℕ ↦ (twist c f)^[n] z) := by
  intro n m hn
  change (twist c f)^[n] z = (twist c f)^[m] z at hn
  simp only [iterate_twist, add_right_inj, mul_left_inj' (sub_ne_zero.mpr hz)] at hn
  by_contra hne
  have hdiff : (↑n : ℝ) - ↑m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have he : phase (((n : ℝ) - m) * f ‖z - c‖) = 1 := by
    rw [sub_mul]
    apply mul_right_cancel₀ (b := phase ((m : ℝ) * f ‖z - c‖)) (by
      exact norm_ne_zero_iff.mp (by simp))
    rw [← phase_add, sub_add_cancel, one_mul, hn]
  obtain ⟨k, hk⟩ := phase_eq_one_iff.mp he
  have hdiff' : (↑(↑n - ↑m : ℤ) : ℝ) ≠ 0 := by simpa using hdiff
  have hir : Irrational ((↑(↑n - ↑m : ℤ) : ℝ) * f ‖z - c‖) :=
    irrational_intCast_mul_iff.mpr ⟨fun h ↦ hdiff' (by rw [h, Int.cast_zero]), hi⟩
  apply hir
  exact ⟨k, by push_cast; exact hk.symm⟩

/-- A twist preserving an atomless locally finite measure makes circles about any other center
null provided its turn fraction is injective on positive radii. -/
theorem measure_sphere_eq_zero_of_measurePreserving_twist
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {c x : ℂ} (hxc : x ≠ c) (R : ℝ) (hf : InjOn f (Ioi 0))
    (hμ : MeasurePreserving (twist c f) μ μ) : μ (sphere x R) = 0 := by
  let s := sphere x R
  let b := closedBall c (R + dist x c)
  have hsb : s ⊆ b := fun z hz ↦ by
    apply mem_closedBall.mpr
    calc
      dist z c ≤ dist z x + dist x c := dist_triangle ..
      _ = R + dist x c := by rw [mem_sphere.mp hz]
  have hpre : twist c f ⁻¹' b = b := by
    ext z
    simp [b, dist_eq_norm]
  have hres : MeasurePreserving (twist c f) (μ.restrict b) (μ.restrict b) := by
    simpa only [hpre] using hμ.restrict_preimage (s := b) isClosed_closedBall.measurableSet
  let : IsFiniteMeasure (μ.restrict b) :=
    ⟨by simpa [b] using (isCompact_closedBall c (R + dist x c)).measure_lt_top (μ := μ)⟩
  have hrec := hres.conservative.ae_mem_imp_frequently_image_mem
    (isClosed_sphere (x := x) (ε := R)).measurableSet.nullMeasurableSet
  have hrat := (countable_rational_on_sphere hxc hf (R := R)).measure_zero (μ := μ.restrict b)
  have hc := (measure_singleton (μ := μ.restrict b) c)
  have hzero : ∀ᵐ z ∂μ.restrict b, z ∉ s := by
    filter_upwards [hrec, measure_eq_zero_iff_ae_notMem.mp hrat,
      measure_eq_zero_iff_ae_notMem.mp hc] with z hz hzir hzc hzs
    have hzi : Irrational (f ‖z - c‖) := by
      by_contra h
      exact hzir ⟨hzs, h⟩
    have hnc : z ≠ c := hzc
    let A := {n : ℕ | (twist c f)^[n] z ∈ s}
    have hsub : A ⊆ (fun n : ℕ ↦ (twist c f)^[n] z) ⁻¹'
        (sphere x R ∩ sphere c ‖z - c‖) := by
      intro n hn
      refine ⟨hn, ?_⟩
      simp [iterate_twist]
    have hfin := ((sphere_inter_sphere_finite hxc R ‖z - c‖).preimage
      (injective_iterate_of_irrational hnc hzi).injOn).subset hsub
    exact hfin.not_infinite (Nat.frequently_atTop_iff_infinite.mp (hz hzs))
  have hzero' := measure_eq_zero_iff_ae_notMem.mpr hzero
  rwa [Measure.restrict_apply isClosed_sphere.measurableSet, inter_eq_left.mpr hsb] at hzero'

/-- If all concentric circles are null, a profile injective on positive radii has irrational
turn fraction almost everywhere. -/
theorem ae_irrational_turn {c : ℂ} (hn : ∀ r : ℝ, μ (sphere c r) = 0)
    (hf : InjOn f (Ioi 0)) : ∀ᵐ z ∂μ, Irrational (f ‖z - c‖) := by
  let A (q : ℚ) := {z : ℂ | 0 < ‖z - c‖ ∧ f ‖z - c‖ = q}
  have hzero (q : ℚ) : μ (A q) = 0 := by
    rcases (A q).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · simp [he]
    refine measure_mono_null (t := sphere c ‖p - c‖) (fun z hz ↦ ?_) (hn _)
    rw [mem_sphere, dist_eq_norm]
    exact hf hz.1 hp.1 (hz.2.trans hp.2.symm)
  have hbad : {z : ℂ | ¬ Irrational (f ‖z - c‖)} ⊆ {c} ∪ ⋃ q : ℚ, A q := by
    intro z hz
    by_cases hzc : z = c
    · exact Or.inl hzc
    obtain ⟨q, hq⟩ := not_not.mp hz
    exact Or.inr (mem_iUnion.mpr ⟨q, norm_pos_iff.mpr (sub_ne_zero.mpr hzc), hq.symm⟩)
  have hc : μ {c} = 0 := by simpa using hn 0
  have := measure_mono_null hbad (measure_union_null hc (measure_iUnion_null_iff.mpr hzero))
  exact ae_iff.mpr this

end TDCSG.Smoothing
