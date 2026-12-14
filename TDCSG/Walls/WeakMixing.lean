/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WeakMixingSpan
public import TDCSG.Walls.MeasureTransportProbability
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TDCSG.Walls.PhaseSeparationThreshold

/-!
# Weak mixing of the fivefold disk group

For normalized area at or above the necklace radius every finite-dimensional
equivariant field is almost everywhere constant. In particular, finite-dimensional
invariant subspaces of complex L² consist only of constants.
-/

public section

open Set Metric Filter MeasureTheory TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Continuation

namespace TDCSG

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {n : ℕ} {r : ℝ} {F : ℂ → V}

/-- Almost everywhere equivariance implies almost everywhere invariance under every word
if the measure is concentrated on the region of strict density. The field need not be
measurable for this step. -/
theorem ae_invariant_of_strict_dense (hn : n ≠ 0) (hr : 1 < r) {s : Set ℂ} (hs : s.Finite)
    (hd : ∀ x ∈ openUnion r \ s, closedUnion r ⊆ closure (strictOrbit n r x))
    {μ : Measure ℂ} (hm : ∀ g : GG n n r r, MeasurePreserving g.val μ μ)
    (hμ : ∀ᵐ x ∂μ, x ∈ openUnion r \ s)
    (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : V →ₗ[ℂ] V,
      ∀ᵐ x ∂μ, F (diskPerm n c r x) = A (F x)) :
    ∀ᵐ x ∂μ, ∀ g : GG n n r r, F (g.val x) = F x := by
  classical
  let := countable_GG n r
  let C := ({leftCenter, rightCenter} : Set ℂ)
  choose A hA using (fun c : C ↦ hF c.val c.property)
  let P (x : ℂ) := x ∈ openUnion r \ s ∧ ∀ c : C, F (diskPerm n c.val r x) = A c (F x)
  have hP : ∀ᵐ x ∂μ, P x := hμ.and (ae_all_iff.mpr hA)
  let E := {x | ∀ g : GG n n r r, P (g.val x)}
  have hE : ∀ᵐ x ∂μ, x ∈ E :=
    ae_all_iff.mpr fun g ↦ (hm g).quasiMeasurePreserving.ae hP
  have he {x : ℂ} (hx : x ∈ E) : P x := hx 1
  have hstable {c : ℂ} (hc : c ∈ C) (x : ℂ) : diskPerm n c r x ∈ E ↔ x ∈ E := by
    have hg : diskPerm n c r ∈ GG n n r r := by
      rcases hc with rfl | rfl
      · exact permA_mem_GG _ _ _ _
      · exact permB_mem_GG _ _ _ _
    let g : GG n n r r := ⟨_, hg⟩
    constructor
    · intro hx k
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using
        (show P (((k * g⁻¹) * g).val x) from hx (k * g⁻¹))
    · exact fun hx k ↦ hx (k * g)
  have hfield : ∀ c ∈ C, ∃ B : V →ₗ[ℂ] V,
      ∀ x, E.indicator F (diskPerm n c r x) = B (E.indicator F x) := by
    intro c hc
    refine ⟨A ⟨c, hc⟩, fun x ↦ ?_⟩
    by_cases hx : x ∈ E
    · rw [indicator_of_mem ((hstable hc x).mpr hx), indicator_of_mem hx]
      exact (he hx).2 ⟨c, hc⟩
    · rw [indicator_of_notMem (mt (hstable hc x).mp hx), indicator_of_notMem hx, map_zero]
  filter_upwards [hE] with x hx
  intro g
  let K := {z ∈ E | F z = F x}
  have hmaps {c : ℂ} (hc : c ∈ C) : MapsTo (diskPerm n c r) K K := by
    rintro y ⟨hy, hyx⟩
    have hy' := (hstable hc y).mpr hy
    have h := invariant_of_strict_dense hn hr hs hd hfield hc (he hy).1
    rw [indicator_of_mem hy', indicator_of_mem hy] at h
    exact ⟨hy', h.trans hyx⟩
  have hK : orbit n n r r x ⊆ K := orbit_subset ⟨hx, rfl⟩
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hmaps (by simp [C])))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (by simp [C])))
  exact (hK (show g.val x ∈ orbit n n r r x from ⟨_, g.property, rfl⟩)).2

namespace Five

private theorem strict_dense_off_necklace (hr : necklaceRadius 5 ≤ r)
    (x : ℂ) (hx : x ∈ openUnion r \ fiveNecklace) :
    closedUnion r ⊆ closure (strictOrbit 5 r x) := by
  rcases hr.eq_or_lt with rfl | h
  · by_contra he
    exact hx.2 (five_exceptional_set.subset ⟨hx.1, fun h ↦ he h.ge⟩)
  · exact strict_dense_of_superRadius_lt five_admissible
      (superRadius_five_eq_necklaceRadius.trans_lt h) hx.1

private theorem ae_off_necklace (r : ℝ) :
    ∀ᵐ x ∂diskProbability r, x ∈ openUnion r \ fiveNecklace := by
  have hac : diskProbability r ≪ volume := ProbabilityTheory.cond_absolutelyContinuous
  have hd : ∀ᵐ x ∂diskProbability r, x ∈ closedUnion r :=
    ae_iff.mpr (diskProbability_compl r)
  have ho : ∀ᵐ x ∂diskProbability r, x ∉ closedUnion r \ openUnion r :=
    by simpa only [ae_iff, not_not, ofPred_mem_eq] using
      hac (volume_closedUnion_sdiff_openUnion r)
  have hn : ∀ᵐ x ∂diskProbability r, x ∉ fiveNecklace :=
    by simpa only [ae_iff, not_not, ofPred_mem_eq] using
      hac (fiveNecklace_finite.measure_zero volume)
  filter_upwards [hd, ho, hn] with x hx hx' h
  exact ⟨by_contra fun he ↦ hx' ⟨hx, he⟩, h⟩

/-- Every finite-dimensional complex field intertwining the two fivefold turns
with fixed linear maps is constant almost everywhere at and above the necklace
threshold. The target needs only a countably separating family of measurable sets. -/
theorem ae_eq_const_of_equivariant [MeasurableSpace V] [MeasurableSpace.CountablySeparated V]
    (hr : necklaceRadius 5 ≤ r) (hm : NullMeasurable F (diskProbability r))
    (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : V →ₗ[ℂ] V,
      ∀ᵐ x ∂diskProbability r, F (diskPerm 5 c r x) = A (F x)) :
    ∃ v, ∀ᵐ x ∂diskProbability r, F x = v := by
  have hr' : 1 < r := by linarith [two_lt_necklaceRadius_five]
  have hinv := ae_invariant_of_strict_dense (by decide) hr' fiveNecklace_finite
    (strict_dense_off_necklace hr) (diskInvariant_diskProbability r) (ae_off_necklace r) hF
  let := (ergodicSMul_diskProbability_iff (zero_lt_one.trans hr')).mpr hr
  refine exists_eventuallyEq_const_of_forall_separating (f := F) MeasurableSet fun U hU ↦ ?_
  refine eventuallyEmptyOrUniv_iff.mp
    (aeconst_of_forall_preimage_smul_ae_eq (GG 5 5 r r) (hm hU) fun g ↦ ?_)
  refine (hinv.mono fun x hx ↦ ?_).set_eq
  change F (g.val x) ∈ U ↔ F x ∈ U
  rw [hx g]

variable {p : ENNReal} {W : Submodule ℂ (Lp ℂ p (diskProbability r))}
  {ι : Type*} [Finite ι]

/-- Evaluation of coordinates only commutes with finite sums almost everywhere
because elements of `Lp` are equivalence classes. -/
private theorem ae_basis_expansion (b : Module.Basis ι ℂ W) (w : W) :
    ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ,
      ∀ᵐ x ∂diskProbability r, w.val x = L (fun i ↦ (b i).val x) := by
  classical
  let := Fintype.ofFinite ι
  let a (i : ι) := b.repr w i
  let L : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ i, a i • LinearMap.proj i
  refine ⟨L, ?_⟩
  have hw : ∑ i, a i • (b i).val = w.val := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply, a] using
      congrArg W.subtype (b.sum_repr w)
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun i ↦ a i • (b i).val)
  rw [hw] at hsum
  have hsmul := ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (a i) (b i).val)
  filter_upwards [hsum, hsmul] with x hx hx'
  rw [hx]
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hx' i

/-- Spectral weak mixing. At and above the necklace threshold every finite-dimensional
complex invariant subspace consists of constants. This holds for any `Lp` exponent,
including `2`. Since `g` ranges over the whole group this also covers inverse pullbacks. -/
theorem weak_mixing (hr : necklaceRadius 5 ≤ r) (W : Submodule ℂ (Lp ℂ p (diskProbability r)))
    [FiniteDimensional ℂ W]
    (hi : ∀ g : GG 5 5 r r, ∀ f ∈ W,
      Lp.compMeasurePreserving g.val (diskInvariant_diskProbability r g) f ∈ W)
    (f : Lp ℂ p (diskProbability r)) (hf : f ∈ W) :
    ∃ v, ∀ᵐ x ∂diskProbability r, f x = v := by
  let ι := Fin (Module.finrank ℂ W)
  let b : Module.Basis ι ℂ W := Module.finBasis ℂ W
  let B (x : ℂ) (i : ι) := (b i).val x
  have hm : Measurable B :=
    Measurable.of_eval fun i ↦ (Lp.stronglyMeasurable (b i).val).measurable
  have hB (g : GG 5 5 r r) : ∃ A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ),
      ∀ᵐ x ∂diskProbability r, B (g.val x) = A (B x) := by
    let u := Lp.compMeasurePreserving g.val (diskInvariant_diskProbability r g)
      (E := ℂ) (p := p)
    let w (i : ι) : W := ⟨u (b i).val, hi g _ (b i).property⟩
    choose L hL using fun i ↦ ae_basis_expansion b (w i)
    refine ⟨LinearMap.pi L, ?_⟩
    have hg := ae_all_iff.mpr (fun i ↦ Lp.coeFn_compMeasurePreserving (b i).val
      (diskInvariant_diskProbability r g))
    filter_upwards [hg, ae_all_iff.mpr hL] with x hx hx'
    exact funext fun i ↦ (hx i).symm.trans (hx' i)
  obtain ⟨v, hv⟩ := ae_eq_const_of_equivariant hr hm.nullMeasurable (by
    rintro c (rfl | rfl)
    · exact hB ⟨_, permA_mem_GG _ _ _ _⟩
    · exact hB ⟨_, permB_mem_GG _ _ _ _⟩)
  obtain ⟨L, hL⟩ := ae_basis_expansion b ⟨f, hf⟩
  refine ⟨L v, ?_⟩
  filter_upwards [hv, hL] with x hx hx'
  exact hx'.trans (congrArg L hx)

/-- The threshold is sharp for every `p`. In the converse, the span of the indicator
of a nontrivial invariant set would already violate the conclusion. -/
theorem weak_mixing_iff (hr : 0 < r) (p : ENNReal) :
    (∀ W : Submodule ℂ (Lp ℂ p (diskProbability r)), FiniteDimensional ℂ W →
      (∀ g : GG 5 5 r r, ∀ f ∈ W,
        Lp.compMeasurePreserving g.val (diskInvariant_diskProbability r g) f ∈ W) →
      ∀ f ∈ W, ∃ v, ∀ᵐ x ∂diskProbability r, f x = v) ↔ necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ (ergodicSMul_diskProbability_iff hr).mp ?_, fun h W _ ↦ weak_mixing h W⟩
  let := isProbabilityMeasure_diskProbability hr
  have hm := diskInvariant_diskProbability r
  refine (ergodicSMul_iff ..).mpr
    ⟨⟨fun g _ hU ↦ (hm g).measure_preimage hU.nullMeasurableSet⟩, ?_⟩
  intro U hU hi
  let f := indicatorConstLp p hU (measure_ne_top (diskProbability r) U) (1 : ℂ)
  have hf (g : GG 5 5 r r) : Lp.compMeasurePreserving g.val (hm g) f = f := by
    unfold f
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr (hi g)
  have hs (g : GG 5 5 r r) (w) (hw : w ∈ Submodule.span ℂ {f}) :
      Lp.compMeasurePreserving g.val (hm g) w ∈ Submodule.span ℂ {f} := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change Lp.compMeasurePreservingₗ ℂ g.val (hm g) (a • f) ∈ _
    rw [map_smul, show Lp.compMeasurePreservingₗ ℂ g.val (hm g) f = f from hf g]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
  obtain ⟨v, hv⟩ := h _ (FiniteDimensional.span_singleton ℂ f) hs f
    (Submodule.mem_span_singleton_self f)
  have he : ∀ᵐ x ∂diskProbability r, U.indicator (fun _ ↦ (1 : ℂ)) x = v :=
    indicatorConstLp_coeFn.symm.trans hv
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : v = 0
  · right
    filter_upwards [he] with x hx hxU
    rw [indicator_of_mem hxU, h0] at hx
    exact one_ne_zero hx
  · left
    filter_upwards [he] with x hx
    by_contra hxU
    rw [indicator_of_notMem hxU] at hx
    exact h0 hx.symm

end Five
end TDCSG
