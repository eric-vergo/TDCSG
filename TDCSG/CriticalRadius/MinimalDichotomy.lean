/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalSegments
public import TDCSG.CriticalRadius.StrictThickening
public import TDCSG.Family.OddFrameHeight
import Mathlib.Order.Interval.Set.Infinite
import TDCSG.CriticalRadius.Attainment
import TDCSG.Family.SegmentLine

/-!
# Segments and orbit neighborhoods of minimal strict sets

A minimal strict set is a finite union of segments if it is covered by finitely many
lines. Otherwise, enlarging the radius gives a neighborhood in which all seeds have
the same strict orbit closure. In the segment case at the critical radius, a point
affine in the radius with algebraic coefficients forces algebraicity of the radius.
-/

public section

open Complex IntermediateField Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- A minimal strict set is covered by finitely many lines exactly when it is a finite
union of segments with at least one nontrivial segment. -/
theorem IsMinimalStrictSet.coveredByLines_iff_exists_segmentUnion {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hK : IsMinimalStrictSet n r K) :
    CoveredByLines K ↔ ∃ T : Finset (ℂ × ℂ),
      K = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧ ∃ e ∈ T, e.1 ≠ e.2 := by
  classical
  constructor
  · intro hline
    obtain ⟨T, hT⟩ := hK.exists_segmentUnion_of_coveredByLines hline
    refine ⟨T, hT, ?_⟩
    by_contra! h
    have hfin : K.Finite := by
      rw [hT]
      refine T.finite_toSet.biUnion fun e he ↦ ?_
      rw [h e he, segment_same]
      exact finite_singleton _
    obtain ⟨x, hx, hinf⟩ := hK.exists_infinite
    exact hinf (hfin.subset (hK.invariant x hx))
  · rintro ⟨T, rfl, _⟩
    let L (e : ℂ × ℂ) := (e.1, e.2 - e.1)
    refine ⟨T.image L, fun z hz ↦ ?_⟩
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
    rw [segment_eq_image'] at hze
    obtain ⟨t, _, rfl⟩ := hze
    exact ⟨L e, Finset.mem_image_of_mem _ he, t, by simp only [L, real_smul]⟩

/-- A minimal strict set is a finite union of segments, or at each larger radius
all seeds within the radius increment of the set share one strict orbit closure. -/
theorem IsMinimalStrictSet.segmentUnion_or_thickening {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hK : IsMinimalStrictSet n r K) :
    (∃ T : Finset (ℂ × ℂ), K = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧ ∃ e ∈ T, e.1 ≠ e.2) ∨
      ∀ p ∈ K, ∀ s > r, ∀ x ∈ thickening (s - r) K,
        closure (strictOrbit n s x) = closure (strictOrbit n s p) ∧
          cthickening (s - r) K ⊆ closure (strictOrbit n s x) := by
  by_cases hline : CoveredByLines K
  · exact .inl (hK.coveredByLines_iff_exists_segmentUnion.mp hline)
  · exact .inr fun _ hp _ hs _ hx ↦ hK.closure_strictOrbit_of_mem_thickening hline hp hs hx

/-- If an order admits an infinite group, it has a minimal strict set at its critical radius.
The set is either a finite union of segments or has common orbit neighborhoods at all
larger radii. -/
theorem exists_minimalStrictSet_criticalRadius_segmentUnion_or_thickening {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) :
    ∃ K : Set ℂ, IsMinimalStrictSet n (criticalRadius n) K ∧
      ((∃ T : Finset (ℂ × ℂ), K = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧ ∃ e ∈ T, e.1 ≠ e.2) ∨
        ∀ p ∈ K, ∀ s > criticalRadius n, ∀ x ∈ thickening (s - criticalRadius n) K,
          closure (strictOrbit n s x) = closure (strictOrbit n s p) ∧
            cthickening (s - criticalRadius n) K ⊆ closure (strictOrbit n s x)) := by
  obtain ⟨K, hK⟩ :=
    exists_minimalStrictSet (mem_infiniteRadii.mp (criticalRadius_mem_infiniteRadii hn))
  exact ⟨K, hK, hK.segmentUnion_or_thickening⟩

/-- In a minimal strict set covered by finitely many lines at the critical radius, a
point affine in the radius with algebraic coefficients forces the radius to be algebraic. -/
theorem IsMinimalStrictSet.isAlgebraic_criticalRadius_of_coveredByLines_of_affine_point
    {n : ℕ} {K : Set ℂ} {y a : ℂ} (hK : IsMinimalStrictSet n (criticalRadius n) K)
    (hline : CoveredByLines K) (hy : y ∈ K)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ (y - (criticalRadius n : ℂ) * a)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨x, hx, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  exact isAlgebraic_criticalRadius_of_affine_mem_closure_orbit (hK.infinite x hx) le_rfl hbase
    (hK.subset_closure_orbit hx hy) ha hb

/-- An algebraic point in a minimal strict set covered by finitely many lines at the
critical radius forces that radius to be algebraic. -/
theorem IsMinimalStrictSet.isAlgebraic_criticalRadius_of_coveredByLines_of_algebraic_point
    {n : ℕ} {K : Set ℂ} {y : ℂ} (hK : IsMinimalStrictSet n (criticalRadius n) K)
    (hline : CoveredByLines K) (hy : y ∈ K) (ha : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (criticalRadius n) :=
  hK.isAlgebraic_criticalRadius_of_coveredByLines_of_affine_point hline hy
    (a := 0) isAlgebraic_zero (by simpa using ha)

/-- A point in a line-covered minimal strict set at the critical radius forces that radius
to be algebraic if its two coordinates belong to a common odd-degree extension of the
field generated by the real algebraic numbers and the radius. -/
theorem IsMinimalStrictSet.isAlgebraic_criticalRadius_of_coveredByLines_of_odd_point
    {n : ℕ} {K : Set ℂ} {y : ℂ}
    {F : IntermediateField (algebraicClosure ℚ ℝ)⟮criticalRadius n⟯ ℝ}
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K) (hy : y ∈ K)
    (hodd : Odd (Module.finrank (algebraicClosure ℚ ℝ)⟮criticalRadius n⟯ F))
    (hre : y.re ∈ F) (him : y.im ∈ F) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨x, hx, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  exact isAlgebraic_criticalRadius_of_odd_mem_closure_orbit (hK.infinite x hx) le_rfl hbase
    (hK.subset_closure_orbit hx hy) hodd hre him

/-- A line-covered minimal strict set at the critical radius contains an algebraic point
exactly when the radius is algebraic. -/
theorem IsMinimalStrictSet.isAlgebraic_criticalRadius_iff_exists_algebraic_point
    {n : ℕ} {K : Set ℂ} (hK : IsMinimalStrictSet n (criticalRadius n) K)
    (hline : CoveredByLines K) :
    IsAlgebraic ℚ (criticalRadius n) ↔ ∃ y ∈ K, IsAlgebraic ℚ y := by
  refine ⟨fun hr ↦ ?_, fun ⟨y, hy, ha⟩ ↦
    hK.isAlgebraic_criticalRadius_of_coveredByLines_of_algebraic_point hline hy ha⟩
  obtain ⟨x, hx, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hn := hK.order_ne_zero
  have hxinfinite := hK.infinite x hx
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hxinfinite hbase
  obtain ⟨hVa, hheight⟩ :=
    isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hxinfinite hV hδ hdir
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  obtain ⟨F, hF, hcover⟩ := exists_frame_lines_of_direction hxinfinite hV hδ hdir
  obtain ⟨p, q, hpq, hseg⟩ := hK.exists_segment_of_coveredByLines hline
  let S := segment ℝ p q
  let L (f : ℂ × ℂ) : Set ℂ := range fun t : ℝ ↦ f.1 * (x + (t : ℂ) * V) + f.2
  have hsinj : Function.Injective (AffineMap.lineMap p q : ℝ →ᵃ[ℝ] ℂ) := by
    intro s t h
    simp only [AffineMap.lineMap_apply_module', add_left_inj] at h
    exact smul_left_injective ℝ (sub_ne_zero.mpr hpq.symm) h
  have hsinf : S.Infinite := by
    rw [show S = segment ℝ p q from rfl, segment_eq_image_lineMap]
    exact ((Ioo_infinite zero_lt_one).mono Ioo_subset_Icc_self).image hsinj.injOn
  have hS : S ⊆ ⋃ f ∈ F, S ∩ L f := by
    intro z hz
    obtain ⟨f, hf, t, ht⟩ := hcover z (hK.subset_closure_orbit hx (hseg hz))
    exact mem_iUnion₂.mpr ⟨f, hf, hz, t, ht.symm⟩
  obtain ⟨f, hf, hfi⟩ : ∃ f ∈ F, (S ∩ L f).Infinite := by
    by_contra! h
    exact hsinf ((F.finite_toSet.biUnion h).subset hS)
  obtain ⟨u, hu, s, hs⟩ := hfi.nonempty
  obtain ⟨v, hv, hvu⟩ := hfi.exists_notMem_finite (finite_singleton u)
  obtain ⟨t, ht⟩ := hv.2
  have hst : s ≠ t := fun h ↦ hvu (mem_singleton_iff.mpr (ht.symm.trans (h ▸ hs)))
  let w := x / V
  let b := f.1 * (((w.im : ℂ) * I) * V) + f.2
  let g : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap b (b + f.1 * V)
  have hg (a : ℝ) : g a = b + (a : ℂ) * (f.1 * V) := by
    simp only [g, AffineMap.lineMap_apply_module', add_sub_cancel_left, real_smul]
    exact add_comm _ _
  have hphase : x = ((w.re : ℂ) + (w.im : ℂ) * I) * V := by
    rw [re_add_im, show w = x / V from rfl, div_mul_cancel₀ _ hV₀]
  have heval (a : ℝ) : g (w.re + a) = f.1 * (x + (a : ℂ) * V) + f.2 := by
    rw [hg, ofReal_add]
    dsimp only [b]
    linear_combination -f.1 * hphase
  obtain ⟨d, hd⟩ := exists_rat_mem_uIoo (show w.re + s ≠ w.re + t from
    fun h ↦ hst (add_left_cancel h))
  refine ⟨g (d : ℝ), hseg ((convex_segment p q).segment_subset hu hv.1 ?_), ?_⟩
  · rw [← (heval s).trans hs, ← (heval t).trans ht, ← image_segment, segment_eq_uIcc]
    exact mem_image_of_mem _ (uIoo_subset_uIcc_self hd)
  · have hfRe := hF hf
    have hf₁ := isAlgebraic_of_pow_eq_one hn (ReachableFrame.pow_fst_eq_one hfRe hn)
    have hf₂ := ReachableFrame.isAlgebraic_snd hfRe hn
    have hI := isAlgebraic_of_pow_eq_one (n := 4) (by decide) I_pow_four
    have hw : IsAlgebraic ℚ (w.im : ℂ) :=
      (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).2 (hheight.mp hr)
    rw [hg, ofReal_ratCast]
    exact ((hf₁.mul ((hw.mul hI).mul hVa)).add hf₂).add
      ((isAlgebraic_ratCast ℚ d).mul (hf₁.mul hVa))

end TDCSG.CriticalRadius

end
