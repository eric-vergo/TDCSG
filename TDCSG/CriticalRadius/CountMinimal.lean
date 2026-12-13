/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.CriticalRadius.RestrictedLines
import TDCSG.CriticalRadius.LineDichotomy
import TDCSG.CriticalRadius.MinimalInterior
import TDCSG.CriticalRadius.MinimalSegments

/-!
# Counting minimal strict sets

All line-covered minimal strict sets at the critical radius lie in a common countable
union of lines. On each line take a countable dense sample of the parameters with
infinite strict orbit. A segment missing the sample can contain such points only at
the ends of its intersection with the line. Each minimal strict set is determined by
any one of its infinite strict orbits.
-/

public section

open Complex Set TopologicalSpace

namespace TDCSG.CriticalRadius

private theorem exists_countable_sample_on_line (X : Set ℂ) (l : ℂ × ℂ) :
    ∃ P ⊆ X, P.Countable ∧
      ∀ C : Set ℂ, Convex ℝ C → Disjoint P C → (X ∩ C ∩ realAffineLine l).Countable := by
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap l.1 (l.1 + l.2)
  have hf (t : ℝ) : f t = l.1 + (t : ℂ) * l.2 := by
    simp only [f, AffineMap.lineMap_apply_module', add_sub_cancel_left, real_smul, add_comm]
  obtain ⟨D, hD, hDX, hd⟩ := exists_countable_dense_subset (f ⁻¹' X)
  refine ⟨f '' D, image_subset_iff.mpr hDX, hD.image _, fun C hC hdis ↦ ?_⟩
  let A := f ⁻¹' C
  have hmin : {t | IsLeast A t}.Subsingleton := fun _ hs _ ht ↦ IsLeast.unique hs ht
  have hmax : {t | IsGreatest A t}.Subsingleton := fun _ hs _ ht ↦ IsGreatest.unique hs ht
  refine ((hmin.countable.union hmax.countable).image f).mono ?_
  rw [show realAffineLine l = range f from congrArg range (funext hf).symm]
  rintro _ ⟨⟨hx, hc⟩, t, rfl⟩
  refine ⟨t, ?_, rfl⟩
  by_cases hlo : ∀ s ∈ A, t ≤ s
  · exact .inl ⟨hc, fun _ hs ↦ hlo _ hs⟩
  by_cases hhi : ∀ u ∈ A, u ≤ t
  · exact .inr ⟨hc, fun _ hu ↦ hhi _ hu⟩
  push Not at hlo hhi
  obtain ⟨s, hs, hst⟩ := hlo
  obtain ⟨u, hu, htu⟩ := hhi
  obtain ⟨v, hv, hvD⟩ := mem_closure_iff.mp (hd hx) (Ioo s u) isOpen_Ioo ⟨hst, htu⟩
  exact (disjoint_left.mp hdis (mem_image_of_mem f hvD)
    ((hC.affine_preimage f).ordConnected.out hs hu (Ioo_subset_Icc_self hv))).elim

/-- At the critical radius only countably many minimal strict sets are covered by
finitely many lines. -/
theorem countable_minimalStrictSets_coveredByLines (n : ℕ) :
    {K : Set ℂ | IsMinimalStrictSet n (criticalRadius n) K ∧ CoveredByLines K}.Countable := by
  by_cases hn : n = 0
  · exact countable_empty.mono fun _ h ↦ (h.1.order_ne_zero hn).elim
  obtain ⟨T, hT, hcover⟩ := exists_countable_line_cover_of_orbits_with_finite_line_switch_walk hn
  let X := {x : ℂ | (strictOrbit n (criticalRadius n) x).Infinite}
  choose P hPX hP hmiss using exists_countable_sample_on_line X
  let S := ⋃ l ∈ T, P l
  have hS : S.Countable := hT.biUnion fun l _ ↦ hP l
  refine (hS.image fun x ↦ closure (strictOrbit n (criticalRadius n) x)).mono ?_
  rintro K ⟨hK, hline⟩
  suffices ¬ Disjoint S K by
    obtain ⟨x, hx, hxK⟩ := not_disjoint_iff.mp this
    obtain ⟨l, -, hl⟩ := mem_iUnion₂.mp hx
    exact ⟨x, hx, hK.dense x hxK (hPX l hl)⟩
  intro hdis
  obtain ⟨F, hF⟩ := hK.exists_segmentUnion_of_coveredByLines hline
  have hc : (⋃ l ∈ T, ⋃ e ∈ F, X ∩ segment ℝ e.1 e.2 ∩ realAffineLine l).Countable := by
    refine hT.biUnion fun l hl ↦ F.finite_toSet.countable.biUnion fun e he ↦
      hmiss l _ (convex_segment _ _) (hdis.mono ?_ ?_)
    · exact fun _ hx ↦ mem_iUnion₂.mpr ⟨l, hl, hx⟩
    · rw [hF]
      exact fun _ hx ↦ mem_iUnion₂.mpr ⟨e, he, hx⟩
  obtain ⟨x, hx, hnot, hfree⟩ := hK.exists_boundary_free hc
  have hwalk : HasFiniteLineSwitchWalk n (criticalRadius n) x := by
    by_contra h
    exact hK.infinite_restrictedOrbit hx
      (finite_restrictedOrbit_of_not_hasFiniteLineSwitchWalk hn h hline)
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp (hcover x x (mem_orbit_self _ _ _ _ _) hwalk)
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hF.subset hx)
  refine hnot (mem_iUnion₂.mpr ⟨l, hl, mem_iUnion₂.mpr ⟨e, he, ⟨?_, hxe⟩, hxl⟩⟩)
  change (strictOrbit n (criticalRadius n) x).Infinite
  rw [strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hfree]
  exact hK.infinite x hx

/-- At any fixed radius only countably many minimal strict sets have nonempty interior. -/
theorem countable_minimalStrictSets_of_nonempty_interior (n : ℕ) (r : ℝ) :
    {K : Set ℂ | IsMinimalStrictSet n r K ∧ (interior K).Nonempty}.Countable := by
  obtain ⟨D, hD, hsub, hd⟩ := exists_countable_dense_subset
    {x : ℂ | (strictOrbit n r x).Infinite}
  refine (hD.image fun x ↦ closure (strictOrbit n r x)).mono ?_
  rintro K ⟨hK, hi⟩
  obtain ⟨p, hp, hinf⟩ := hK.exists_infinite
  obtain ⟨x, hx, hxD⟩ := mem_closure_iff.mp (hd hinf) _ isOpen_interior
    (hK.mem_interior_of_infinite_strictOrbit hi hp hinf)
  exact ⟨x, hxD, hK.dense x (interior_subset hx) (hsub hxD)⟩

/-- At the critical radius there are only countably many minimal strict sets that
have nonempty interior or admit a finite line cover. -/
theorem countable_minimalStrictSets_coveredByLines_or_nonempty_interior (n : ℕ) :
    {K : Set ℂ | IsMinimalStrictSet n (criticalRadius n) K ∧
      (CoveredByLines K ∨ (interior K).Nonempty)}.Countable := by
  refine ((countable_minimalStrictSets_coveredByLines n).union
    (countable_minimalStrictSets_of_nonempty_interior n (criticalRadius n))).mono ?_
  exact fun _ h ↦ and_or_left.mp h

end TDCSG.CriticalRadius

end
