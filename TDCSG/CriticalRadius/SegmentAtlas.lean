/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentLevels
public import TDCSG.CriticalRadius.SegmentSeed
import Mathlib.Data.Fintype.Order
import TDCSG.CriticalRadius.SegmentAttainment
import TDCSG.CriticalRadius.SegmentHeight

/-!
# A finite atlas near the infinite critical orbits

If the critical radius is transcendental and every minimal strict set is covered
by finitely many lines and has no switch ray boundary pair, the rigid minimal
strict sets cover all infinite critical seeds. Finitely many open charts about
these sets cover all infinite seeds at a common larger radius and give uniform
line-count and frame return bounds.
-/

public section

open Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r u : ℝ} {U : Set ℂ} {x : ℂ}

/-- An open set containing all seeds with infinite orbits at `r` also contains
all such seeds at some radius strictly between `r` and `u`. -/
theorem exists_gt_infinite_orbit_subset_of_isOpen (hU : IsOpen U)
    (hsub : {x : ℂ | (orbit n n r r x).Infinite} ⊆ U) (hu : r < u) :
    ∃ s ∈ Ioo r u, {x : ℂ | (orbit n n s s x).Infinite} ⊆ U := by
  let B := (Icc r u ×ˢ ({x : ℂ | (orbit n n u u x).Infinite} \ U)) ∩
    {q : ℝ × ℂ | (orbit n n q.1 q.1 q.2).Infinite}
  have hB : IsCompact B :=
    (isCompact_Icc.prod ((isCompact_setOf_infinite_orbit n u).diff hU)).inter_right
      (isClosed_infinite_orbit_radius_seed n)
  have hr : r ∉ Prod.fst '' B := by
    rintro ⟨⟨s, x⟩, hx, rfl⟩
    exact hx.1.2.2 (hsub hx.2)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hB.image continuous_fst).isClosed.isOpen_compl r hr
  obtain ⟨s, hrs, hs⟩ := exists_between (lt_min hu (lt_add_of_pos_right r hε))
  obtain ⟨hsu, hsε⟩ := lt_min_iff.mp hs
  refine ⟨s, ⟨hrs, hsu⟩, fun x hx ↦ ?_⟩
  by_contra hxU
  have hmem : s ∈ Prod.fst '' B :=
    ⟨(s, x), ⟨⟨⟨hrs.le, hsu.le⟩, hx.mono (orbit_mono n n hsu.le hsu.le x), hxU⟩, hx⟩, rfl⟩
  have hsball : s ∈ ball r ε := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs.le)]
    exact sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hsε)
  exact hball hsball hmem

/-- At a transcendental critical radius, if every minimal strict set is covered
by lines and has no boundary pair on a switch ray, every infinite critical seed
lies in a rigid minimal strict set. -/
theorem exists_mem_minimalStrictSet_and_segmentRigidity
    (htr : Transcendental ℚ (criticalRadius n))
    (hall : ∀ K, IsMinimalStrictSet n (criticalRadius n) K →
      CoveredByLines K ∧ ¬ HasSwitchRayBoundaryPair n K)
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite) :
    ∃ K, x ∈ K ∧ IsMinimalStrictSet n (criticalRadius n) K ∧ HasSegmentRigidity n K := by
  obtain ⟨K, hsub, hK⟩ := exists_minimalStrictSet_subset_closure_orbit hx
  obtain ⟨hcover, hpair⟩ := hall K hK
  have hrigid := ((hK.isAlgebraic_or_hasSwitchRayBoundaryPair_or_segmentRigidity
    hcover).resolve_left htr).resolve_left hpair
  obtain ⟨y, hy, -⟩ := hK.exists_infinite
  refine ⟨K, ?_, hK, hrigid⟩
  rw [← hrigid.limit y hy]
  exact mem_iInter₂.mpr fun _ hs ↦ mem_closure_orbit_symm_of_lt hK.order_ne_zero hs (hsub hy)

/-- A finite family of segment charts at a common radius covers all infinite
seeds at that radius. -/
@[expose] def HasSegmentAtlas (n : ℕ) (s : ℝ) : Prop :=
  ∃ m : ℕ, ∃ (U : Fin m → Set ℂ) (f : Fin m → ℂ → ℂ) (g : Fin m → ℂ → ℝ) (V : Fin m → ℂ),
    (∀ i, IsSegmentChart n s (U i) (f i) (g i) (V i)) ∧
      {x : ℂ | (orbit n n s s x).Infinite} ⊆ ⋃ i, U i

private theorem exists_lt_le_of_finite {ι : Type*} [Finite ι] {a : ℝ} {b : ι → ℝ}
    (hb : ∀ i, a < b i) : ∃ s > a, ∀ i, s ≤ b i := by
  let _ : Nonempty (Ioi a) := ⟨a + 1, lt_add_one a⟩
  obtain ⟨s, hs⟩ := Finite.exists_ge (fun i ↦ (⟨b i, hb i⟩ : Ioi a))
  exact ⟨s, s.2, hs⟩

/-- If each infinite seed at `r` lies in a chart valid at a larger radius,
a finite family of these charts works at a common radius above `r`. -/
theorem exists_gt_segmentAtlas_of_forall_exists
    (h : ∀ x : ℂ, (orbit n n r r x).Infinite →
      ∃ t > r, ∃ U f g V, x ∈ U ∧ IsSegmentChart n t U f g V) :
    ∃ s > r, HasSegmentAtlas n s := by
  let X := {x : ℂ | (orbit n n r r x).Infinite}
  choose t ht U f g V hx hchart using fun x : X ↦ h x x.2
  have hcov : X ⊆ ⋃ x, U x := fun x hx' ↦ mem_iUnion.mpr ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩
  obtain ⟨F, hF⟩ := (isCompact_setOf_infinite_orbit n r).elim_finite_subcover U
    (fun x ↦ (hchart x).isOpen) hcov
  let e := F.equivFin.symm
  have hcov' : X ⊆ ⋃ i : Fin F.card, U (e i) := by
    intro x hx'
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF hx')
    exact mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, by simpa only [Equiv.apply_symm_apply] using hxi⟩
  obtain ⟨u, hu, hut⟩ := exists_lt_le_of_finite (fun i : Fin F.card ↦ ht (e i))
  obtain ⟨s, hs, hsub⟩ := exists_gt_infinite_orbit_subset_of_isOpen
    (isOpen_iUnion fun i ↦ (hchart (e i)).isOpen) hcov' hu
  exact ⟨s, hs.1, F.card, (fun i ↦ U (e i)), (fun i ↦ f (e i)), (fun i ↦ g (e i)),
    (fun i ↦ V (e i)), (fun i ↦ (hchart (e i)).mono (hs.2.le.trans (hut i))), hsub⟩

variable {s t : ℝ}

/-- A finite atlas gives one line-count bound and one return distance for every
infinite seed at its radius. Each seed has a single line cover working at all
smaller radii, and every return within the given distance has identity frame. -/
theorem HasSegmentAtlas.exists_uniform_bounds (h : HasSegmentAtlas n s) :
    ∃ (N : ℕ) (η : ℝ), 0 < η ∧
      ∀ x : ℂ, (orbit n n s s x).Infinite →
        (∃ T : Finset (ℂ × ℂ), T.card ≤ N ∧ ∀ t ≤ s,
          ∀ y ∈ closure (orbit n n t t x), ∃ l ∈ T, y ∈ realAffineLine l) ∧
        ∀ t ≤ s, ∀ α y, y ∈ frameEndpoints n t x α → dist x y < η → α = 1 := by
  by_cases hn : n = 0
  · exact ⟨0, 1, zero_lt_one, fun _ hx ↦
      (order_ne_zero_of_nonempty ⟨s, infinite_GG_of_infinite_orbit hx⟩ hn).elim⟩
  obtain ⟨m, U, f, g, V, hchart, hcov⟩ := h
  choose N hN using fun i ↦ (hchart i).exists_card_le_cover hn
  choose η hη hnear using fun i ↦ (hchart i).exists_near_frame_eq_one hn
  obtain ⟨M, hM⟩ := Finite.exists_le N
  obtain ⟨δ, hδ, hδη⟩ := exists_lt_le_of_finite hη
  refine ⟨M, δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨T, hcard, hT⟩ := hN i x hxi
  refine ⟨⟨T, hcard.trans (hM i), fun t ht y hy ↦ ?_⟩,
    fun t ht α y hy hd ↦ hnear i t ht x hxi α y hy (hd.trans_le (hδη i))⟩
  obtain ⟨l, hl, a, ha⟩ := hT t ht y hy
  exact ⟨l, hl, a, ha.symm⟩

/-- Each seed with infinite orbit at the atlas radius has a finite line
cover of its orbit closure at any smaller radius. -/
theorem HasSegmentAtlas.coveredByLines_closure_orbit (h : HasSegmentAtlas n s) (ht : t ≤ s)
    (hx : (orbit n n s s x).Infinite) : CoveredByLines (closure (orbit n n t t x)) := by
  have hn := order_ne_zero_of_nonempty ⟨s, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨m, U, f, g, V, hchart, hcov⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact (hchart i).coveredByLines_closure_orbit hn ht hi

/-- The atlas excludes independent arbitrarily short shifts at each smaller
radius for all seeds with infinite orbits at the atlas radius. -/
theorem HasSegmentAtlas.not_hasSmallFrameBasis (h : HasSegmentAtlas n s) (ht : t ≤ s)
    (hx : (orbit n n s s x).Infinite) : ¬ HasSmallFrameBasis n t x := by
  have hn := order_ne_zero_of_nonempty ⟨s, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨m, U, f, g, V, hchart, hcov⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact (hchart i).not_hasSmallFrameBasis hn ht hi

/-- At any smaller radius, the only approximate spin return phases for an
infinite seed are the two signs. -/
theorem HasSegmentAtlas.hasApproximateSpinReturn_iff (h : HasSegmentAtlas n s) (ht : t ≤ s)
    (hx : (orbit n n t t x).Infinite) (a : ℂ) :
    HasApproximateSpinReturn n t x a ↔ a = 1 ∨ a = -1 := by
  obtain ⟨m, U, f, g, V, hchart, hcov⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hx.mono (orbit_mono n n ht ht x)))
  exact (hchart i).hasApproximateSpinReturn_iff ht hi hx a

/-- If all critical minimal strict sets at a transcendental radius are covered
by lines and have no boundary pair on a switch ray, all infinite seeds at some
larger radius are covered by a finite atlas. -/
theorem exists_gt_segmentAtlas (htr : Transcendental ℚ (criticalRadius n))
    (hall : ∀ K, IsMinimalStrictSet n (criticalRadius n) K →
      CoveredByLines K ∧ ¬ HasSwitchRayBoundaryPair n K) :
    ∃ s > criticalRadius n, HasSegmentAtlas n s := by
  refine exists_gt_segmentAtlas_of_forall_exists fun x hx ↦ ?_
  obtain ⟨K, hxK, hK, hrigid⟩ := exists_mem_minimalStrictSet_and_segmentRigidity htr hall hx
  obtain ⟨s, hs, U, f, g, V, hsub, -, hchart, -⟩ :=
    hrigid.exists_segmentChart hK (ε := 1) zero_lt_one
  exact ⟨s, hs, U, f, g, V, hsub hxK, hchart⟩

/-- If the critical radius is transcendental, either a critical minimal strict
set has no finite line cover, a line-covered critical minimal strict set has a
boundary pair on a switch ray, or a finite atlas exists above the critical radius. -/
theorem isAlgebraic_or_not_coveredByLines_or_hasSwitchRayBoundaryPair_or_segmentAtlas (n : ℕ) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      (∃ K, IsMinimalStrictSet n (criticalRadius n) K ∧ ¬ CoveredByLines K) ∨
      (∃ K, IsMinimalStrictSet n (criticalRadius n) K ∧
        CoveredByLines K ∧ HasSwitchRayBoundaryPair n K) ∨
      ∃ s > criticalRadius n, HasSegmentAtlas n s := by
  by_cases hR : IsAlgebraic ℚ (criticalRadius n)
  · exact .inl hR
  by_cases hline : ∃ K, IsMinimalStrictSet n (criticalRadius n) K ∧ ¬ CoveredByLines K
  · exact .inr (.inl hline)
  by_cases hpair : ∃ K, IsMinimalStrictSet n (criticalRadius n) K ∧
      CoveredByLines K ∧ HasSwitchRayBoundaryPair n K
  · exact .inr (.inr (.inl hpair))
  refine .inr (.inr (.inr (exists_gt_segmentAtlas hR fun K hK ↦ ?_)))
  have hcover : CoveredByLines K := not_not.mp fun hn ↦ hline ⟨K, hK, hn⟩
  exact ⟨hcover, fun hp ↦ hpair ⟨K, hK, hcover, hp⟩⟩

end TDCSG.CriticalRadius

end
