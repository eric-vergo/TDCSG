/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescent
public import Mathlib.Topology.DerivedSet
import TDCSG.Suspension.ItineraryValidity
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Common accumulation points above the first fivefold radius

One finite family tests both closed and strict infinitude above a cutoff.
Each infinite orbit has a strict component with finite complement. Its
accumulation points are exactly the limits of seeds with strictly smaller
threshold. The entire closed sublevel has the same accumulation points.
-/

public section

open Set TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Continuation

namespace TDCSG.Walls.FiniteCut

/-- The same finite family tests both kinds of infinitude at and above the cutoff. -/
theorem two_tests {t : ℝ} (ht : criticalRadius 5 < t) :
    ∃ F : Set (Set (List Letter)), F.Finite ∧ F.Nonempty ∧
      (∀ W ∈ F, W.Finite ∧ W.Nonempty) ∧ ∀ r ≥ t, ∀ x : ℂ,
        ((orbit 5 5 r r x).Infinite ↔ ∃ W ∈ F, ∀ w ∈ W, wordCost 5 w x ≤ r) ∧
        ((strictOrbit 5 r x).Infinite ↔ ∃ W ∈ F, ∀ w ∈ W, wordCost 5 w x < r) := by
  obtain ⟨u, hu, hut⟩ := exists_between ht
  obtain ⟨F, hf, hn, hw, test⟩ := exists_finite_word_test_five hu
  have h : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩
  refine ⟨F, hf, hn, hw, fun r hr x ↦ ?_⟩
  have hur := hut.trans_le hr
  rw [infinite_orbit_iff_seedThreshold_le h, infinite_strictOrbit_five_iff (ht.trans_le hr)]
  refine ⟨test _ hur.le x, ?_⟩
  constructor
  · intro hx
    obtain ⟨W, hW, hb⟩ := (test _ (le_max_left u (seedThreshold 5 x)) x).mp (le_max_right ..)
    exact ⟨W, hW, fun w h ↦ (hb w h).trans_lt (max_lt hur hx)⟩
  rintro ⟨W, hW, hb⟩
  obtain ⟨v, hv, hm⟩ := W.exists_max_image (fun w ↦ wordCost 5 w x) (hw W hW).1 (hw W hW).2
  exact ((test _ (le_max_left u (wordCost 5 v x)) x).mpr
    ⟨W, hW, fun w h ↦ (hm w h).trans (le_max_right ..)⟩).trans_lt (max_lt hur (hb v hv))

/-- Above the first radius, all but finitely many points of an infinite
closed orbit are joined by strict moves. -/
theorem cofinite_strict {r : ℝ} {x : ℂ} (hr : criticalRadius 5 < r)
    (hx : (orbit 5 5 r r x).Infinite) :
    ∃ y ∈ orbit 5 5 r r x, (strictOrbit 5 r y).Infinite ∧
      (orbit 5 5 r r x \ strictOrbit 5 r y).Finite := by
  by_cases hd : Disjoint (orbit 5 5 r r x) (diskBoundary r)
  · refine ⟨x, mem_orbit_self .., ?_⟩
    rw [strictOrbit_eq_orbit_of_disjoint_diskBoundary (by decide) hd, sdiff_self]
    exact ⟨hx, finite_empty⟩
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp hd
  rw [← orbit_eq_of_mem hp] at hx ⊢
  have hpos : 0 < r := lt_trans (by rw [criticalRadius_five]; positivity) hr
  obtain ⟨N, hN⟩ := (exists_certified_five_iff hpos).mpr hr.ne'
  have no : ¬ ∃ a ∈ orbit 5 5 r r p ∩ diskBoundary r, ∃ b ∈ orbit 5 5 r r p ∩ diskBoundary r,
      (strictOrbit 5 r a).Infinite ∧ (strictOrbit 5 r b).Infinite ∧
      Disjoint (strictOrbit 5 r a) (strictOrbit 5 r b) := by
    rintro ⟨a, ha, b, hb, hi, hj, hdis⟩
    have hm : b ∈ orbit 5 5 r r a := (orbit_eq_of_mem ha.1).symm.subset hb.1
    have he := endpoint_eq_of_mem (by decide) hpos hm fun h ↦
      disjoint_left.mp hdis h (mem_strictOrbit_self ..)
    rcases (hN a b he).2 with ⟨K, hK, _⟩ | ⟨K, hK, _⟩
    · exact hi (hK.finite.subset (hK.strictOrbit_subset (by decide) hpos))
    · exact hj (hK.finite.subset (hK.strictOrbit_subset (by decide) hpos))
  obtain ⟨y, hy, hi, hf⟩ :=
    exists_finite_sdiff_strictOrbit_of_no_disjoint (by decide) hp' hx no
  exact ⟨y, hy.1, hi, hf⟩

/-- Every infinite closed orbit above the first radius has the same accumulation set. -/
theorem common_limits {r : ℝ} {x : ℂ} (hr : criticalRadius 5 < r)
    (hx : (orbit 5 5 r r x).Infinite) :
    derivedSet (orbit 5 5 r r x) = closure {z | seedThreshold 5 z < r} := by
  have hn : (infiniteRadii 5).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hx⟩
  let U := {z | seedThreshold 5 z < r}
  have hu : IsOpen U := isOpen_lt (lipschitzWith_seedThreshold hn).continuous continuous_const
  have same {z : ℂ} (hz : z ∈ U) :
      closure (strictOrbit 5 r 0) = closure (strictOrbit 5 r z) := by
    obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hr (show seedThreshold 5 z < r from hz))
    exact closure_strictOrbit_eq_of_mem_closure_orbit (by decide) hsr
      (zero_mem_closure_orbit_five (max_lt_iff.mp hs).1
        ((infinite_orbit_iff_seedThreshold_le hn).mpr (max_lt_iff.mp hs).2.le))
  obtain ⟨y, hy, hi, hf⟩ := cofinite_strict hr hx
  have he : closure (strictOrbit 5 r y) = closure U := by
    apply Subset.antisymm
    · apply closure_mono
      intro z hz
      exact (infinite_strictOrbit_five_iff hr).mp (by rw [strictOrbit_eq_of_mem hz]; exact hi)
    · refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
      rw [← same ((infinite_strictOrbit_five_iff hr).mp hi), same hz]
      exact subset_closure (mem_strictOrbit_self ..)
  have hsub : strictOrbit 5 r y ⊆ orbit 5 5 r r x :=
    (strictOrbit_subset_orbit 5 r y).trans (orbit_eq_of_mem hy).subset
  have hlim : derivedSet (strictOrbit 5 r y) = closure U := by
    rw [← derivedSet_closure, he, derivedSet_closure]
    exact Subset.antisymm (derivedSet_subset_closure U)
      (closure_minimal (preperfect_iff_subset_derivedSet.mp hu.preperfect) (isClosed_derivedSet U))
  rw [← sdiff_union_of_subset hsub, derivedSet_union, hlim]
  exact union_eq_self_of_subset_left (fun _ h ↦ (Set.Infinite.of_accPt h hf).elim)

local notation "T" => seedThreshold 5

private theorem valid_pair {r : ℝ} {x y : ℂ} {w : List Letter}
    (hx : WordValid 5 r w x x) (hy : WordValid 5 r w y y) : WordValid 5 r w x y := by
  induction w generalizing x y with
  | nil => trivial
  | cons l w ih => exact ⟨hx.1, hy.1, ih hx.2.2 hy.2.2⟩

/-- A finite family of tests forces finiteness of the local minima across all
threshold values at or above the cutoff. -/
theorem finite_minima {t : ℝ} (ht : criticalRadius 5 < t) :
    {x : ℂ | t ≤ T x ∧ IsLocalMin T x}.Finite := by
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩
  obtain ⟨F, hf, _, _, test⟩ := two_tests ht
  let C (W : Set (List Letter)) := {x : ℂ | t ≤ T x ∧ IsLocalMin T x ∧
    ∀ w ∈ W, wordCost 5 w x ≤ T x}
  have hC (W) (hw : W ∈ F) : (C W).Finite := by
    have compare {x y : ℂ} (hx : x ∈ C W) (hy : y ∈ C W) (hle : T y ≤ T x) : x = y := by
      by_contra hne
      have hpos := lt_trans (show 0 < criticalRadius 5 by rw [criticalRadius_five]; positivity)
        (ht.trans_le hx.1)
      have hseg := segment_subset_closure_openSegment (left_mem_segment ℝ x y)
      have hnear : {z | T x ≤ T z} ∈ nhds x := hx.2.1
      obtain ⟨z, hz, hmem⟩ := mem_closure_iff_nhds.mp hseg _ hnear
      apply (show T x ≤ T z from hz).not_gt
      rw [← infinite_strictOrbit_five_iff (ht.trans_le hx.1), (test _ hx.1 z).2]
      refine ⟨W, hw, fun w h ↦ Suspension.cost_lt_of_openSegment hpos ?_ hne hmem⟩
      exact valid_pair ((wordCost_le_iff hpos.le).mp (hx.2.2 w h))
        ((wordCost_le_iff hpos.le).mp ((hy.2.2 w h).trans hle))
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact (le_total (T y) (T x)).elim (compare hx hy) (fun h ↦ (compare hy hx h).symm)
  refine (hf.biUnion hC).subset ?_
  rintro x ⟨hx, hmin⟩
  obtain ⟨W, hw, hb⟩ := (test _ hx x).1.mp (infinite_orbit_seedThreshold hn x)
  exact mem_iUnion₂.mpr ⟨W, hw, hx, hmin, hb⟩

/-- The set of all infinite seeds and each infinite closed orbit have
identical accumulation sets. -/
theorem seed_limits {r : ℝ} (hr : criticalRadius 5 < r) :
    derivedSet {x | T x ≤ r} = closure {x | T x < r} := by
  let K := {x | T x ≤ r}
  let V := {x | T x < r}
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩
  have hv : IsOpen V := isOpen_lt (lipschitzWith_seedThreshold hn).continuous continuous_const
  have hf : (K \ closure V).Finite := by
    apply (finite_minima hr).subset
    rintro x ⟨hx, hx'⟩
    have h : r ≤ T x := le_of_not_gt fun he ↦ hx' (subset_closure he)
    refine ⟨h, ?_⟩
    have hc : (closure V)ᶜ ∈ nhds x := isClosed_closure.isOpen_compl.mem_nhds hx'
    exact Filter.mem_of_superset hc (fun _ h' ↦
      (show T x ≤ r from hx).trans (le_of_not_gt fun he ↦ h' (subset_closure he)))
  apply Subset.antisymm
  · change derivedSet K ⊆ closure V
    rw [← sdiff_union_inter K (closure V), derivedSet_union]
    exact union_subset (fun _ h ↦ (Set.Infinite.of_accPt h hf).elim)
      ((derivedSet_subset_closure _).trans (closure_minimal inter_subset_right isClosed_closure))
  · exact closure_minimal ((preperfect_iff_subset_derivedSet.mp hv.preperfect).trans
      (derivedSet_mono V K fun z h ↦ (show T z < r from h).le)) (isClosed_derivedSet K)

end TDCSG.Walls.FiniteCut
