/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Five
public import TDCSG.Continuation.Radius
import TDCSG.Supercritical.FiveCover

/-!
# An attained radius with a genuinely closed turn

From the upper corner turn clockwise about the right centre. The resulting
vertex lies exactly on the left disk boundary. A clockwise left turn there
enters the dense strict class and has no strictly cheaper representative.
-/

@[expose] public section

open Set Metric TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.Letter
open scoped ENNReal Topology

namespace TDCSG.Continuation

local notation "S" => necklaceRadius 5

/-- The necklace vertex at which the corner word changes disks. -/
noncomputable def fiveContact : ℂ := b.glob 5 (necklacePoint 5)

theorem fiveContact_mem : fiveContact ∈ fiveNecklace := by
  rw [← five_strictOrbit_corner]
  have hb : necklacePoint 5 ∈ closedBall b.center 2 := by
    have h := Necklace.necklaceLeft_dist (n := 5) le_rfl
      (Necklace.necklacePoint_neg_mem_left le_rfl)
    rw [leftCenter, dist_neg_neg, necklace_inner_five] at h
    change dist (necklacePoint 5) 1 ≤ 2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  refine ⟨2, two_lt_necklaceRadius_five, ?_⟩
  rw [fiveContact, ← Letter.perm_apply_of_mem hb]
  exact apply_mem_orbit (Letter.perm_mem_GG _ _ _) (mem_orbit_self _ _ _ _ _)

/-- After the left turn the remaining word reaches the central ball strictly. -/
theorem five_exit_dense : closure (strictOrbit 5 S (a.glob 5 fiveContact)) = closedUnion S := by
  obtain ⟨h, r, hr, z, hz, hz'⟩ := five_cover_exit
  have hx : a.glob 5 fiveContact ∈ closedUnion S := by
    left
    change dist _ a.center ≤ _
    rw [Letter.dist_glob]
    exact h
  apply Subset.antisymm ((closure_mono (strictOrbit_subset_orbit _ _ _)).trans
    (closure_orbit_subset_closedUnion hx))
  rw [← strictOrbit_eq_of_mem (show z ∈ strictOrbit 5 S (a.glob 5 fiveContact)
    from ⟨r, hr, hz⟩)]
  exact five_strict_core hz'

/-- No strictly interior path reaches the same endpoint, even with different rotation. -/
theorem five_exit_not_strict : a.glob 5 fiveContact ∉ strictOrbit 5 S fiveContact := by
  intro h
  have he := five_exit_dense
  rw [strictOrbit_eq_of_mem h] at he
  exact ((five_closed_comparison (openUnion_subset_closedUnion S
    (fiveNecklace_subset_openUnion fiveContact_mem))).2.mpr (.inr fiveContact_mem)) he

/-- The infimum over all words for the left turn is attained by one letter. -/
theorem five_exit_radius :
    dist fiveContact leftCenter = S ∧ Active 5 S (a.glob 5) fiveContact ∧
    radius 5 (a.glob 5) fiveContact = ENNReal.ofReal S := by
  have h : fiveContact ∈ closedBall a.center S := five_cover_exit.1
  have ha : Active 5 S (a.glob 5) fiveContact := ⟨[a], rfl, h, h, trivial⟩
  have hr : radius 5 (a.glob 5) fiveContact = ENNReal.ofReal S := by
    refine ha.radius_le.eq_of_not_lt fun hlt ↦ ?_
    obtain ⟨s, hs, w, hw, hv⟩ :=
      (radius_lt_iff (by linarith [two_lt_necklaceRadius_five])).mp hlt
    apply five_exit_not_strict
    refine ⟨s, hs, ?_⟩
    have he : applyWord 5 s w fiveContact = globalWord 5 w fiveContact := by
      simpa using applyWord_segment hv (s := 0) (by simp)
    rw [← hw, ← he]
    exact applyWord_mem_orbit w (mem_orbit_self _ _ _ _ _)
  refine ⟨(mem_closedBall.mp h).eq_of_not_lt ?_, ha, hr⟩
  intro hlt
  have hp : 0 < S := by linarith [two_lt_necklaceRadius_five]
  have h' : fiveContact ∈ closedBall a.center (dist fiveContact a.center) :=
    mem_closedBall.mpr le_rfl
  have ht := (radius_lt_iff hp).mpr
    ⟨_, hlt, (show Active 5 (dist fiveContact a.center) (a.glob 5) fiveContact
      from ⟨[a], rfl, h', h', trivial⟩)⟩
  exact hr.not_lt ht

/-- Every sufficiently close distinct seed has a dense strict orbit. -/
theorem five_nearby_dense {p : ℂ} (hp : p ∈ fiveNecklace) :
    ∀ᶠ x in 𝓝[≠] p, closure (strictOrbit 5 S x) = closedUnion S := by
  have ho : IsOpen (openUnion S) := isOpen_ball.union isOpen_ball
  have hc : IsClosed (fiveNecklace \ {p}) := fiveNecklace_finite.sdiff.isClosed
  have hn : p ∈ (fiveNecklace \ {p})ᶜ := by simp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (fiveNecklace_subset_openUnion hp)),
    mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn), self_mem_nhdsWithin]
    with x hx hx' hxne
  by_contra h
  apply hx'
  exact ⟨five_exceptional_set.subset ⟨hx, h⟩, hxne⟩

end TDCSG.Continuation
