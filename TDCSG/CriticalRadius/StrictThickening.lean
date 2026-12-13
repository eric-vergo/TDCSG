/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.GDelta.Basic
public import TDCSG.CriticalRadius.FrameBall
public import TDCSG.CriticalRadius.MinimalInteriorIsolation
public import TDCSG.CriticalRadius.SeedThreshold
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Open classes of equal strict orbit closure

Suppose a seed admits independent small shifts at every radius above `r`. At a larger
radius `s` the points sharing its strict orbit closure form an open set, exactly the union of
the strict orbit closures at intermediate radii. The increase in radius gives a lower bound
on the size of the neighborhood gained around each such closure.

A minimal strict set outside every finite union of lines supplies such shifts at each
of its points, even when the set has empty interior.
-/

@[expose] public section

open Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- The seeds with the same strict orbit closure as `p` at radius `s`. -/
def strictOrbitClass (n : ℕ) (s : ℝ) (p : ℂ) : Set ℂ :=
  {x | closure (strictOrbit n s x) = closure (strictOrbit n s p)}

variable {n : ℕ} {r s t : ℝ} {p x : ℂ} {K : Set ℂ}

/-- Strict moves preserve the class of a seed. -/
theorem strictOrbit_subset_strictOrbitClass (hx : x ∈ strictOrbitClass n s p) :
    strictOrbit n s x ⊆ strictOrbitClass n s p :=
  fun _ hy ↦ (congrArg closure (strictOrbit_eq_of_mem hy)).trans hx

/-- Each class lies in the corresponding strict orbit closure. -/
theorem strictOrbitClass_subset_closure (n : ℕ) (s : ℝ) (p : ℂ) :
    strictOrbitClass n s p ⊆ closure (strictOrbit n s p) := by
  intro x hx
  change closure (strictOrbit n s x) = _ at hx
  exact hx.subset (subset_closure (mem_strictOrbit_self n s x))

/-- The strict orbit is dense in its class. -/
theorem closure_strictOrbitClass (n : ℕ) (s : ℝ) (p : ℂ) :
    closure (strictOrbitClass n s p) = closure (strictOrbit n s p) :=
  (closure_minimal (strictOrbitClass_subset_closure n s p) isClosed_closure).antisymm
    (closure_mono (strictOrbit_subset_strictOrbitClass (show p ∈ strictOrbitClass n s p from rfl)))

section

variable (hn : n ≠ 0) (h : ∀ u > r, HasSmallFrameBasis n u p)
include hn h

/-- The full orbit closure at any intermediate radius gains an open neighborhood in
the class at the larger radius. -/
theorem thickening_closure_orbit_subset_strictOrbitClass (hrt : r ≤ t) :
    thickening (s - t) (closure (orbit n n t t p)) ⊆ strictOrbitClass n s p := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hx
  exact closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis hn
    (fun u hu ↦ h u (hrt.trans_lt hu))
    (fun _ hu ↦ closure_mono (orbit_mono n n hu.le hu.le p) hy) (mem_ball.mpr hd)

/-- In particular the strict orbit closures grow by at least the increase in radius. -/
theorem thickening_closure_strictOrbit_subset_strictOrbitClass (hrt : r ≤ t) :
    thickening (s - t) (closure (strictOrbit n t p)) ⊆ strictOrbitClass n s p :=
  (thickening_subset_of_subset _ (closure_mono (strictOrbit_subset_orbit n t p))).trans
    (thickening_closure_orbit_subset_strictOrbitClass hn h hrt)

/-- The closed neighborhood of an earlier orbit closure lies in the later strict
orbit closure. -/
theorem cthickening_closure_orbit_subset_closure_strictOrbit (hrt : r ≤ t) (hts : t < s) :
    cthickening (s - t) (closure (orbit n n t t p)) ⊆ closure (strictOrbit n s p) := by
  rw [← closure_thickening (sub_pos.mpr hts), ← closure_strictOrbitClass]
  exact closure_mono (thickening_closure_orbit_subset_strictOrbitClass hn h hrt)

/-- A seed shares the strict orbit closure precisely when it belongs to one of the
strict orbit closures at intermediate radii. -/
theorem mem_strictOrbitClass_iff (hrs : r < s) :
    x ∈ strictOrbitClass n s p ↔ ∃ t ∈ Ioo r s, x ∈ closure (strictOrbit n t p) := by
  constructor
  · intro hx
    change closure (strictOrbit n s x) = _ at hx
    have hp := hx.symm.subset (subset_closure (mem_strictOrbit_self n s p))
    obtain ⟨z, ⟨u, hu, hz⟩, hd⟩ := Metric.mem_closure_iff.mp hp _ (sub_pos.mpr hrs)
    rw [dist_comm] at hd
    obtain ⟨t, ht, hts⟩ := exists_between (max_lt hu (lt_sub_iff_add_lt.mp hd))
    obtain ⟨hut, hdt⟩ := max_lt_iff.mp ht
    have hrt := (le_add_of_nonneg_left dist_nonneg).trans_lt hdt
    have hz' : z ∈ strictOrbit n t x := ⟨u, hut, hz⟩
    have he := closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis hn h
      (fun v _ ↦ subset_closure (mem_orbit_self n n v v p))
      (mem_ball.mpr (lt_sub_iff_add_lt.mpr hdt))
    rw [strictOrbit_eq_of_mem hz'] at he
    exact ⟨t, ⟨hrt, hts⟩, he.subset (subset_closure (mem_strictOrbit_self n t x))⟩
  · rintro ⟨t, ht, hx⟩
    exact thickening_closure_strictOrbit_subset_strictOrbitClass hn h ht.1.le
      (self_subset_thickening (sub_pos.mpr ht.2) _ hx)

/-- Sharing a strict orbit closure is an open condition above the initial radius. -/
theorem isOpen_strictOrbitClass (hrs : r < s) : IsOpen (strictOrbitClass n s p) := by
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  obtain ⟨t, ht, hxt⟩ := (mem_strictOrbitClass_iff hn h hrs).mp hx
  exact ⟨s - t, sub_pos.mpr ht.2, (ball_subset_thickening hxt _).trans
    (thickening_closure_strictOrbit_subset_strictOrbitClass hn h ht.1.le)⟩

/-- The strict orbit closure at a larger radius is the closure of its interior. -/
theorem closure_interior_closure_strictOrbit (hrs : r < s) :
    closure (interior (closure (strictOrbit n s p))) = closure (strictOrbit n s p) := by
  refine (closure_minimal interior_subset isClosed_closure).antisymm ?_
  exact (closure_strictOrbitClass n s p).symm.subset.trans
    (closure_mono (interior_maximal (strictOrbitClass_subset_closure n s p)
      (isOpen_strictOrbitClass hn h hrs)))

end

/-- The seed threshold is strictly below the radius throughout a class as soon as
this holds for one point. -/
theorem seedThreshold_lt_of_mem_strictOrbitClass (hn : (infiniteRadii n).Nonempty)
    (hp : seedThreshold n p < s) (hx : x ∈ strictOrbitClass n s p) :
    seedThreshold n x < s := by
  have hxp : p ∈ closure (strictOrbit n s x) := by
    change closure (strictOrbit n s x) = _ at hx
    exact hx.symm.subset (subset_closure (mem_strictOrbit_self n s p))
  by_contra! hle
  have he := seedThreshold_eq_of_mem_closure_strictOrbit hn
    (closure_mono (show strictOrbit n s x ⊆ strictOrbit n (seedThreshold n x) x from
      fun _ ⟨u, hu, hy⟩ ↦ ⟨u, hu.trans_le hle, hy⟩) hxp)
  exact hp.not_ge (hle.trans he.ge)

/-- Inside the strict orbit closure of an infinite seed with independent small shifts,
points whose threshold equals the larger radius form a nowhere dense set. -/
theorem isNowhereDense_seedThreshold_eq (hp : (orbit n n r r p).Infinite)
    (h : ∀ u > r, HasSmallFrameBasis n u p) (hrs : r < s) :
    IsNowhereDense {x ∈ closure (strictOrbit n s p) | seedThreshold n x = s} := by
  have hn : (infiniteRadii n).Nonempty := ⟨r, infinite_GG_of_infinite_orbit hp⟩
  have hopen := isOpen_strictOrbitClass (order_ne_zero_of_nonempty hn) h hrs
  have hnd : IsNowhereDense (frontier (strictOrbitClass n s p)) := by
    rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl,
      interior_frontier hopen.isClosed_compl]
  refine hnd.mono ?_
  rw [hopen.frontier_eq, closure_strictOrbitClass]
  exact fun _ hx ↦ ⟨hx.1, fun hc ↦ (seedThreshold_lt_of_mem_strictOrbitClass hn
    (((infinite_orbit_iff_seedThreshold_le hn).mp hp).trans_lt hrs) hc).ne hx.2⟩

/-- Every seed of a minimal strict set approximates the entire set by full moves. -/
theorem IsMinimalStrictSet.subset_closure_orbit (hK : IsMinimalStrictSet n r K) (hp : p ∈ K) :
    K ⊆ closure (orbit n n r r p) :=
  (hK.closure_orbit_inter_eq hp).symm.subset.trans (closure_mono inter_subset_left)

/-- Outside the finite line case, every point of a minimal strict set has arbitrarily
short independent frame shifts. -/
theorem IsMinimalStrictSet.hasSmallFrameBasis (hK : IsMinimalStrictSet n r K)
    (hline : ¬ CoveredByLines K) (hp : p ∈ K) : HasSmallFrameBasis n r p := by
  by_contra h
  obtain ⟨T, hT⟩ := coveredByLines_closure_orbit_of_not_hasSmallFrameBasis (hK.infinite p hp) h
  exact hline ⟨T, fun x hx ↦ hT x (hK.subset_closure_orbit hp hx)⟩

/-- Around a minimal strict set outside the finite line case, all seeds in the open
neighborhood have a common strict orbit closure containing the closed neighborhood. -/
theorem IsMinimalStrictSet.closure_strictOrbit_of_mem_thickening
    (hK : IsMinimalStrictSet n r K) (hline : ¬ CoveredByLines K) (hp : p ∈ K)
    (hrs : r < s) (hx : x ∈ thickening (s - r) K) :
    closure (strictOrbit n s x) = closure (strictOrbit n s p) ∧
      cthickening (s - r) K ⊆ closure (strictOrbit n s x) := by
  have h : ∀ u > r, HasSmallFrameBasis n u p := fun _ hu ↦
    (hK.hasSmallFrameBasis hline hp).mono hu.le
  have hsub := hK.subset_closure_orbit hp
  have he : closure (strictOrbit n s x) = closure (strictOrbit n s p) :=
    thickening_closure_orbit_subset_strictOrbitClass hK.order_ne_zero h le_rfl
      (thickening_subset_of_subset _ hsub hx)
  exact ⟨he, (cthickening_subset_of_subset _ hsub).trans
    ((cthickening_closure_orbit_subset_closure_strictOrbit hK.order_ne_zero h le_rfl hrs).trans
      he.symm.subset)⟩

end TDCSG.CriticalRadius

end
