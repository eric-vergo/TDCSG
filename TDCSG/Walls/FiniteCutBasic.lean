/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RadiusEndpoint

/-!
# Lower bounds by finite barriers

The tests are strict at the proposed bound. The least barrier containing the source,
if one exists, is its strict orbit. An upper bound is instead certified by a closed word.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Continuation
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

/-- A finite side of a cut, closed under all turns strictly cheaper than the bound. -/
structure Barrier (n : ℕ) (r : ℝ) (x y : ℂ) (K : Set ℂ) : Prop where
  finite : K.Finite
  source : x ∈ K
  target : y ∉ K
  step : ∀ z ∈ K, ∀ i : Letter, (disks n).cost i z < r → (disks n).act i z ∈ K

/-- A finite certificate rooted at the first endpoint. -/
def Fence (n : ℕ) (r : ℝ) (x y : ℂ) : Prop := ∃ K, Barrier n r x y K

variable {n : ℕ} {r s : ℝ} {x y : ℂ} {K : Set ℂ}

theorem Barrier.mono (h : Barrier n r x y K) (hs : s ≤ r) : Barrier n s x y K :=
  { h with step := fun z hz i hi ↦ h.step z hz i (hi.trans_le hs) }

theorem Fence.mono (h : Fence n r x y) (hs : s ≤ r) : Fence n s x y := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.mono hs⟩

theorem Barrier.run_mem (h : Barrier n r x y K) (w : List Letter)
    {z : ℂ} (hz : z ∈ K) (hw : (disks n).price w z < r) : (disks n).run w z ∈ K := by
  induction w generalizing z with
  | nil => exact hz
  | cons i w ih =>
    rw [System.price, max_lt_iff] at hw
    exact ih (h.step z hz i hw.1) hw.2

/-- A finite barrier bounds the price of every spelling from below. -/
theorem Fence.le_endpoint (h : Fence n r x y) :
    ENNReal.ofReal r ≤ (disks n).endpoint x y := by
  obtain ⟨K, hK⟩ := h
  by_contra! hlt
  have hr := ENNReal.ofReal_pos.mp (zero_le.trans_lt hlt)
  obtain ⟨w, he, hw⟩ := (disks n).endpoint_lt_iff.mp hlt
  exact hK.target (he ▸ hK.run_mem w hK.source ((ENNReal.ofReal_lt_ofReal_iff hr).mp hw))

theorem Barrier.strictOrbit_subset (h : Barrier n r x y K) (hn : n ≠ 0) (hr : 0 < r) :
    strictOrbit n r x ⊆ K := by
  intro z hz
  obtain ⟨w, rfl, hw⟩ := (disks n).endpoint_lt_iff.mp
    ((mem_strictOrbit_iff_endpoint_lt hn hr).mp hz)
  exact h.run_mem w h.source ((ENNReal.ofReal_lt_ofReal_iff hr).mp hw)

theorem strictOrbit_barrier (hn : n ≠ 0) (hr : 0 < r) (hf : (strictOrbit n r x).Finite)
    (hy : y ∉ strictOrbit n r x) : Barrier n r x y (strictOrbit n r x) := by
  refine ⟨hf, mem_strictOrbit_self _ _ _, hy, fun z hz i hi ↦ ?_⟩
  rw [← strictOrbit_eq_of_mem hz, mem_strictOrbit_iff_endpoint_lt hn hr, System.endpoint_lt_iff]
  refine ⟨[i], rfl, (ENNReal.ofReal_lt_ofReal_iff hr).mpr ?_⟩
  exact max_lt hi hr

/-- The strict orbit is the unique least certificate. -/
theorem fence_iff (hn : n ≠ 0) (hr : 0 < r) :
    Fence n r x y ↔ (strictOrbit n r x).Finite ∧ y ∉ strictOrbit n r x := by
  constructor
  · rintro ⟨K, hK⟩
    have hs := hK.strictOrbit_subset hn hr
    exact ⟨hK.finite.subset hs, fun h ↦ hK.target (hs h)⟩
  · rintro ⟨hf, hy⟩
    exact ⟨_, strictOrbit_barrier hn hr hf hy⟩

theorem fence_iff_endpoint (hn : n ≠ 0) (hr : 0 < r) :
    Fence n r x y ↔ (strictOrbit n r x).Finite ∧ ENNReal.ofReal r ≤ (disks n).endpoint x y := by
  rw [fence_iff hn hr, mem_strictOrbit_iff_endpoint_lt hn hr, not_lt]

/-- Sharpness of a fence depends only on finiteness of the rooted strict orbit. -/
theorem fence_at_endpoint_iff (hn : n ≠ 0) (hr : 0 < r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r) :
    Fence n r x y ↔ (strictOrbit n r x).Finite := by
  rw [fence_iff_endpoint hn hr, he, and_iff_left le_rfl]

theorem either_at_endpoint_iff (hn : n ≠ 0) (hr : 0 < r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r) :
    Fence n r x y ∨ Fence n r y x ↔
      (strictOrbit n r x).Finite ∨ (strictOrbit n r y).Finite := by
  rw [fence_at_endpoint_iff hn hr he,
    fence_at_endpoint_iff hn hr (((disks n).endpoint_comm y x).trans he)]

/-- Every real upper bound for the infimum permits a path at every larger radius. -/
theorem endpoint_le_iff (hn : n ≠ 0) (hr : 0 ≤ r) :
    (disks n).endpoint x y ≤ ENNReal.ofReal r ↔ ∀ s > r, y ∈ orbit n n s s x := by
  constructor
  · intro he s hs
    have hs' := hr.trans_lt hs
    exact strictOrbit_subset_orbit n s x ((mem_strictOrbit_iff_endpoint_lt hn hs').mpr
      (he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs').mpr hs)))
  · intro h
    by_contra! hlt
    obtain ⟨t, ht, ht'⟩ := exists_between hlt
    have hfin := ht'.ne_top
    have hs := (ENNReal.ofReal_lt_iff_lt_toReal hr hfin).mp ht
    obtain ⟨s, hrs, hst⟩ := exists_between hs
    have he := (mem_strictOrbit_iff_endpoint_lt hn (hr.trans_lt hs)).mp ⟨s, hst, h s hrs⟩
    rw [ENNReal.ofReal_toReal hfin] at he
    exact he.not_ge ht'.le

theorem endpoint_le_of_mem (hn : n ≠ 0) (hr : 0 ≤ r) (hy : y ∈ orbit n n r r x) :
    (disks n).endpoint x y ≤ ENNReal.ofReal r :=
  (endpoint_le_iff hn hr).mpr fun _ hs ↦ orbit_mono n n hs.le hs.le _ hy

/-- The two tests for a sharp closed path, in terms of their actual orbit conventions. -/
theorem endpoint_eq_of_mem (hn : n ≠ 0) (hr : 0 < r)
    (hy : y ∈ orbit n n r r x) (hlt : y ∉ strictOrbit n r x) :
    (disks n).endpoint x y = ENNReal.ofReal r :=
  (endpoint_le_of_mem hn hr.le hy).antisymm
    (not_lt.mp (hlt ∘ (mem_strictOrbit_iff_endpoint_lt hn hr).mpr))

theorem endpoint_eq_of_threshold (hn : n ≠ 0) (hr : 0 < r)
    (h : ∀ s : ℝ, y ∈ orbit n n s s x ↔ r ≤ s) :
    (disks n).endpoint x y = ENNReal.ofReal r := by
  apply endpoint_eq_of_mem hn hr ((h _).mpr le_rfl)
  rintro ⟨s, hs, hy⟩
  exact hs.not_ge ((h s).mp hy)

/-- At the endpoint value, closed connectivity is exactly realization of the price. -/
theorem mem_orbit_iff_attained (hn : n ≠ 0) (hr : 0 ≤ r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r) :
    y ∈ orbit n n r r x ↔ ∃ w, (disks n).run w x = y ∧ (disks n).price w x = r := by
  constructor
  · intro hy
    obtain ⟨_, ⟨w, rfl, hw⟩, ha⟩ := (mem_orbit_iff_active hn).mp hy
    rw [← run_disks] at ha
    refine ⟨w, ha, ((wordCost_le_iff hr).mpr hw).antisymm ?_⟩
    apply (ENNReal.ofReal_le_ofReal_iff (wordCost_nonneg n w x)).mp
    rw [← he]
    exact ha ▸ ((disks n).endpoint_le_radius _ x).trans ((disks n).radius_le_price w x)
  · rintro ⟨w, rfl, hw⟩
    rw [run_disks]
    exact Active.mem_orbit ⟨w, rfl, (wordCost_le_iff hr).mp hw.le⟩

private theorem infinite_of_missed (hn : n ≠ 0) (h : ∀ s > r, y ∈ orbit n n s s x)
    (hy : y ∉ orbit n n r r x) : (orbit n n r r x).Infinite := by
  intro hf
  obtain ⟨δ, hδ, hgap⟩ := exists_wordValid_gap_of_finite hf
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_add_of_pos_right r hδ)
  obtain ⟨g, ⟨w, he, hw⟩, rfl⟩ := (mem_orbit_iff_active hn).mp (h s hs)
  exact hy (Active.mem_orbit ⟨w, he, hgap s hs' x (mem_orbit_self _ _ _ _ _) w hw⟩)

/-- A missed infimum requires two distinct infinite closed components at the value. -/
theorem infinite_both_of_missed (hn : n ≠ 0) (h : ∀ s > r, y ∈ orbit n n s s x)
    (hy : y ∉ orbit n n r r x) :
    (orbit n n r r x).Infinite ∧ (orbit n n r r y).Infinite := by
  refine ⟨infinite_of_missed hn h hy, infinite_of_missed (y := x) hn ?_ ?_⟩
  · intro s hs
    rw [orbit_eq_of_mem (h s hs)]
    exact mem_orbit_self _ _ _ _ _
  · intro hx
    apply hy
    rw [orbit_eq_of_mem hx]
    exact mem_orbit_self _ _ _ _ _

end TDCSG.Walls.FiniteCut
