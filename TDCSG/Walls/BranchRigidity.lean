/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BranchArc

/-!
# Local rigidity at continuity points

Even at multiple contacts, continuity implies preservation of all sufficiently
short distances from the point. Outside a finite list of radii depending only
on the order and word, every continuity point has one local affine formula.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TDCSG.Exterior.Branch

noncomputable section

variable {n : ℕ} {r : ℝ} {w : List Letter} {x : ℂ}

/-- A radial metric test for continuity, valid even at exceptional radii. -/
theorem continuousAt_iff_dist :
    ContinuousAt (run n r w) x ↔
      ∀ᶠ z in 𝓝 x, dist (run n r w z) (run n r w x) = dist z x := by
  constructor
  · intro h
    filter_upwards [eventually_incident n r w x] with z hz
    obtain ⟨m, hm, hc, hx⟩ := hz
    rw [run_eq hm hc, ← continuousAt_iff.mp h m hm hx, (isometry_global n _).dist_eq]
  · intro h
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [h, ball_mem_nhds x hε] with z hz hd
    rwa [hz]

/-- The action agrees with one affine subword throughout some neighbourhood. -/
def LocallyAffine (n : ℕ) (r : ℝ) (w : List Letter) (x : ℂ) : Prop :=
  ∃ m ∈ masks w, run n r w =ᶠ[𝓝 x] globalWord n (kept [] w m)

theorem LocallyAffine.continuousAt (h : LocallyAffine n r w x) :
    ContinuousAt (run n r w) x := by
  obtain ⟨m, _, he⟩ := h
  exact (isometry_global n _).continuous.continuousAt.congr he.symm

theorem locallyAffine_of_not_coincidence (hx : x ∉ coincidences n w)
    (h : ContinuousAt (run n r w) x) : LocallyAffine n r w x := by
  obtain ⟨i, ⟨hi, hc⟩, _⟩ := partition n r w x
  refine ⟨i, hi, ?_⟩
  filter_upwards [eventually_incident n r w x] with z hz
  obtain ⟨m, hm, hz, hcl⟩ := hz
  rw [run_eq hm hz, eq_of_not_coincidence hm hi hx
    ((continuousAt_iff.mp h m hm hcl).trans (run_eq hi hc))]

/-- Candidate radii of continuous contacts between unequal motions. -/
def exceptionalRadii (n : ℕ) (w : List Letter) : Set ℝ :=
  ⋃ y ∈ coincidences n w, dist y '' centres n w

theorem finite_exceptionalRadii (n : ℕ) (w : List Letter) :
    (exceptionalRadii n w).Finite :=
  (finite_coincidences n w).biUnion fun _ _ ↦ (finite_centres n w).image _

/-- The exceptional set is independent of the point, and crossings require
no additional exclusions. -/
theorem continuousAt_iff_locallyAffine (hr : r ∉ exceptionalRadii n w) :
    ContinuousAt (run n r w) x ↔ LocallyAffine n r w x := by
  refine ⟨fun h ↦ ?_, LocallyAffine.continuousAt⟩
  by_cases hx : x ∈ coincidences n w
  · have ha : ∀ a ∈ centres n w, dist x a ≠ r :=
      fun a ha he ↦ hr (mem_biUnion hx ⟨a, ha, he⟩)
    obtain ⟨m, hm, ht⟩ := off_walls ha
    exact ⟨m, hm, ht.mono fun _ hz ↦ run_eq hm hz⟩
  exact locallyAffine_of_not_coincidence hx h

end

end TDCSG.Exterior.Branch

end
