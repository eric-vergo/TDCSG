/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.CutDescentLimits
public import TDCSG.Supercritical.FiveEndpoint

/-!
# Fivefold threshold sublevels and their thickenings

The closed seed sublevel contains the closure of every infinite orbit at its radius.
Its closed neighbourhood of radius equal to the radius increment lies in the
closure of the higher strict sublevel.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Walls.FiniteCut

namespace TDCSG.Walls.OrbitMeter

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5

/-- The seeds with infinite closed orbits at radius `r`. -/
def closedSublevel (r : ℝ) : Set ℂ := {z | T z ≤ r}

/-- The closure of the strict seed sublevel at radius `r`. -/
noncomputable def strictSublevelClosure (r : ℝ) : Set ℂ := closure {z | T z < r}

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

theorem criticalRadius_le_of_infinite {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    R ≤ r :=
  criticalRadius_le (infinite_GG_of_infinite_orbit hx)

theorem zero_mem_closedSublevel {r : ℝ} (hr : R ≤ r) : 0 ∈ closedSublevel r :=
  ((infinite_orbit_iff_seedThreshold_le five_radii).mp five_critical_coexistence.1).trans hr

theorem zero_mem_strictSublevelClosure {r : ℝ} (hr : R < r) :
    0 ∈ strictSublevelClosure r :=
  subset_closure (((infinite_orbit_iff_seedThreshold_le five_radii).mp
    five_critical_coexistence.1).trans_lt hr)

theorem strictSublevelClosure_eq_empty_of_le {r : ℝ} (hr : r ≤ R) :
    strictSublevelClosure r = ∅ := by
  have he : {z : ℂ | T z < r} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦
    (show T z < r from hz).not_ge
      (hr.trans ((isLeast_seedThreshold five_radii).2 (mem_range_self z)))
  change closure {z : ℂ | T z < r} = ∅
  rw [he, closure_empty]

theorem isClosed_closedSublevel (r : ℝ) : IsClosed (closedSublevel r) :=
  isClosed_le (lipschitzWith_seedThreshold five_radii).continuous continuous_const

theorem strictSublevelClosure_subset_closedSublevel (r : ℝ) :
    strictSublevelClosure r ⊆ closedSublevel r :=
  closure_minimal (fun _ hz ↦ (show T _ < r from hz).le) (isClosed_closedSublevel r)

theorem closedSublevel_subset_closedUnion (r : ℝ) : closedSublevel r ⊆ closedUnion r :=
  fun _ hz ↦ setOf_infinite_orbit_subset_diskUnion 5 r
    ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hz)

theorem isCompact_closedSublevel (r : ℝ) : IsCompact (closedSublevel r) :=
  ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_closedSublevel r) (closedSublevel_subset_closedUnion r)

theorem isCompact_strictSublevelClosure (r : ℝ) : IsCompact (strictSublevelClosure r) :=
  (isCompact_closedSublevel r).of_isClosed_subset isClosed_closure
    (strictSublevelClosure_subset_closedSublevel r)

theorem isBounded_closedSublevel (r : ℝ) : Bornology.IsBounded (closedSublevel r) :=
  (isCompact_closedSublevel r).isBounded

theorem isBounded_strictSublevelClosure (r : ℝ) :
    Bornology.IsBounded (strictSublevelClosure r) :=
  (isCompact_strictSublevelClosure r).isBounded

theorem closure_orbit_subset_closedSublevel {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    closure (O r r x) ⊆ closedSublevel r := by
  apply closure_minimal _ (isClosed_closedSublevel r)
  intro z hz
  exact (infinite_orbit_iff_seedThreshold_le five_radii).mp ((orbit_eq_of_mem hz).symm ▸ hx)

theorem strictSublevelClosure_subset_closure_orbit {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    strictSublevelClosure r ⊆ closure (O r r x) := by
  rcases le_or_gt r R with hr | hr
  · rw [strictSublevelClosure_eq_empty_of_le hr]
    exact empty_subset _
  · change closure {z | T z < r} ⊆ closure (O r r x)
    rw [← common_limits hr hx]
    exact derivedSet_subset_closure _

theorem isCompact_closure_orbit {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    IsCompact (closure (O r r x)) :=
  (isCompact_closedSublevel r).of_isClosed_subset isClosed_closure
    (closure_orbit_subset_closedSublevel hx)

theorem isBounded_orbit {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    Bornology.IsBounded (O r r x) :=
  (isCompact_closure_orbit hx).isBounded.subset subset_closure

/-- Negation exchanges the disks and preserves the seed threshold. -/
@[simp]
theorem seedThreshold_neg (x : ℂ) : T (-x) = T x := by
  have h (z : ℂ) : T (-z) ≤ T z :=
    (infinite_orbit_iff_seedThreshold_le five_radii).mp
      (infinite_of_injOn_mapsTo neg_injective.injOn
        (fun _ hy ↦ CriticalRadius.FoldedWalk.neg_mem_orbit (by decide) hy)
        (infinite_orbit_seedThreshold five_radii z))
  exact (h x).antisymm (by simpa using h (-x))

theorem neg_image_closedSublevel (r : ℝ) : Neg.neg '' closedSublevel r = closedSublevel r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [closedSublevel] using hw
  · intro hz
    exact ⟨-z, by simpa [closedSublevel] using hz, neg_neg z⟩

theorem neg_image_strictSublevelClosure (r : ℝ) :
    Neg.neg '' strictSublevelClosure r = strictSublevelClosure r := by
  have h : MapsTo (Neg.neg : ℂ → ℂ) {z | T z < r} {z | T z < r} :=
    fun z hz ↦ show T (-z) < r by simpa only [seedThreshold_neg] using (show T z < r from hz)
  have hc := h.closure continuous_neg
  exact hc.image_subset.antisymm fun z hz ↦ ⟨-z, hc hz, neg_neg z⟩

/-- Every closed ball of radius `s - r` centred in the closed sublevel at
`r < s` lies in the closure of the strict sublevel at `s`. -/
theorem closedBall_subset_strictSublevelClosure {r s : ℝ} (hrs : r < s) {z : ℂ}
    (hz : z ∈ closedSublevel r) : closedBall z (s - r) ⊆ strictSublevelClosure s := by
  rw [← closure_ball _ (sub_pos.mpr hrs).ne']
  apply closure_mono
  intro w hw
  have h := (lipschitzWith_seedThreshold five_radii).dist_le_mul w z
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff] at h
  exact show T w < s from by linarith [h.1, mem_ball.mp hw, (show T z ≤ r from hz)]

/-- The same thickening applies to the closure of the strict sublevel. -/
theorem strictSublevelClosure_thickening {r s : ℝ} (hrs : r < s) {z : ℂ}
    (hz : z ∈ strictSublevelClosure r) : closedBall z (s - r) ⊆ strictSublevelClosure s :=
  closedBall_subset_strictSublevelClosure hrs (strictSublevelClosure_subset_closedSublevel r hz)

/-- Any infinite orbit, including one at the first radius, thickens into the
derived set of every infinite orbit at a higher radius. -/
theorem closure_orbit_thickening {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) (hrs : r < s) {z : ℂ} (hz : z ∈ closure (O r r x)) :
    closedBall z (s - r) ⊆ derivedSet (O s s y) := by
  rw [common_limits ((criticalRadius_le_of_infinite hx).trans_lt hrs) hy]
  exact closedBall_subset_strictSublevelClosure hrs (closure_orbit_subset_closedSublevel hx hz)

end TDCSG.Walls.OrbitMeter
