/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.FoldContinuity
public import TDCSG.Walls.PlaneFold
public import TDCSG.Walls.TransversalAreaOrbit

/-!
# Continuity of one-site disk folds

An exact one-site displacement encoding with infinite image orbits is
discontinuous on every nonempty open patch. This applies to the explicit
Penrose folds throughout their construction range and to general one-site
Penrose displacement encodings from the fivefold necklace radius.
-/

@[expose] public section

open MeasureTheory Set TDCSG.Supercritical TDCSG.Supercritical.Necklace

namespace TDCSG

variable {m n k : ℕ} {s t r ρ : ℝ} {F a η : ℂ → ℂ} {U : Set ℂ}

/-- A Borel embedding into the two disks that recovers the displacement from a
countably valued measurable address cannot be continuous on a nonempty open patch
if every encoded orbit is infinite. -/
theorem not_continuousOn_of_orbit_displacement (hU : IsOpen U) (hne : U.Nonempty)
    (hF : MeasurableEmbedding F) (hsub : range F ⊆ diskUnion s t)
    (hi : ∀ x, (orbit m n s t (F x)).Infinite) (ha : Measurable a) (hc : (range a).Countable)
    (hsep : ∀ x y, F y ∈ orbit m n s t (F x) → x - a x = y - a y) : ¬ ContinuousOn F U :=
  not_continuousOn_of_volume_range_eq_zero hU hne hF.injective
    (volume_range_eq_zero_of_orbit_displacement hF hsub hi ha hc hsep)

namespace Five.Label

/-- The fivefold closed union supplies orbit infinitude from the necklace radius. -/
theorem not_continuousOn_of_orbit_planeResidual (hU : IsOpen U) (hne : U.Nonempty)
    (hr : necklaceRadius 5 ≤ r) (hF : MeasurableEmbedding F) (hsub : range F ⊆ closedUnion r)
    (hsep : ∀ x y, F y ∈ orbit 5 5 r r (F x) → planeResidual k x = planeResidual k y) :
    ¬ ContinuousOn F U :=
  not_continuousOn_of_volume_range_eq_zero hU hne hF.injective
    (volume_range_eq_zero_of_orbit_planeResidual hr hF hsub hsep)

namespace PlaneChartData

/-- The explicit fold is discontinuous on every nonempty open patch, including
those wholly inside one nearest-vertex cell. -/
theorem fold_not_continuousOn (h : PlaneChartData s ρ n η) (k : ℕ) (hU : IsOpen U)
    (hne : U.Nonempty) : ¬ ContinuousOn (planeFold k n η) U :=
  not_continuousOn_of_volume_range_eq_zero hU hne (h.fold_embedding k).injective
    (h.volume_range_fold k)

/-- The seed map already has no nonempty open patch of continuity, prior to
selecting any address. -/
theorem seed_not_continuousOn (h : PlaneChartData s ρ n η) (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ ContinuousOn η U :=
  not_continuousOn_of_volume_range_eq_zero hU hne h.embedding.injective (h.volume_range 0).1

end PlaneChartData

end Five.Label

end TDCSG

end
