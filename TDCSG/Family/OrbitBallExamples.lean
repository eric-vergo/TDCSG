/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetOrders
public import TDCSG.Family.OrbitBall
import TDCSG.CriticalRadius.DenseCosetInterior
import TDCSG.CriticalRadius.SevenChordCopy

/-!
# Split cubes from dense coset walks

A dense coset walk gives an orbit closure with interior, so the uniform width
conclusion applies above its radius. The order-seven close pair supplies an example.
-/

@[expose] public section

open Metric TDCSG.Family

namespace TDCSG.CriticalRadius

/-- A dense coset walk gives split cubes of uniformly positive width at every larger
radius, with a word bound that can depend on the radius. -/
theorem HasDenseCosetWalk.exists_hasSplitCube_forall_gt {n : ℕ} {R : ℝ}
    (h : HasDenseCosetWalk n R) :
    ∃ ε > 0, ∀ r > R, ∃ M, HasSplitCube n r M ε := by
  obtain ⟨p, x, ρ, hρ, hball, _⟩ := h.exists_ball_subset_closure_orbit
  exact exists_hasSplitCube_forall_gt_of_interior_closure_orbit_nonempty
    (p := p) ⟨x, interior_maximal hball isOpen_ball (mem_ball_self hρ)⟩

end TDCSG.CriticalRadius

namespace TDCSG.Seven

/-- The close pair gives order-seven split cubes of uniformly positive width above
radius `1.623576492`. -/
theorem exists_hasSplitCube_forall_gt_closePair :
    ∃ ε > 0, ∀ r > (1.623576492 : ℝ), ∃ M, HasSplitCube 7 r M ε :=
  hasDenseCosetWalk_closePair.exists_hasSplitCube_forall_gt

end TDCSG.Seven

end
