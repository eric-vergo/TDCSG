/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Group
import TDCSG.Supercritical.LocalShifts
import Mathlib.Algebra.Polynomial.Roots

/-!
# Transport of infinitude under a radius increase

Moving the seed by at most the radius increase allows replay of every old orbit path.
The perturbation can take only finitely many orientations, so replay preserves infinitude.
-/

public section

open Metric Polynomial Set

namespace TDCSG.Supercritical

/-- Increasing both radii by at least the displacement of the seed preserves infinitude,
including when the displacement equals the increase. The orders may differ. -/
theorem infinite_orbit_of_dist_le_radius_sub {m n : ℕ} {s r : ℝ} {p q : ℂ}
    (hm : 0 < m) (hn : 0 < n) (hd : dist q p ≤ r - s)
    (hp : (orbit m n s s p).Infinite) :
    (orbit m n r r q).Infinite := by
  intro hq
  let U := nthRootsFinset (m.lcm n) (1 : ℂ)
  refine hp (((hq.prod U.finite_toSet).image fun z : ℂ × ℂ ↦ z.1 - z.2 * (q - p)).subset ?_)
  intro x hx
  obtain ⟨u, hu, ht⟩ := exists_orbit_transport_of_mem hm hn (s := r) hx
  refine ⟨(x + u * (q - p), u), ⟨ht q (mem_closedBall.mpr hd),
    (mem_nthRootsFinset (Nat.lcm_pos hm hn) _).mpr hu⟩, ?_⟩
  exact add_sub_cancel_right _ _

end TDCSG.Supercritical
