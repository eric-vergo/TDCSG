/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.OverlapMono
import TDCSG.Supercritical.TwelveCoverArithmetic
import TDCSG.Supercritical.Midpoints
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.Statements

/-!
# The order-twelve upper overlap bound

Ten triangles cover the sector in which a first-quadrant overlap minimum can
lie. Each triangle has a word reaching the 179/1000 neighborhood of a symmetry
of the known infinite seed.
-/

/-
Main statements:
* If z ∈ overlap √(44 - 24 * √3), 0 ≤ z.re ≤ 3/5, and
  0 ≤ z.im ≤ (1 - z.re) * (2 - √3), then z has infinite order-twelve orbit.
* AllInfinite 12 12 √(44 - 24 * √3) (overlap √(44 - 24 * √3)).
* overlapSuperRadius 12 12 ≤ √(44 - 24 * √3).
-/

public section

open Complex Metric Set
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

namespace TwelveCover

local notation "s" => Real.sqrt 3
local notation "τ" => (2 - s)
local notation "R" => radius

private def vertexA : CycQ 3 := coords ⟨0, 0⟩ ⟨0, 0⟩
private def vertexB : CycQ 3 := coords ⟨-15, 10⟩ ⟨0, 0⟩
private def vertexC : CycQ 3 := coords ⟨3, 0⟩ ⟨0, 0⟩
private def vertexD : CycQ 3 := coords ⟨3, 0⟩ ⟨4, -2⟩
private def vertexE : CycQ 3 := coords ⟨0, 0⟩ ⟨10, -5⟩
private def vertexF : CycQ 3 := coords ⟨-15, 10⟩ ⟨70, -40⟩

private theorem point_A : point 5 vertexA = ⟨0, 0⟩ := by
  norm_num [vertexA, point_coords, Quad.toReal]

private theorem point_B : point 5 vertexB = ⟨2 * s - 3, 0⟩ := by
  apply Complex.ext
  · norm_num [vertexB, point_coords, Quad.toReal]
    ring
  · norm_num [vertexB, point_coords, Quad.toReal]

private theorem point_C : point 5 vertexC = ⟨3 / 5, 0⟩ := by
  norm_num [vertexC, point_coords, Quad.toReal]

private theorem point_D : point 5 vertexD = ⟨3 / 5, (1 - 3 / 5) * τ⟩ := by
  apply Complex.ext
  · norm_num [vertexD, point_coords, Quad.toReal]
  · norm_num [vertexD, point_coords, Quad.toReal]
    ring

private theorem point_E : point 5 vertexE = ⟨0, τ⟩ := by
  apply Complex.ext
  · norm_num [vertexE, point_coords, Quad.toReal]
  · norm_num [vertexE, point_coords, Quad.toReal]
    ring

private theorem point_F : point 5 vertexF = ⟨2 * s - 3, (1 - (2 * s - 3)) * τ⟩ := by
  apply Complex.ext
  · norm_num [vertexF, point_coords, Quad.toReal]
    ring
  · norm_num [vertexF, point_coords, Quad.toReal]
    nlinarith only [Twelve.sqrt_three_sq]

private theorem mem_coarse_triangles {p : ℂ} (hx₀ : 0 ≤ p.re) (hxw : p.re ≤ 3 / 5)
    (hy₀ : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * τ) :
    let A := point 5 vertexA
    let B := point 5 vertexB
    let C := point 5 vertexC
    let D := point 5 vertexD
    let E := point 5 vertexE
    let F := point 5 vertexF
    p ∈ convexHull ℝ ({A, B, E} : Set ℂ) ∨ p ∈ convexHull ℝ ({B, E, F} : Set ℂ) ∨
    p ∈ convexHull ℝ ({B, C, D} : Set ℂ) ∨ p ∈ convexHull ℝ ({B, D, F} : Set ℂ) := by
  simpa only [point_A, point_B, point_C, point_D, point_E, point_F] using
    mem_overlap_sector_triangles (b := 2 * s - 3) (w := 3 / 5) (t := τ)
      (by linarith [Twelve.sqrt_three_bounds.1]) (by linarith [Twelve.sqrt_three_bounds.2])
      (by norm_num) (by linarith [Twelve.sqrt_three_bounds.2]) hx₀ hxw hy₀ hyt

private def seed : CycQ 3 := coords ⟨20, -10⟩ ⟨-40, 20⟩
private def conjSeed : CycQ 3 := coords ⟨20, -10⟩ ⟨40, -20⟩
private def negConjSeed : CycQ 3 := coords ⟨-20, 10⟩ ⟨-40, 20⟩

local notation "seeds" =>
  ({Twelve.pStar, -Twelve.pStar, conj Twelve.pStar, -conj Twelve.pStar} : Set ℂ)

private theorem seed_mem : point 10 seed ∈ seeds := by
  left
  apply Complex.ext <;> norm_num [seed, Twelve.pStar, point_coords, Quad.toReal] <;> ring

private theorem conjSeed_mem : point 10 conjSeed ∈ seeds := by
  right
  right
  left
  apply Complex.ext <;> norm_num [conjSeed, Twelve.pStar, point_coords, Quad.toReal] <;> ring

private theorem negConjSeed_mem : point 10 negConjSeed ∈ seeds := by
  right
  right
  right
  apply Complex.ext <;> norm_num [negConjSeed, Twelve.pStar, point_coords, Quad.toReal] <;> ring

private theorem infinite_of_checked_triangle {p : ℂ} {w : List Letter} {x y z target : CycQ 3}
    (hp : p ∈ overlap R) (hseed : point 10 target ∈ seeds)
    (ht : p ∈ convexHull ℝ ({point 10 x, point 10 y, point 10 z} : Set ℂ))
    (hx : check target w x = true) (hy : check target w y = true) (hz : check target w z = true) :
    (orbit 12 12 R R p).Infinite := by
  obtain ⟨q, hq, hball⟩ := orbit_meets_ball_of_check hp ht hx hy hz
  rw [← CriticalRadius.orbit_eq_of_mem hq]
  exact infinite_orbit_of_mem_seed_symmetry_ball (by decide)
    (CriticalRadius.infinite_orbit_pStar_twelve le_rfl) hseed seed_radius_add_margin_le hball

open Letter

private def wordToNegConj : List Letter := [b, a, b, aInv, bInv, a, a]
private def wordOnRight : List Letter := [a, b, a, b, aInv, b, a, bInv, bInv]

private theorem cover {p : ℂ} (hp : p ∈ overlap R) (hx₀ : 0 ≤ p.re) (hxw : p.re ≤ 3 / 5)
    (hy₀ : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * τ) :
    (orbit 12 12 R R p).Infinite := by
  rcases mem_coarse_triangles hx₀ hxw hy₀ hyt with h | h | h | h
  · rcases mem_midpoint_triangle h with h | h | h | h
    · exact infinite_of_checked_triangle (w := [b])
        (x := vertexA + vertexA) (y := vertexA + vertexB) (z := vertexA + vertexE)
        hp conjSeed_mem (by simpa only [point_double, point_midpoint] using h)
        (by decide) (by decide) (by decide)
    · exact infinite_of_checked_triangle (w := [aInv, bInv, aInv, bInv, aInv, b, a, bInv, bInv])
        (x := vertexA + vertexB) (y := vertexB + vertexB) (z := vertexB + vertexE)
        hp seed_mem (by simpa only [point_double, point_midpoint] using h)
        (by decide) (by decide) (by decide)
    · exact infinite_of_checked_triangle (w := wordToNegConj)
        (x := vertexA + vertexE) (y := vertexB + vertexE) (z := vertexE + vertexE)
        hp negConjSeed_mem (by simpa only [point_double, point_midpoint] using h)
        (by decide) (by decide) (by decide)
    · exact infinite_of_checked_triangle (w := [b])
        (x := vertexA + vertexB) (y := vertexA + vertexE) (z := vertexB + vertexE)
        hp conjSeed_mem (by simpa only [point_midpoint] using h)
        (by decide) (by decide) (by decide)
  · rcases mem_midpoint_triangle h with h | h | h | h
    · exact infinite_of_checked_triangle
        (w := [aInv, bInv, a, bInv, aInv, b, aInv, bInv, a, a])
        (x := vertexB + vertexB) (y := vertexB + vertexE) (z := vertexB + vertexF)
        hp negConjSeed_mem (by simpa only [point_double, point_midpoint] using h)
        (by decide) (by decide) (by decide)
    · exact infinite_of_checked_triangle (w := wordToNegConj)
        (x := vertexB + vertexE) (y := vertexE + vertexE) (z := vertexE + vertexF)
        hp negConjSeed_mem (by simpa only [point_double, point_midpoint] using h)
        (by decide) (by decide) (by decide)
    · exact infinite_of_checked_triangle (w := [a])
        (x := vertexB + vertexF) (y := vertexE + vertexF) (z := vertexF + vertexF)
        hp seed_mem (by simpa only [point_double, point_midpoint] using h)
        (by decide) (by decide) (by decide)
    · exact infinite_of_checked_triangle (w := [a])
        (x := vertexB + vertexE) (y := vertexB + vertexF) (z := vertexE + vertexF)
        hp seed_mem (by simpa only [point_midpoint] using h)
        (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := wordOnRight)
      (x := vertexB + vertexB) (y := vertexC + vertexC) (z := vertexD + vertexD)
      hp seed_mem (by simpa only [point_double] using h) (by decide) (by decide) (by decide)
  · exact infinite_of_checked_triangle (w := wordOnRight)
      (x := vertexB + vertexB) (y := vertexD + vertexD) (z := vertexF + vertexF)
      hp seed_mem (by simpa only [point_double] using h) (by decide) (by decide) (by decide)

end TwelveCover

/-- Every order-twelve overlap seed in the truncated first-quadrant sector
has infinite orbit at the proposed overlap radius. -/
theorem infinite_orbit_twelve_of_mem_overlap_sector {p : ℂ}
    (hp : p ∈ overlap √(44 - 24 * √3)) (hx₀ : 0 ≤ p.re) (hxw : p.re ≤ 3 / 5)
    (hy₀ : 0 ≤ p.im) (hyt : p.im ≤ (1 - p.re) * (2 - √3)) :
    (orbit 12 12 √(44 - 24 * √3) √(44 - 24 * √3) p).Infinite :=
  TwelveCover.cover hp hx₀ hxw hy₀ hyt

/-- Every seed in the overlap has infinite orbit at the proposed order-twelve radius. -/
theorem allInfinite_overlap_twelve_at_cover_radius :
    AllInfinite 12 12 √(44 - 24 * √3) (overlap √(44 - 24 * √3)) := by
  refine ⟨⟨0, ?_⟩, fun p hp hf ↦ ?_⟩
  · have hr := TwelveCover.one_le_radius
    change (1 : ℝ) ≤ √(44 - 24 * √3) at hr
    simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter, mem_closedBall] using hr
  obtain ⟨q, hq, hx, hy, hfin, hmin⟩ := exists_quadrant_overlap_minimum (by decide) hp hf
  have hfactor : Letter.factor 12 .bInv = ⟨√3 / 2, 1 / 2⟩ := Twelve.zeta_eq
  obtain ⟨hx', hy'⟩ := overlap_minimum_le_sector hq
    (congrArg Complex.re hfactor) (congrArg Complex.im hfactor) hmin
  have hr : √(44 - 24 * √3) < 8 / 5 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [Twelve.sqrt_three_bounds.1])
  exact infinite_orbit_twelve_of_mem_overlap_sector hq hx (by linarith) hy
    (by nlinarith only [hy']) hfin

/-- The order-twelve threshold for all overlap orbits to be infinite is at most
the radius of the explicit ten-triangle cover. -/
theorem overlapSuperRadius_twelve_le : overlapSuperRadius 12 12 ≤ √(44 - 24 * √3) :=
  (allInfinite_overlap_iff (admissible_of_seven_le (by decide) (by decide))).mp
    allInfinite_overlap_twelve_at_cover_radius

end TDCSG.Supercritical
