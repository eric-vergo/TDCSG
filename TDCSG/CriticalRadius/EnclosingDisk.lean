/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.Algebraic.Integral
public import TDCSG.CriticalRadius.Attainment

/-!
# An enclosing disk for algebraic centers

For a positive rotation order, fix an infinite orbit at the critical radius. Pulling each active
disk test back along an affine isometry with algebraic coefficients gives a disk centered at
an algebraic point. The critical radius is the minimum enclosing radius of the set of these centers.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- The center `c` of an active disk pulled back along any affine isometry `z ↦ u * z + b` with
`u ^ n = 1` and algebraic `b) that takes `p` to a point of its orbit in that disk. -/
def activeCenters (n : ℕ) (r : ℝ) (p : ℂ) : Set ℂ :=
  {a | ∃ u b c : ℂ, u ^ n = 1 ∧ IsAlgebraic ℚ b ∧ c ∈ ({leftCenter, rightCenter} : Set ℂ) ∧
    u * p + b ∈ orbit n n r r p ∧ u * p + b ∈ closedBall c r ∧ a = (c - b) / u}

/-- A root of unity of positive order is algebraic over the rationals. -/
theorem isAlgebraic_of_pow_eq_one {n : ℕ} {u : ℂ} (hn : n ≠ 0)
    (hu : u ^ n = 1) : IsAlgebraic ℚ u :=
  IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (hu ▸ isAlgebraic_one)

/-- Both disk centers are algebraic over the rationals. -/
theorem isAlgebraic_of_mem_centers {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    IsAlgebraic ℚ c := by
  rcases hc with rfl | rfl
  · exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  · exact isAlgebraic_one

/-- An affine isometry preserves distance to a center after pulling that center back. -/
theorem dist_affine_eq_dist_pullback {u b p c : ℂ} (hu : ‖u‖ = 1) :
    dist (u * p + b) c = dist p ((c - b) / u) := by
  have hne : u ≠ 0 := by
    intro h
    simp [h] at hu
  have heq : u * (p - (c - b) / u) = u * p + b - c := by
    field_simp
    ring
  rw [dist_eq_norm, dist_eq_norm, ← heq, norm_mul, hu, one_mul]

/-- Each pulled-back center is algebraic over the rationals. -/
theorem isAlgebraic_of_mem_activeCenters {n : ℕ} {r : ℝ} {p a : ℂ} (hn : n ≠ 0)
    (ha : a ∈ activeCenters n r p) : IsAlgebraic ℚ a := by
  obtain ⟨u, b, c, hu, hb, hc, _, _, rfl⟩ := ha
  rw [div_eq_mul_inv]
  exact ((isAlgebraic_of_mem_centers hc).sub hb).mul (isAlgebraic_of_pow_eq_one hn hu).inv

/-- The original seed encloses the pulled-back centers at the original radius. -/
theorem activeCenters_subset_closedBall {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0) :
    activeCenters n r p ⊆ closedBall p r := by
  rintro _ ⟨u, _, _, hu, _, _, _, hmem, rfl⟩
  rwa [mem_closedBall, dist_comm, ← dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one hu hn)]

/-- A disk containing the seed contributes its own center through the identity isometry. -/
theorem mem_activeCenters_of_mem_closedBall {n : ℕ} {r : ℝ} {p c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : p ∈ closedBall c r) :
    c ∈ activeCenters n r p := by
  refine ⟨1, 0, c, one_pow _, isAlgebraic_zero, hc, ?_, ?_, by simp⟩
  · simpa using mem_orbit_self n n r r p
  · simpa using hp

/-- If every pulled-back center for the orbit of `p` at `r` is at distance at most `s` from
`q`, an infinite orbit of `p` at `r` gives an infinite orbit of `q` at `s`. -/
theorem infinite_orbit_of_activeCenters_subset_closedBall {n : ℕ} {r s : ℝ} {p q : ℂ}
    (hn : n ≠ 0) (hp : (orbit n n r r p).Infinite)
    (h : activeCenters n r p ⊆ closedBall q s) : (orbit n n s s q).Infinite := by
  let u₀ : ℂ := exp (-(2 * π * I / n))
  have hu₀ : u₀ ^ n = 1 := exp_rotationAngle_pow_self hn
  have hu₀alg := isAlgebraic_of_pow_eq_one hn hu₀
  let S : Set ℂ := {z ∈ orbit n n r r p | ∃ u b : ℂ, u ^ n = 1 ∧ IsAlgebraic ℚ b ∧
    z = u * p + b ∧ u * q + b ∈ orbit n n s s q}
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hr : diskPerm n c r ∈ GG n n r r) (hs : diskPerm n c s ∈ GG n n s s) :
      MapsTo (diskPerm n c r) S S := by
    rintro _ ⟨hy, u, b, hu, hb, rfl, hq⟩
    by_cases hz : u * p + b ∈ closedBall c r
    · have ha : (c - b) / u ∈ activeCenters n r p := ⟨u, b, c, hu, hb, hc, hy, hz, rfl⟩
      have hqs : u * q + b ∈ closedBall c s := by
        rw [mem_closedBall, dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one hu hn),
          dist_comm]
        exact mem_closedBall.1 (h ha)
      have hcAlg := isAlgebraic_of_mem_centers hc
      refine ⟨apply_mem_orbit hr hy, u₀ * u, c + u₀ * (b - c), by rw [mul_pow, hu₀, hu, mul_one],
        hcAlg.add (hu₀alg.mul (hb.sub hcAlg)), ?_, ?_⟩
      · rw [diskPerm_apply, diskRotation_of_mem hz]
        simp only [rotation, u₀]
        ring
      · have heq : (u₀ * u) * q + (c + u₀ * (b - c)) = diskPerm n c s (u * q + b) := by
          rw [diskPerm_apply, diskRotation_of_mem hqs]
          simp only [rotation, u₀]
          ring
        exact heq ▸ apply_mem_orbit hs hq
    · rw [diskPerm_apply, diskRotation_of_notMem hz]
      exact ⟨hy, u, b, hu, hb, rfl, hq⟩
  have hsub : orbit n n r r p ⊆ S := by
    apply orbit_subset
    · refine ⟨mem_orbit_self n n r r p, 1, 0, one_pow _, isAlgebraic_zero, by simp, ?_⟩
      simpa using mem_orbit_self n n s s q
    · exact mem_preserving_of_mapsTo hn (iterate_genA_self hn r)
        (hmaps (by simp) (permA_mem_GG n n r r) (permA_mem_GG n n s s))
    · exact mem_preserving_of_mapsTo hn (iterate_genB_self hn r)
        (hmaps (by simp) (permB_mem_GG n n r r) (permB_mem_GG n n s s))
  intro hfin
  let T := orbit n n s s q ×ˢ (nthRootsFinset n (1 : ℂ) : Set ℂ)
  have hT : T.Finite := hfin.prod (Finset.finite_toSet _)
  apply hp ((hT.image (fun x ↦ x.1 + x.2 * (p - q))).subset ?_)
  intro y hy
  obtain ⟨_, u, b, hu, _, rfl, hq⟩ := hsub hy
  refine ⟨(u * q + b, u), ⟨hq, (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 hu⟩, ?_⟩
  dsimp
  ring

/-- For an infinite orbit at the critical radius, that radius is the least radius of a disk
covering all of its pulled-back centers. -/
theorem isLeast_enclosing_radius_activeCenters {n : ℕ} {p : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :
    IsLeast {s : ℝ | ∃ q : ℂ,
      activeCenters n (criticalRadius n) p ⊆ closedBall q s} (criticalRadius n) := by
  have hn : n ≠ 0 := by
    rintro rfl
    have h := infinite_GG_of_infinite_orbit hp
    rw [GG_eq_bot_of_eq_one (diskPerm_zero _ _) (diskPerm_zero _ _)] at h
    exact not_finite_iff_infinite.2 h inferInstance
  exact ⟨⟨p, activeCenters_subset_closedBall hn⟩, fun s ⟨q, hq⟩ ↦
    criticalRadius_le (infinite_GG_of_infinite_orbit
      (infinite_orbit_of_activeCenters_subset_closedBall hn hp hq))⟩

end TDCSG.CriticalRadius

end
