/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusDensity
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Supercritical.DescentAngle

/-!
# Strict orbit classification from the annulus bounds

The strict orbit is infinite exactly when the seed belongs to some smaller
active core. At radius two only the centres are exceptional inside the open union.
-/

public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Supercritical.Annulus

variable {m n k : ℕ} {s a K : ℝ} {p c b : ℂ}

/-- Above the overlap threshold, infinitude for the strict action is equivalent
to reaching the overlap with slack in the radius. -/
theorem infinite_smaller_iff (had : Admissible m n) (hu : overlapSuperRadius m n < s) :
    (smaller m n s p).Infinite ↔ ∃ r < s, p ∈ activeCore m n r := by
  constructor
  · intro hi
    by_contra! h
    apply hi
    refine ((finite_rotOrbit m leftCenter p).union (finite_rotOrbit n rightCenter p)).subset ?_
    rintro x ⟨r, hr, hx⟩
    rw [orbit_eq_of_notMem_activeCore (h r hr)] at hx
    rcases hx with ((rfl | ⟨-, hl⟩) | ⟨-, hr⟩)
    · exact Or.inl (mem_rotOrbit_self ..)
    · exact Or.inl hl
    · exact Or.inr hr
  rintro ⟨r, hr, hp⟩
  obtain ⟨x, hx, hl, hb⟩ := mem_activeCore_iff.mp hp
  let t := max r (overlapSuperRadius m n)
  have hrt : r ≤ t := le_max_left ..
  have hxt := orbit_mono m n hrt hrt p hx
  have hyt : x ∈ overlap t :=
    ⟨closedBall_subset_closedBall hrt hl, closedBall_subset_closedBall hrt hb⟩
  have hi := ((allInfinite_overlap_iff had).mpr (le_max_right ..)).2 x hyt
  rw [orbit_eq_of_mem hxt] at hi
  exact hi.mono fun _ hz ↦ ⟨t, max_lt hr hu, hz⟩

/-- An infinite strict orbit has the full active core as its closure. -/
theorem closure_smaller_eq (had : Admissible m n) (hu : overlapSuperRadius m n < s)
    (B : Bounds m s a K) (D : Bounds n s a K) (hp : ∃ r < s, p ∈ activeCore m n r) :
    closure (smaller m n s p) = activeCore m n s := by
  obtain ⟨r, hr, hp⟩ := hp
  obtain ⟨x, hx, hl, hb⟩ := mem_activeCore_iff.mp hp
  have ha : p ∈ activeCore m n s := mem_activeCore_iff.mpr
    ⟨x, orbit_mono m n hr.le hr.le p hx,
      closedBall_subset_closedBall hr.le hl, closedBall_subset_closedBall hr.le hb⟩
  have h : Stable m n s (closure (smaller m n s p)) :=
    strict_orbit (by linarith [had.left_le]) (by linarith [had.right_le]) p
  refine Subset.antisymm ?_ (h.core had hu B D (x := x)
    ⟨closedBall_subset_ball hr hl, closedBall_subset_ball hr hb⟩
    (subset_closure ⟨r, hr, hx⟩))
  rw [← closure_eq had hu B D ha]
  apply closure_mono
  rintro y ⟨t, ht, hy⟩
  exact orbit_mono m n ht.le ht.le p hy

private theorem reach_two (hk : 3 ≤ k) (hbc : ‖b - c‖ = 2)
    (hg : ∀ t, diskPerm k c t ∈ GG m n t t)
    (hp : p ∈ ball c 2) (hne : p ≠ c) :
    ∃ r < (2 : ℝ), ∃ y ∈ orbit m n r r p, y ∈ closedBall c r ∩ closedBall b r := by
  obtain ⟨i, hi⟩ := exists_nearest_power hk (b - c) (p - c)
  let y := c + Letter.factor k .a ^ i * (p - c)
  have hd := mem_ball.mp hp
  have he : dist y b < 2 := by
    rw [dist_comm, dist_eq_norm, show y = _ from rfl, ← sub_sub]
    rw [dist_eq_norm] at hd
    rw [hbc] at hi
    change ‖b - c - Letter.factor k .a ^ i * (p - c)‖ ^ 2 ≤ _ at hi
    nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
  let r := max (dist p c) (dist y b)
  have hpc : dist p c ≤ r := le_max_left ..
  refine ⟨r, max_lt hd he, y, turn_mem hg (mem_closedBall.mpr hpc) i,
    mem_closedBall.mpr ?_, mem_closedBall.mpr (le_max_right ..)⟩
  rw [dist_eq_norm, show y = _ from rfl, add_sub_cancel_left, norm_mul, norm_pow,
    Letter.norm_factor, one_pow, one_mul, ← dist_eq_norm]
  exact hpc

/-- Strict orbits of noncentral points in the open union at radius two. -/
theorem closure_smaller_two (had : Admissible m n) (hu : overlapSuperRadius m n < 2)
    (hp : p ∈ openUnion 2) (hl : p ≠ leftCenter) (hr : p ≠ rightCenter) :
    closure (smaller m n 2 p) = closedUnion 2 := by
  obtain ⟨hm, hn⟩ := seven_le_of_overlapSuperRadius_lt_two had hu
  obtain ⟨a, B, D⟩ := exists_bounds_two hm hn
  rw [← activeCore_eq_closedUnion had.left_le had.right_le (le_refl (2 : ℝ))]
  apply closure_smaller_eq had hu B D
  rcases hp with hp | hp
  · obtain ⟨r, h, y, hy, hy'⟩ := reach_two had.left_le centres_dist
      (fun t ↦ permA_mem_GG m n t t) hp hl
    exact ⟨r, h, mem_activeCore_iff.mpr ⟨y, hy, hy'⟩⟩
  · obtain ⟨r, h, y, hy, hyr, hyl⟩ := reach_two had.right_le (b := leftCenter)
      (by rw [norm_sub_rev, centres_dist]) (fun t ↦ permB_mem_GG m n t t) hp hr
    exact ⟨r, h, mem_activeCore_iff.mpr ⟨y, hy, hyl, hyr⟩⟩

/-- Each remaining point has a singleton strict orbit at two. -/
theorem smaller_two_singleton (hp : p ∉ openUnion 2 ∨ p = leftCenter ∨ p = rightCenter) :
    smaller m n 2 p = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨0, by norm_num, mem_orbit_self ..⟩)
  rintro x ⟨r, hr, hx⟩
  have h : dist rightCenter leftCenter = 2 := by rw [dist_eq_norm, centres_dist]
  refine orbit_subset (mem_singleton p) (diskPerm_mem_preserving_of_finite (finite_singleton p) ?_)
    (diskPerm_mem_preserving_of_finite (finite_singleton p) ?_) hx
  · rintro y rfl hy
    have ht := (mem_closedBall.mp hy).trans_lt hr
    rcases hp with hp | rfl | rfl
    · exact (hp (Or.inl ht)).elim
    · simp [rotation]
    · exact (ht.ne h).elim
  · rintro y rfl hy
    have ht := (mem_closedBall.mp hy).trans_lt hr
    rcases hp with hp | rfl | rfl
    · exact (hp (Or.inr ht)).elim
    · exact (ht.ne ((dist_comm ..).trans h)).elim
    · simp [rotation]

end TDCSG.Supercritical.Annulus

namespace TDCSG.Supercritical

open Annulus

variable {n : ℕ} {p : ℂ} {s : ℝ}

theorem closure_strictOrbit_two_of_overlapSuperRadius_lt (h : Admissible n n)
    (hu : overlapSuperRadius n n < 2) (hp : p ∈ openUnion 2)
    (hl : p ≠ leftCenter) (hr : p ≠ rightCenter) :
    closure (strictOrbit n 2 p) = closedUnion 2 :=
  closure_smaller_two h hu hp hl hr

theorem closure_strictOrbit_eq_activeCore_eight (h : overlapSuperRadius 8 8 < s)
    (h2 : s ≤ 2) (hp : (strictOrbit 8 s p).Infinite) :
    closure (strictOrbit 8 s p) = activeCore 8 8 s := by
  have had : Admissible 8 8 := admissible_of_seven_le (by decide) (by decide)
  exact closure_smaller_eq had h (bounds_eight h h2) (bounds_eight h h2)
    ((infinite_smaller_iff had h).mp hp)

theorem closure_strictOrbit_eq_activeCore_twelve (h : overlapSuperRadius 12 12 < s)
    (h2 : s ≤ 2) (hp : (strictOrbit 12 s p).Infinite) :
    closure (strictOrbit 12 s p) = activeCore 12 12 s := by
  have had : Admissible 12 12 := admissible_of_seven_le (by decide) (by decide)
  exact closure_smaller_eq had h (bounds_twelve h h2) (bounds_twelve h h2)
    ((infinite_smaller_iff had h).mp hp)

end TDCSG.Supercritical
