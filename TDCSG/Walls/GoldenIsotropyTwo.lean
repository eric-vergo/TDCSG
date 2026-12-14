/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenIsotropyGerm
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Supercritical.DescentAngle
import TDCSG.Supercritical.Domains

/-!
# Strict density on the earlier cores and at the order-ten union threshold

At radius two the earlier cores fill the open union except for the two
centres. Every other point in the open union has dense strict orbit.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Continuation

namespace TDCSG.Supercritical.GoldenIsotropy

variable {p q c d : ℂ} {r : ℝ}

private theorem motion_iff_strictOrbit :
    Nonempty (Motion 10 r p q) ↔ q ∈ strictOrbit 10 r p := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨s, hs, hf⟩ := a.legal
    exact ⟨s, hs, by simpa using hf.eval_mem_orbit⟩
  · rintro ⟨s, hs, hq⟩
    rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at hq
    obtain ⟨⟨u, b⟩, hf, rfl⟩ := hq
    change ReachableFrame 10 s p (u, b) at hf
    exact ⟨⟨u, s, hs, by simpa using hf⟩⟩

/-- Restricting a closed orbit to the earlier cores gives one strict orbit. -/
theorem strictOrbit_eq (hp : p ∈ earlierCore r) :
    strictOrbit 10 r p = earlierCore r ∩ orbit 10 10 r r p := by
  ext q
  rw [← motion_iff_strictOrbit, motion_nonempty_iff hp, mem_inter_iff]

private theorem open_lens (hr : overlapSuperRadius 10 10 < r)
    (hp : p ∈ ball leftCenter r ∩ ball rightCenter r) :
    ∃ s, overlapSuperRadius 10 10 ≤ s ∧ s < r ∧ p ∈ overlap s := by
  refine ⟨max (overlapSuperRadius 10 10) (max (dist p leftCenter) (dist p rightCenter)),
    le_max_left .., max_lt hr (max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2)), ?_⟩
  exact ⟨mem_closedBall.mpr ((le_max_left ..).trans (le_max_right ..)),
    mem_closedBall.mpr ((le_max_right ..).trans (le_max_right ..))⟩

/-- The strict orbit of every point in an earlier core is dense in the full
active core, including the images of the closed lens boundary. -/
theorem closure_strictOrbit (hp : p ∈ earlierCore r) :
    closure (strictOrbit 10 r p) = activeCore 10 10 r := by
  obtain ⟨t, ht, ht', hp⟩ := hp
  refine Subset.antisymm (closure_minimal
    ((strictOrbit_subset_orbit ..).trans (orbit_subset_activeCore (core_mono ht'.le hp)))
    (isCompact_activeCore ..).isClosed) ?_
  have hr := ht.trans_lt ht'
  have hr' : 1 < r := by
    rw [overlapSuperRadius_ten] at hr
    exact ((by norm_num : (1 : ℝ) < 1.64).trans TenCover.radius_bounds.1).trans hr
  have hsub : earlierCore r ⊆ closure (strictOrbit 10 r p) := by
    rintro y ⟨s, -, hs, hy⟩
    have h := closure_orbit_eq_activeCore_ten (ht.trans (le_max_left t s))
      (core_mono (le_max_left t s) hp)
    apply closure_mono (show orbit 10 10 (max t s) (max t s) p ⊆ strictOrbit 10 r p from
      fun _ hx ↦ ⟨_, max_lt ht' hs, hx⟩)
    rw [h]
    exact core_mono (le_max_right t s) hy
  apply Subset.trans _ (closure_minimal hsub isClosed_closure)
  rintro y ⟨z, hz, hy⟩
  rw [← closure_open_overlap hr'] at hz
  have turn (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hy : y ∈ rotOrbit 10 c z) : y ∈ closure (earlierCore r) := by
    obtain ⟨k, rfl⟩ := hy
    have hm : MapsTo (rotation 10 c)^[k] (ball leftCenter r ∩ ball rightCenter r)
        (earlierCore r) := by
      intro w hw
      obtain ⟨s, hu, hs, hw⟩ := open_lens hr hw
      refine ⟨s, hu, hs, w, hw, ?_⟩
      rcases hc with rfl | rfl
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
    exact hm.closure ((rotationIsometry 10 c).continuous.iterate k) hz
  exact hy.elim (turn _ (by simp)) (turn _ (by simp))

/-- All six representatives are available strictly above the overlap threshold. -/
theorem seed_mem_earlierCore (hr : overlapSuperRadius 10 10 < r) (i : Fin 6) :
    seed i ∈ earlierCore r :=
  ⟨_, le_rfl, hr, seed_mem_activeCore le_rfl i⟩

/-- Each exceptional orbit remains dense when the disk tests are strict. -/
theorem closure_strictOrbit_seed (hr : overlapSuperRadius 10 10 < r) (i : Fin 6) :
    closure (strictOrbit 10 r (seed i)) = activeCore 10 10 r :=
  closure_strictOrbit (seed_mem_earlierCore hr i)

private theorem centre_dist : dist rightCenter leftCenter = 2 := by
  norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]

/-- At radius two neither centre admits a strict move to a different point. -/
theorem strictOrbit_centre (hp : p ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    strictOrbit 10 2 p = {p} := by
  refine Subset.antisymm (strictOrbit_subset_of_rotation (by decide) ?_ rfl)
    (singleton_subset_iff.mpr (mem_strictOrbit_self ..))
  rintro x (rfl : x = p) c hc h
  have hd := mem_ball.mp h
  rcases hp with rfl | rfl <;> rcases hc with rfl | rfl
  · simp [rotation]
  · exact (centre_dist.not_lt ((dist_comm ..).trans_lt hd)).elim
  · exact (centre_dist.not_lt hd).elim
  · simp [rotation]

/-- Each centre has all ten return slopes even when its strict point orbit is a singleton. -/
theorem loop_centre_iff (hr : 0 < r) (hp : p ∈ ({leftCenter, rightCenter} : Set ℂ)) (u : ℂ) :
    (∃ a : Motion 10 r p p, a.slope = u) ↔ u ^ 10 = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.slope_pow (by decide)
  · intro hu
    obtain ⟨k, -, rfl⟩ := (isPrimitiveRoot_factor (by decide : 10 ≠ 0)).eq_pow_of_pow_eq_one hu
    exact ⟨⟨_, 0, hr, reachableFrame_rotation_pow hp (mem_closedBall_self le_rfl) k⟩, rfl⟩

/-- At a centre, a germ is path independent exactly when its Taylor support lies in
the multiples of ten, at every positive radius. -/
theorem pathIndependent_centre (hr : 0 < r) (hp : p ∈ ({leftCenter, rightCenter} : Set ℂ))
    (g : HolGerm p) :
    PathIndependent 10 r g ↔ ∀ k, g.coeff k ≠ 0 → 10 ∣ k := by
  have h := isPrimitiveRoot_factor (by decide : 10 ≠ 0)
  obtain ⟨a, ha⟩ := (loop_centre_iff hr hp _).mpr h.pow_eq_one
  exact pathIndependent_iff_of_primitive (by decide) a (ha.symm ▸ h) g

private theorem not_dense_centre (hp : p ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    closure (strictOrbit 10 2 p) ≠ closedUnion 2 := by
  rw [strictOrbit_centre hp, closure_singleton]
  intro he
  have hz : (0 : ℂ) ∈ ({p} : Set ℂ) := by
    rw [he]
    exact .inl (by norm_num [leftDisk, leftCenter])
  rcases hp with rfl | rfl <;> simp [leftCenter, rightCenter] at hz

private theorem nearest_turn (hd : dist d c = 2)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : p ∈ ball c 2) (hne : p ≠ c) :
    ∃ q ∈ strictOrbit 10 2 p, q ∈ ball c 2 ∩ ball d 2 := by
  obtain ⟨k, hk⟩ := exists_nearest_power (by decide : 3 ≤ 10) (d - c) (p - c)
  have hmem (i : ℕ) : (rotation 10 c)^[i] p ∈ ball c 2 := by
    rw [mem_ball, dist_of_mem_rotOrbit (show (rotation 10 c)^[i] p ∈ rotOrbit 10 c p from
      ⟨i, rfl⟩)]
    exact hp
  refine ⟨(rotation 10 c)^[k] p, ?_, hmem k, mem_ball.mpr ?_⟩
  · clear hk
    induction k with
    | zero => exact mem_strictOrbit_self ..
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (strictOrbit_eq_of_mem ih).subset (rotation_mem_strictOrbit_of_mem_ball hc (hmem k))
  · rw [iterate_rotation, dist_comm, dist_eq_norm, ← sub_sub]
    rw [dist_eq_norm] at hd
    rw [hd] at hk
    rw [mem_ball, dist_eq_norm] at hp
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith [mul_pos hpos (sub_pos.mpr hp)]

/-- Exactly the noncentral points of the open union are active at a smaller radius. -/
theorem earlierCore_two : earlierCore 2 = openUnion 2 \ {leftCenter, rightCenter} := by
  ext p
  constructor
  · intro hp
    have hd := closure_strictOrbit hp
    obtain ⟨s, -, hs, hp⟩ := hp
    refine ⟨(activeCore_subset_closedUnion _ _ _ hp).imp
      (fun h ↦ closedBall_subset_ball hs h) (fun h ↦ closedBall_subset_ball hs h), ?_⟩
    intro hc
    rw [activeCore_eq_closedUnion (by decide) (by decide) le_rfl] at hd
    exact not_dense_centre hc hd
  · rintro ⟨hp, hc⟩
    obtain ⟨q, hq, h⟩ : ∃ q ∈ strictOrbit 10 2 p, q ∈ ball leftCenter 2 ∩ ball rightCenter 2 := by
      rcases hp with hp | hp
      · exact nearest_turn centre_dist (by simp) hp (fun he ↦ hc (.inl he))
      · obtain ⟨q, hq, hr, hl⟩ := nearest_turn ((dist_comm ..).trans centre_dist)
          (by simp) hp (fun he ↦ hc (.inr he))
        exact ⟨q, hq, hl, hr⟩
    have hu : overlapSuperRadius 10 10 < 2 := by
      rw [overlapSuperRadius_ten]
      exact TenCover.radius_bounds.2.trans (by norm_num)
    obtain ⟨s, hs, hs', h⟩ := open_lens hu h
    have he : q ∈ earlierCore 2 := ⟨s, hs, hs', overlap_subset_activeCore 10 10 s h⟩
    exact ((strictOrbit_eq he).subset (mem_strictOrbit_comm.mp hq)).1

/-- The two centres are the only failures of strict density inside the open union. -/
theorem dense_two_iff (hp : p ∈ openUnion 2) :
    closure (strictOrbit 10 2 p) = closedUnion 2 ↔ p ∉ ({leftCenter, rightCenter} : Set ℂ) := by
  constructor
  · exact fun h hc ↦ not_dense_centre hc h
  · intro hc
    have h : p ∈ earlierCore 2 := by rw [earlierCore_two]; exact ⟨hp, hc⟩
    rw [closure_strictOrbit h, activeCore_eq_closedUnion (by decide) (by decide) le_rfl]

end TDCSG.Supercritical.GoldenIsotropy
