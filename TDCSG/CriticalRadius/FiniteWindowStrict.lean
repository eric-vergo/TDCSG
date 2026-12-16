/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FiniteWindowThreshold
import Mathlib.Algebra.Polynomial.Roots

/-!
# Strict finite thresholds

An orbit meets the left rim in only finitely many points. After its last
rim turn, each finite path can be replayed with a strict left guard.
Consequently infinite motion forces a strict gap at every finite stage.
-/

public section

open Complex Filter Metric Polynomial Set
open scoped Topology

namespace TDCSG.CriticalRadius.FiniteWindow

variable {m n k : ℕ} {x : ℂ} {h r : ℝ}

/-- Arbitrary orders and unequal radii still give finitely many visits to any circle. -/
theorem finite_inter_sphere (hN : m.lcm n ≠ 0) (h r : ℝ) (x a : ℂ) (s : ℝ) :
    (orbit m n h r x ∩ sphere a s).Finite := by
  let U : Set ℂ := nthRootsFinset (m.lcm n) (1 : ℂ)
  let C (u : ℂ) := (fun b ↦ u * x + b) ''
    ({b : ℂ | b ∈ cyclotomicField (m.lcm n) ∧ IsIntegral ℤ b} ∩ sphere (a - u * x) s)
  have hfin : (⋃ u ∈ U, C u).Finite :=
    (Finset.finite_toSet _).biUnion fun u _ ↦
      (finite_cyclotomicIntegers_inter_sphere (m.lcm n) (a - u * x) s).image _
  refine hfin.subset fun z ⟨hz, hs⟩ ↦ ?_
  obtain ⟨⟨u, b⟩, ⟨i, hp⟩, rfl⟩ := orbit_subset_sites hN x h r hz
  obtain ⟨hu, hb⟩ := hp.unrestricted.bounds hN
  have hi : IsIntegral ℤ b := by
    obtain ⟨v, hv, hi, _⟩ := hb
    change (v : ℂ) = b at hv
    rw [← hv]
    exact hi.map (cyclotomicField (m.lcm n)).val
  refine mem_iUnion₂.mpr ⟨u, (mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).2 hu,
    b, ⟨⟨hb.mem_field, hi⟩, ?_⟩, rfl⟩
  rw [mem_sphere, dist_eq_norm] at hs ⊢
  rwa [show b - (a - u * x) = u * x + b - a by abel]

/-- The initial seed or a left rim site starts an infinite family of strict paths. -/
theorem strict_from_orbit (hN : m.lcm n ≠ 0) (hi : (orbit m n h r x).Infinite) :
    ∃ y ∈ insert x (orbit m n h r x ∩ sphere leftCenter h), (sites m n (ball y h) y).Infinite := by
  let T := insert x (orbit m n h r x ∩ sphere leftCenter h)
  let S := ⋃ y ∈ T, sites m n (ball y h) y
  have hm := ne_zero_of_dvd_ne_zero hN (Nat.dvd_lcm_left _ _)
  have hn := ne_zero_of_dvd_ne_zero hN (Nat.dvd_lcm_right _ _)
  have hs : orbit m n h r x ⊆ orbit m n h r x ∩ S := by
    refine orbit_subset ⟨mem_orbit_self .., mem_iUnion₂.mpr
      ⟨x, mem_insert _ _, self_mem_sites ..⟩⟩
      (mem_preserving_of_mapsTo hm (iterate_genA_self hm h) ?_)
      (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) ?_)
    · rintro z ⟨hz, hs⟩
      have hmem := apply_mem_orbit (permA_mem_GG _ _ _ _) hz
      refine ⟨hmem, ?_⟩
      by_cases hw : z ∈ leftDisk h
      · rcases (mem_closedBall.mp hw).eq_or_lt with he | he
        · have ht : permA m h z ∈ T := by
            refine mem_insert_of_mem _ ⟨hmem, ?_⟩
            rwa [permA_apply, genA, diskRotation_of_mem hw, mem_sphere, dist_rotation]
          exact mem_iUnion₂.mpr ⟨_, ht, self_mem_sites ..⟩
        · obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp hs
          rw [permA_apply, genA, diskRotation_of_mem hw]
          exact mem_iUnion₂.mpr ⟨y, hy, rotation_mem_sites hN hyz (.inl ⟨rfl, rfl⟩)
            (.inr (sphere_subset_closedBall.trans (closedBall_subset_ball he)))⟩
      · rwa [permA_apply, genA, diskRotation_of_notMem hw]
    · rintro z ⟨hz, hs⟩
      refine ⟨apply_mem_orbit (permB_mem_GG _ _ _ _) hz, ?_⟩
      rw [permB_apply, genB]
      by_cases hw : z ∈ rightDisk r
      · obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp hs
        rw [diskRotation_of_mem hw]
        exact mem_iUnion₂.mpr ⟨y, hy, rotation_mem_sites hN hyz (.inr ⟨rfl, rfl⟩) (.inl rfl)⟩
      · rwa [diskRotation_of_notMem hw]
  by_contra! hf
  have ht : T.Finite := (finite_inter_sphere hN h r x leftCenter h).insert x
  exact hi ((ht.biUnion hf).subset (hs.trans inter_subset_right))

theorem works_iff_strict (hN : m.lcm n ≠ 0) :
    Works m n h ↔ ∃ x, (sites m n (ball x h) x).Infinite := by
  constructor
  · rintro ⟨r, x, hi⟩
    obtain ⟨y, _, hy⟩ := strict_from_orbit hN hi
    exact ⟨y, hy⟩
  rintro ⟨x, hx⟩
  have hmem : x ∈ rightDisk (h + 2) := by
    by_contra hn
    exact (Set.Infinite.of_image _ hx) (finite_of_encard_le_coe
      (encard_frames_outside hN ball_subset_closedBall hn))
  refine ⟨h + 2, x, ?_⟩
  rw [← sites_eq_orbit hN hmem]
  exact hx.mono (image_mono (frames_mono ball_subset_closedBall))

/-- Every finite threshold, including the one defining the enlarged window,
lies strictly below the first possible radius. -/
theorem threshold_lt_limit (hd : Orders m n) (k : ℕ) : threshold m n k < limit m n := by
  obtain ⟨x, hx⟩ := (works_iff_strict hd.ne).mp (isLeast_limit hd).1
  have hi : (frames m n (ball x (limit m n))).Infinite := Set.Infinite.of_image _ hx
  obtain ⟨A, hs, ha⟩ := (count_iff hd.ne (k := m.lcm n + k)
    (A := ball x (limit m n))).mp (by rw [hi.encard_eq]; exact le_top)
  obtain ⟨a, ham, hmax⟩ := (ha.finite hd.three).isCompact.exists_isMaxOn (ha.nonempty hd.ne)
    (continuous_id.dist (continuous_const (y := x))).continuousOn
  have hsub : A ⊆ closedBall x (dist a x) := fun _ hb ↦ mem_closedBall.mpr (hmax hb)
  exact lt_of_le_of_lt ((isLeast_threshold hd k).2
    ⟨x, (count_iff hd.ne).mpr ⟨A, hsub, ha⟩⟩) (mem_ball.mp (hs ham))

theorem tendsto_threshold (hd : Orders m n) :
    Tendsto (threshold m n) atTop (𝓝 (limit m n)) :=
  tendsto_atTop_ciSup (monotone_threshold hd)
    ⟨_, forall_mem_range.mpr (threshold_le_limit hd)⟩

theorem group_iff (hd : Orders m n) :
    (∃ r, Infinite (GG m n h r)) ↔ limit m n ≤ h := by
  constructor
  · rintro ⟨r, hr⟩
    exact ciSup_le fun k ↦ le_of_not_gt fun hk ↦
      not_finite_iff_infinite.mpr hr (finite_of_lt hd hk r)
  intro hh
  obtain ⟨x, hx⟩ := exists_infinite_orbit hd hh
  exact ⟨_, infinite_GG_of_infinite_orbit hx⟩

end TDCSG.CriticalRadius.FiniteWindow
