/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.HalfWindow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Dynamics.PeriodicPts.Defs
import TDCSG.BoundaryContact
import TDCSG.DiskUnion

/-! # Uniform stability of the finite half-turn window -/

public section

open Complex Function Metric Polynomial Set
open scoped Real

namespace TDCSG.CriticalRadius.HalfWindow

variable {n : ℕ} {h r R : ℝ} {p q : ℂ}

/-- A nearby orbit can be followed on the old finite orbit with a perturbation rotated
by a root of order dividing `2 * n`. The old right disk contains all its visits, so it
can simulate a right move active at any new right radius. -/
private theorem local_bound (hn : n ≠ 0) (hp : p ∈ rightDisk R)
    (hsub : leftDisk h ⊆ rightDisk R) (hf : (orbit 2 n h R p).Finite) :
    ∃ ε > 0, ∃ N : ℕ, ∀ q ∈ ball p ε, ∀ s ≤ h + ε, ∀ r : ℝ,
      (orbit 2 n s r q).encard ≤ N := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite (r := h) hf
  let L := 2 * n
  have hL : 0 < L := by omega
  let T := orbit 2 n h R p ×ˢ (nthRootsFinset L (1 : ℂ) : Set ℂ)
  have hT : T.Finite := hf.prod (Finset.finite_toSet _)
  have hright : orbit 2 n h R p ⊆ rightDisk R := by
    rintro y ⟨g, hg, rfl⟩
    exact union_subset hsub Subset.rfl (apply_mem_diskUnion hg (Or.inr hp))
  refine ⟨δ / 2, by positivity, T.ncard, fun q hq s hs r ↦ ?_⟩
  let f : ℂ × ℂ → ℂ := fun x ↦ x.1 + x.2 * (q - p)
  have hpres {k : ℕ} {c : ℂ} {base next : ℝ} (hpow : factor k ^ L = 1)
      (hg : diskPerm k c base ∈ GG 2 n h R)
      (hactive : ∀ y ∈ orbit 2 n h R p, ∀ z ∈ closedBall c next,
        dist y z = dist q p → y ∈ closedBall c base) :
      diskPerm k c next ∈ preserving (f '' T) := by
    apply diskPerm_mem_preserving_of_finite (hT.image f)
    rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩ hz
    change v ∈ nthRootsFinset L (1 : ℂ) at hv
    have hvnorm : ‖v‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg v) zero_le_one hL.ne').1
      rw [← norm_pow, (mem_nthRootsFinset hL _).1 hv, norm_one, one_pow]
    have he : dist y (f (y, v)) = dist q p := by
      rw [dist_comm y, dist_eq_norm, show f (y, v) - y = v * (q - p) by simp [f],
        norm_mul, hvnorm, one_mul, ← dist_eq_norm]
    have hyc := hactive y hy _ hz he
    have hu := (mem_nthRootsFinset hL _).2 hpow
    refine ⟨(diskPerm k c base y, factor k * v), ⟨apply_mem_orbit hg hy,
      by simpa only [mul_one, Finset.mem_coe] using mul_mem_nthRootsFinset hu hv⟩, ?_⟩
    simp only [f, diskPerm_apply, diskRotation_of_mem hyc, rotation, factor]
    ring
  have hA : permA 2 s ∈ preserving (f '' T) := by
    refine hpres (base := h) ?_ (permA_mem_GG 2 n h R) ?_
    · rw [show L = 2 * n by rfl, pow_mul, factor_pow (by decide), one_pow]
    · intro y hy z hz he
      rw [mem_closedBall]
      by_contra! hyc
      linarith [hgap y hy leftCenter (by simp) hyc, dist_triangle y z leftCenter, mem_ball.mp hq,
        mem_closedBall.mp hz]
  have hB : permB n r ∈ preserving (f '' T) := by
    refine hpres (base := R) ?_ (permB_mem_GG 2 n h R) ?_
    · rw [show L = n * 2 by dsimp [L]; omega, pow_mul, factor_pow hn, one_pow]
    · exact fun y hy _ _ _ ↦ hright hy
  have hcov : orbit 2 n s r q ⊆ f '' T :=
    orbit_subset ⟨(p, 1), ⟨mem_orbit_self .., one_mem_nthRootsFinset hL⟩, by simp [f]⟩ hA hB
  exact (encard_le_encard hcov).trans ((encard_image_le f T).trans hT.cast_ncard_eq.ge)

private theorem left_subset_right (hle : h + 2 ≤ R) : leftDisk h ⊆ rightDisk R := by
  intro z hz
  have hdist : dist leftCenter rightCenter = 2 := by
    rw [leftCenter, rightCenter, dist_eq_norm, show (-1 : ℂ) - 1 = -2 by norm_num, norm_neg,
      Complex.norm_two]
  exact mem_closedBall.mpr ((dist_triangle z leftCenter rightCenter).trans
    (by linarith [mem_closedBall.mp hz]))

private theorem encard_orbit_le_outside (hn : n ≠ 0) (hsub : leftDisk h ⊆ rightDisk R)
    (hp : p ∉ rightDisk R) : (orbit 2 n h r p).encard ≤ n := by
  have hrot : orbit 2 n h r p ⊆ rotOrbit n rightCenter p := by
    refine orbit_subset (mem_rotOrbit_self ..)
      (diskPerm_mem_preserving_of_finite (finite_rotOrbit ..) ?_)
      (diskPerm_mem_preserving_of_finite (finite_rotOrbit ..)
        (fun _ hy _ ↦ rotation_mem_rotOrbit hy))
    intro y hy hyh
    exact (hp (mem_closedBall.mpr (by rw [← dist_of_mem_rotOrbit hy]; exact hsub hyh))).elim
  have hperiod : IsPeriodicPt (rotation n rightCenter) n p := by
    rw [IsPeriodicPt, IsFixedPt, iterate_rotation_self hn, id_eq]
  refine (encard_le_encard hrot).trans ?_
  have hcovered : rotOrbit n rightCenter p ⊆
      range (fun i : Fin n ↦ (rotation n rightCenter)^[i.val] p) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, hperiod.iterate_mod_apply i⟩
  refine (encard_le_encard hcovered).trans ?_
  rw [← image_univ]
  exact (encard_image_le _ _).trans_eq (by simp)

/-- A finite half-turn window at a containing right disk persists on enlargement of the
half-turn radius, uniformly over all radii of the other disk. -/
theorem exists_gt_finite_of_finite (hn : n ≠ 0) (hfinite : Finite (GG 2 n h (h + 3))) :
    ∃ H > h, ∀ s ≤ H, ∀ r : ℝ, Finite (GG 2 n s r) := by
  classical
  let R := h + 3
  let K := rightDisk R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsub : leftDisk h ⊆ K := left_subset_right (by dsimp [R]; linarith)
  choose ε hε N hN using fun p : K ↦
    local_bound hn p.2 hsub (finite_of_encard_le_coe (encard_orbit_le_card 2 n h R p))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K ↦ ball (p : ℂ) (ε p))
    (fun _ ↦ isOpen_ball) (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hε ⟨p, hp⟩)⟩)
  have he : ∃ d > 0, d ≤ 1 ∧ ∀ p ∈ t, d ≤ ε p := by
    rcases t.eq_empty_or_nonempty with h₀ | h₀
    · exact ⟨1, one_pos, le_rfl, by simp [h₀]⟩
    · obtain ⟨p, _, hp⟩ := t.exists_min_image ε h₀
      exact ⟨min 1 (ε p), lt_min one_pos (hε p), min_le_left ..,
        fun q hq ↦ (min_le_right ..).trans (hp q hq)⟩
  obtain ⟨d, hd, hd₁, hdt⟩ := he
  refine ⟨h + d, by linarith, fun s hs r ↦ finite_of_encard_orbit_le (max n (t.sup N)) fun q ↦ ?_⟩
  by_cases hq : q ∈ K
  · obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.mp (ht hq)
    refine (hN p q hpq s (by linarith [hdt p hp]) r).trans ?_
    exact_mod_cast (Finset.le_sup hp).trans (le_max_right n (t.sup N))
  · have hle : s + 2 ≤ R := by dsimp [R]; linarith
    refine (encard_orbit_le_outside hn (left_subset_right hle) hq).trans ?_
    exact_mod_cast le_max_left n (t.sup N)

/-- The endpoint lies strictly inside a finite half-turn window, even when the other disk
has an arbitrarily large radius. -/
theorem exists_gt_finite (hn : 5 ≤ n) :
    ∃ H > 2 * Real.sin (2 * π / (n : ℝ)), ∀ h ≤ H, ∀ r : ℝ, Finite (GG 2 n h r) :=
  exists_gt_finite_of_finite (by omega) (finite hn le_rfl _)

end TDCSG.CriticalRadius.HalfWindow
