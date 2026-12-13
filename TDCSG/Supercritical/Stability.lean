/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Obstructions
import Mathlib.Algebra.Polynomial.Roots
import TDCSG.BoundaryContact
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.DiskUnion

/-!
# Stability for two different orders

A perturbation of a finite orbit can only use moves active on that orbit. Its displacements
rotate through a finite set indexed by the roots of unity of a common order. This gives
local bounds on orbit sizes and makes infinitude a closed condition on the seed.
-/

public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {p : ℂ} {D : Set ℂ}

private theorem pow_factor_eq_one {k L : ℕ} (h : max 1 k ∣ L) :
    exp (-(2 * π * I / k)) ^ L = 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [max_eq_right (Nat.pos_of_ne_zero hk)] at h
  obtain ⟨a, rfl⟩ := h
  rw [pow_mul, exp_rotationAngle_pow_self hk, one_pow]

/-- A single bound works for nearby seeds and for all radii up to a small increase. -/
theorem exists_pos_encard_orbit_le_of_finite (hp : (orbit m n r r p).Finite) :
    ∃ ε > 0, ∃ N : ℕ, ∀ q ∈ ball p ε, ∀ s ≤ r + ε, (orbit m n s s q).encard ≤ N := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) hp
  let L := Nat.lcm (max 1 m) (max 1 n)
  have hL : 0 < L := Nat.lcm_pos (by omega) (by omega)
  let T := orbit m n r r p ×ˢ (nthRootsFinset L (1 : ℂ) : Set ℂ)
  have hT : T.Finite := hp.prod (Finset.finite_toSet _)
  refine ⟨δ / 2, by positivity, T.ncard, fun q hq s hs ↦ ?_⟩
  let f : ℂ × ℂ → ℂ := fun x ↦ x.1 + x.2 * (q - p)
  have hpres {k : ℕ} {c : ℂ} (hdvd : max 1 k ∣ L)
      (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hg : diskPerm k c r ∈ GG m n r r) :
      diskPerm k c s ∈ preserving (f '' T) := by
    apply diskPerm_mem_preserving_of_finite (hT.image f)
    rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩ hz
    change v ∈ nthRootsFinset L (1 : ℂ) at hv
    have hvnorm : ‖v‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg v) zero_le_one hL.ne').1
      rw [← norm_pow, (mem_nthRootsFinset hL _).1 hv, norm_one, one_pow]
    have hyc : y ∈ closedBall c r := by
      have he : dist y (f (y, v)) = dist q p := by
        rw [dist_comm y, dist_eq_norm, show f (y, v) - y = v * (q - p) by simp [f],
          norm_mul, hvnorm, one_mul, ← dist_eq_norm]
      rw [mem_closedBall]
      by_contra! h
      linarith [hgap y hy c hc h, dist_triangle y (f (y, v)) c, mem_ball.mp hq,
        mem_closedBall.mp hz]
    have hu := (mem_nthRootsFinset hL _).2 (pow_factor_eq_one hdvd)
    refine ⟨(diskPerm k c r y, exp (-(2 * π * I / k)) * v), ⟨apply_mem_orbit hg hy,
      by simpa only [one_mul, Finset.mem_coe] using mul_mem_nthRootsFinset hu hv⟩, ?_⟩
    simp only [f, diskPerm_apply, diskRotation_of_mem hyc, rotation]
    ring
  have hsub : orbit m n s s q ⊆ f '' T :=
    orbit_subset ⟨(p, 1), ⟨mem_orbit_self _ _ _ _ _, one_mem_nthRootsFinset hL⟩, by simp [f]⟩
      (hpres (Nat.dvd_lcm_left _ _) (by simp) (permA_mem_GG m n r r))
      (hpres (Nat.dvd_lcm_right _ _) (by simp) (permB_mem_GG m n r r))
  exact (encard_le_encard hsub).trans ((encard_image_le f T).trans hT.cast_ncard_eq.ge)

/-- Local bounds on the compact union give a global bound since all other points are fixed. -/
theorem infinite_GG_iff_exists_infinite_orbit :
    Infinite (GG m n r r) ↔ ∃ p : ℂ, (orbit m n r r p).Infinite := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ infinite_GG_of_infinite_orbit hp⟩
  by_contra! hf
  choose ε hε N hN using fun p ↦ exists_pos_encard_orbit_le_of_finite (hf p)
  have hK : IsCompact (closedUnion r) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ ball p (ε p)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (hε p)⟩
  apply not_finite_iff_infinite.2 h
  apply finite_of_encard_orbit_le (max 1 (t.sup N))
  intro q
  by_cases hq : q ∈ closedUnion r
  · obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (ht hq)
    refine (hN p q hpq r (le_add_of_nonneg_right (hε p).le)).trans ?_
    exact_mod_cast (Finset.le_sup hp).trans (le_max_right 1 (t.sup N))
  · have hsub : orbit m n r r q ⊆ {q} := by
      rintro _ ⟨g, hg, rfl⟩
      exact apply_eq_of_notMem_diskUnion hg hq
    have hcard : (orbit m n r r q).encard ≤ (1 : ℕ∞) := by simpa using encard_le_encard hsub
    exact hcard.trans (by exact_mod_cast le_max_left 1 (t.sup N))

theorem isClosed_setOf_infinite_orbit (m n : ℕ) (r : ℝ) :
    IsClosed {p : ℂ | (orbit m n r r p).Infinite} := by
  suffices IsOpen {p : ℂ | (orbit m n r r p).Finite} from this.isClosed_compl
  refine Metric.isOpen_iff.2 fun p hp ↦ ?_
  obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hp
  exact ⟨ε, hε, fun q hq ↦ finite_of_encard_le_coe (hN q hq r (le_add_of_nonneg_right hε.le))⟩

/-- An infinite orbit has only seeds of infinite orbits in its closure. -/
theorem infinite_orbit_of_mem_closure {q : ℂ} (hp : (orbit m n r r p).Infinite)
    (hq : q ∈ closure (orbit m n r r p)) : (orbit m n r r q).Infinite := by
  refine closure_minimal (s := orbit m n r r p) ?_ (isClosed_setOf_infinite_orbit m n r) hq
  intro z hz
  change (orbit m n r r z).Infinite
  rwa [CriticalRadius.orbit_eq_of_mem hz]

/-- Even a single dense orbit rules out finite orbits throughout the closed union. -/
theorem HasDense.allInfinite (hr : 0 < r) (h : HasDense m n r D) :
    AllInfinite m n r (closedUnion r) := by
  obtain ⟨p, -, hp⟩ := h
  exact ⟨(openUnion_nonempty hr).mono (openUnion_subset_closedUnion r),
    fun _ hq ↦ infinite_orbit_of_mem_closure (hp.infinite hr) (hp hq)⟩

/-- For infinite orbits, requiring all seeds in the open disks suffices. -/
theorem allInfinite_openUnion_iff_closedUnion :
    AllInfinite m n r (openUnion r) ↔ AllInfinite m n r (closedUnion r) := by
  constructor
  · rintro ⟨⟨p, hp⟩, h⟩
    have hr := pos_of_infinite (h p hp)
    refine ⟨⟨p, openUnion_subset_closedUnion r hp⟩, ?_⟩
    rw [← closure_openUnion hr]
    exact fun _ hq ↦ closure_minimal (s := openUnion r) (fun x hx ↦ h x hx)
      (isClosed_setOf_infinite_orbit m n r) hq
  · rintro ⟨⟨p, hp⟩, h⟩
    exact ⟨openUnion_nonempty (pos_of_infinite (h p hp)),
      fun q hq ↦ h q (openUnion_subset_closedUnion r hq)⟩

/-- The radii giving infinite orbits everywhere form a closed set. For a fixed seed, either
it lies outside both open disks, or its orbit must be infinite. Both conditions are closed. -/
theorem isClosed_allInfinite_closedUnion (m n : ℕ) :
    IsClosed {r : ℝ | AllInfinite m n r (closedUnion r)} := by
  have he : {r : ℝ | AllInfinite m n r (closedUnion r)} =
      Ici 1 ∩ ⋂ p : ℂ, ({r : ℝ | p ∉ openUnion r} ∪ {r : ℝ | (orbit m n r r p).Infinite}) := by
    ext r
    rw [mem_ofPred_eq, ← allInfinite_openUnion_iff_closedUnion, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨⟨p, hp⟩, h⟩
      exact ⟨(one_lt_of_infinite (h p hp)).le, fun q ↦ or_iff_not_imp_left.2
        fun hq ↦ h q (not_not.mp hq)⟩
    · rintro ⟨hr, h⟩
      exact ⟨openUnion_nonempty (lt_of_lt_of_le zero_lt_one hr),
        fun p hp ↦ (h p).resolve_left (not_not.mpr hp)⟩
  rw [he]
  refine isClosed_Ici.inter (isClosed_iInter fun p ↦ IsClosed.union ?_ ?_)
  · simp only [openUnion, mem_union, mem_ball, not_or, not_lt, ofPred_and]
    exact isClosed_Iic.inter isClosed_Iic
  · rcases infinite_orbit_radii m n p with h | ⟨s, -, h⟩
    · rw [h]
      exact isClosed_empty
    · rw [h]
      exact isClosed_Ici

theorem allInfinite_closedUnion_of_mem_closure
    (h : r ∈ closure {s | AllInfinite m n s (closedUnion s)}) :
    AllInfinite m n r (closedUnion r) := by
  rw [(isClosed_allInfinite_closedUnion m n).closure_eq] at h
  exact h

end TDCSG.Supercritical
