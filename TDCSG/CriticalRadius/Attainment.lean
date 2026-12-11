/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TDCSG.BoundaryContact
public import TDCSG.CriticalRadius.Basic
public import TDCSG.DiskUnion

/-!
# Attainment of the group-level critical radius

Near a point with a finite orbit, nearby orbits remain uniformly bounded as the radius increases
slightly. An active step of a perturbed orbit must be active at the corresponding point of the
reference orbit. The displacement between these points is multiplied only by roots of unity.
Compactness of a closed ball containing the support gives a uniform bound when every orbit is
finite.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG

/-- Near a point with finite orbit, orbit sizes have a common bound for radii up to a small
increase of the reference radius. -/
theorem exists_pos_encard_orbit_le_of_finite {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : (orbit n n r r p).Finite) :
    ∃ ε > 0, ∃ N : ℕ, ∀ q ∈ ball p ε, ∀ s ≤ r + ε, (orbit n n s s q).encard ≤ N := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, one_pos, 1, fun q _ s _ ↦ ?_⟩
    have h : orbit 0 0 s s q ⊆ {q} := by
      refine orbit_subset rfl ?_ ?_
      · rw [permA, diskPerm_zero]
        exact Subgroup.one_mem _
      · rw [permB, diskPerm_zero]
        exact Subgroup.one_mem _
    simpa using encard_le_encard h
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) hp
  let u : ℂ := exp (-(2 * π * I / n))
  let T : Set (ℂ × ℂ) := orbit n n r r p ×ˢ (nthRootsFinset n (1 : ℂ) : Set ℂ)
  have hT : T.Finite := hp.prod (Finset.finite_toSet _)
  have hn' := Nat.pos_of_ne_zero hn
  have hu : u ∈ nthRootsFinset n (1 : ℂ) :=
    (mem_nthRootsFinset hn' _).2 (exp_rotationAngle_pow_self hn)
  refine ⟨δ / 2, by positivity, T.ncard, fun q hq s hs ↦ ?_⟩
  let f : ℂ × ℂ → ℂ := fun x ↦ x.1 + x.2 * (q - p)
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hperm : diskPerm n c r ∈ GG n n r r) : MapsTo (diskPerm n c s) (f '' T) (f '' T) := by
    rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
    change v ∈ nthRootsFinset n (1 : ℂ) at hv
    have hvnorm : ‖v‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg v) zero_le_one hn).1
      rw [← norm_pow, (mem_nthRootsFinset hn' _).1 hv, norm_one, one_pow]
    by_cases hz : f (y, v) ∈ closedBall c s
    · have hdist : dist y (f (y, v)) = dist q p := by
        rw [dist_comm y, dist_eq_norm, show f (y, v) - y = v * (q - p) by simp [f],
          norm_mul, hvnorm, one_mul, ← dist_eq_norm]
      have hyc : y ∈ closedBall c r := by
        rw [mem_closedBall]
        by_contra h
        have hle := hgap y hy c hc (not_le.1 h)
        have htri := dist_triangle y (f (y, v)) c
        rw [hdist] at htri
        have h1 := mem_ball.1 hq
        have h2 := mem_closedBall.1 hz
        linarith
      have huv : u * v ∈ nthRootsFinset n (1 : ℂ) := by
        simpa only [one_mul] using mul_mem_nthRootsFinset hu hv
      refine ⟨(diskPerm n c r y, u * v), ⟨apply_mem_orbit hperm hy, huv⟩, ?_⟩
      simp only [diskPerm_apply, diskRotation_of_mem hz, diskRotation_of_mem hyc, f, rotation, u]
      ring
    · rw [diskPerm_apply, diskRotation_of_notMem hz]
      exact ⟨(y, v), ⟨hy, hv⟩, rfl⟩
  have hsub : orbit n n s s q ⊆ f '' T := by
    apply orbit_subset (S := f '' T)
    · exact ⟨(p, 1), ⟨mem_orbit_self _ _ _ _ _, one_mem_nthRootsFinset hn'⟩, by simp [f]⟩
    · exact mem_preserving_of_mapsTo hn (iterate_genA_self hn s)
        (hmaps (by simp) (permA_mem_GG n n r r))
    · exact mem_preserving_of_mapsTo hn (iterate_genB_self hn s)
        (hmaps (by simp) (permB_mem_GG n n r r))
  calc
    (orbit n n s s q).encard ≤ (f '' T).encard := encard_le_encard hsub
    _ ≤ T.encard := encard_image_le f T
    _ = T.ncard := hT.cast_ncard_eq.symm

/-- At a fixed radius, the base points with finite orbits form an open set. -/
theorem isOpen_setOf_finite_orbit (n : ℕ) (r : ℝ) :
    IsOpen {p : ℂ | (orbit n n r r p).Finite} := by
  refine Metric.isOpen_iff.2 fun p hp ↦ ?_
  obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hp
  exact ⟨ε, hε, fun q hq ↦ finite_of_encard_le_coe (hN q hq r (le_add_of_nonneg_right hε.le))⟩

/-- At a fixed radius, the base points with infinite orbits form a closed set. -/
theorem isClosed_setOf_infinite_orbit (n : ℕ) (r : ℝ) :
    IsClosed {p : ℂ | (orbit n n r r p).Infinite} :=
  (isOpen_setOf_finite_orbit n r).isClosed_compl

/-- If every orbit is finite at radius `r`, the group is finite at a strictly larger radius. -/
theorem exists_lt_finite_GG_of_forall_finite_orbit {n : ℕ} {r : ℝ}
    (h : ∀ p : ℂ, (orbit n n r r p).Finite) : ∃ s > r, Finite (GG n n s s) := by
  classical
  choose ε hε N hN using fun p ↦ exists_pos_encard_orbit_le_of_finite (h p)
  let K := closedBall (0 : ℂ) (|r| + 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ ball p (ε p)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (hε p)⟩
  have h0 : (0 : ℂ) ∈ K := mem_closedBall_self (by positivity)
  have htne : t.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 (ht h0)
    exact ⟨p, hp⟩
  let δ := min 1 (t.inf' htne ε)
  have hδ : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff htne).2 fun p _ ↦ hε p)
  refine ⟨r + δ, lt_add_of_pos_right r hδ, finite_of_encard_orbit_le (max 1 (t.sup N)) ?_⟩
  intro q
  by_cases hq : q ∈ K
  · obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (ht hq)
    have hδε : δ ≤ ε p := (min_le_right _ _).trans (Finset.inf'_le ε hp)
    refine (hN p q hpq _ (add_le_add_right hδε r)).trans ?_
    exact_mod_cast (Finset.le_sup hp).trans (le_max_right 1 (t.sup N))
  · have hsub : orbit n n (r + δ) (r + δ) q ⊆ {q} := by
      rintro y ⟨g, hg, rfl⟩
      apply apply_eq_of_notMem_diskUnion hg
      intro hq'
      apply hq
      rw [show K = closedBall (0 : ℂ) (|r| + 2) from rfl, mem_closedBall, dist_zero_right]
      have hle := norm_le_of_mem_diskUnion hq'
      rw [max_self] at hle
      linarith [le_abs_self r, min_le_left 1 (t.inf' htne ε)]
    have hcard : (orbit n n (r + δ) (r + δ) q).encard ≤ (1 : ℕ∞) := by
      simpa using encard_le_encard hsub
    exact hcard.trans (by exact_mod_cast le_max_left 1 (t.sup N))

/-- The equal-order, equal-radius group is infinite exactly when it has an infinite orbit. -/
theorem infinite_GG_iff_exists_infinite_orbit {n : ℕ} {r : ℝ} :
    Infinite (GG n n r r) ↔ ∃ p : ℂ, (orbit n n r r p).Infinite := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ infinite_GG_of_infinite_orbit hp⟩
  by_contra h'
  have hall : ∀ p : ℂ, (orbit n n r r p).Finite := fun p ↦
    not_not.mp fun hp ↦ h' ⟨p, hp⟩
  obtain ⟨s, hs, hfin⟩ := exists_lt_finite_GG_of_forall_finite_orbit hall
  exact not_finite_iff_infinite.2 (infinite_GG_of_le hs.le h) hfin

/-- If some radius gives an infinite group, the critical radius already has an infinite orbit. -/
theorem exists_infinite_orbit_criticalRadius {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    ∃ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite := by
  by_contra h
  have hall : ∀ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Finite := fun p ↦
    not_not.mp fun hp ↦ h ⟨p, hp⟩
  obtain ⟨s, hs, hfin⟩ := exists_lt_finite_GG_of_forall_finite_orbit hall
  exact not_finite_iff_infinite.2 (infinite_GG_of_criticalRadius_lt hn hs) hfin

/-- If some radius gives an infinite group, the group is infinite at the critical radius. -/
theorem criticalRadius_mem_infiniteRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n ∈ infiniteRadii n :=
  mem_infiniteRadii.2 (infinite_GG_iff_exists_infinite_orbit.2
    (exists_infinite_orbit_criticalRadius hn))

/-- When the infinite-group radii are nonempty, they form a closed half-line. -/
theorem infiniteRadii_eq_Ici {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    infiniteRadii n = Ici (criticalRadius n) :=
  Subset.antisymm (fun _ h ↦ criticalRadius_le (mem_infiniteRadii.1 h))
    (fun _ h ↦ mem_infiniteRadii_of_le h (criticalRadius_mem_infiniteRadii hn))

/-- An attained critical radius lies strictly above the tangency radius. -/
theorem one_lt_criticalRadius {n : ℕ} (hn : (infiniteRadii n).Nonempty) : 1 < criticalRadius n :=
  let ⟨_, hp⟩ := exists_infinite_orbit_criticalRadius hn
  one_lt_of_infinite hp

/-- If some radius gives an infinite group, at the critical radius there is a point on a
boundary circle with an infinite orbit. -/
theorem exists_infinite_orbit_on_boundary_criticalRadius {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) :
    TouchesBoundary {p : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite}
      (criticalRadius n) := by
  let r := criticalRadius n
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hn
  have hfin (s : ℝ) (hs : s < r) : (orbit n n s s p).Finite := by
    by_contra h
    exact not_finite_iff_infinite.2 (infinite_GG_of_infinite_orbit h)
      (finite_GG_of_lt_criticalRadius hs)
  have hinf : orbit n n r r p ⊆ {q : ℂ | (orbit n n r r q).Infinite} := by
    intro q hq
    change (orbit n n r r q).Infinite
    rw [← mulAction_orbit_eq] at hq
    rw [← mulAction_orbit_eq, MulAction.orbit_eq_iff.2 hq, mulAction_orbit_eq]
    exact hp
  rcases touchesBoundary_or_accumulatesInside n n hp hfin with
    ⟨q, hq, hbd⟩ | ⟨_, c, hc, q, hqc, hacc⟩
  · exact ⟨q, hinf hq, hbd⟩
  · have hclosed := isClosed_setOf_infinite_orbit n r
    have hsub : orbit n n r r p ∩ ball c r ⊆ {q : ℂ | (orbit n n r r q).Infinite} :=
      inter_subset_left.trans hinf
    refine ⟨q, closure_minimal hsub hclosed hacc.clusterPt.mem_closure, ?_⟩
    rcases hc with rfl | rfl
    · exact .inl hqc
    · exact .inr hqc

end TDCSG

end
