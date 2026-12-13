/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetRay
import TDCSG.CriticalRadius.RestrictedOrbit

/-!
# Uniform choices of seeds and subgroups for coset rays

Just above any radius, the stable shift spaces of all infinite seeds are contained in
those of a finite list of seeds. This lets one fix both the seed and the covering subgroup
for rays at every larger radius. The finite set of cosets may still depend on the radius.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)

variable {n : ℕ} {r : ℝ}

/-- Near a seed, the stable spaces of infinite orbits at slightly larger radii lie in
the stable space immediately to the right at that seed. -/
private theorem exists_pos_forall_stableShiftSpace_le (n : ℕ) (r : ℝ) (p : ℂ) :
    ∃ ε > (0 : ℝ), ∀ q ∈ ball p ε, ∀ t ≤ r + ε, (orbit n n t t q).Infinite →
      (orbit n n r r p).Infinite ∧ ∀ s > r, stableShiftSpace n t q ≤ stableShiftSpace n s p := by
  by_cases hp : (orbit n n r r p).Finite
  · obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hp
    refine ⟨ε, hε, fun q hq t ht hinf ↦ ?_⟩
    exact (hinf (finite_of_encard_le_coe (hN q hq t ht))).elim
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨u, hru, heq⟩ := exists_stableShiftSpace_eq_right hn r p
  refine ⟨(u - r) / 2, half_pos (sub_pos.mpr hru), fun q hq t ht _ ↦ ⟨hp, fun s hs ↦ ?_⟩⟩
  have hdist : dist (1 * p + 0) q ≤ u - t := by
    rw [one_mul, add_zero, dist_comm]
    linarith only [mem_ball.mp hq, ht]
  have hle : stableShiftSpace n t q ≤ stableShiftSpace n u p := by
    intro v hv
    simpa only [div_one] using div_mem_stableShiftSpace_of_reachableFrame hn
      (ReachableFrame.one (p := p) (r := u)) hdist hv
  rcases le_total u s with hus | hsu
  · exact hle.trans (stableShiftSpace_mono hus)
  · exact hle.trans (heq s ⟨hs, hsu⟩).ge

/-- A finite list of infinite seeds at `r` dominates all stable spaces at a common larger
radius `t`. Each infinite seed at `t` has its space contained in that of a single listed seed
at every radius above `r`. -/
theorem exists_gt_finset_forall_stableShiftSpace_le (n : ℕ) (r : ℝ) :
    ∃ t > r, ∃ S : Finset ℂ, (∀ p ∈ S, (orbit n n r r p).Infinite) ∧
      ∀ q : ℂ, (orbit n n t t q).Infinite →
        ∃ p ∈ S, ∀ s > r, stableShiftSpace n t q ≤ stableShiftSpace n s p := by
  classical
  choose ε hε hlocal using exists_pos_forall_stableShiftSpace_le n r
  let K := closedBall (0 : ℂ) (|r| + 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun p ↦ ball p (ε p)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (hε p)⟩
  have hne : T.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.mp (hT (mem_closedBall_self (by positivity)))
    exact ⟨p, hp⟩
  let δ := min 1 (T.inf' hne ε)
  have hδ : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff hne).2 fun p _ ↦ hε p)
  refine ⟨r + δ, lt_add_of_pos_right r hδ, T.filter fun p ↦ (orbit n n r r p).Infinite,
    fun _ hp ↦ (Finset.mem_filter.mp hp).2, fun q hq ↦ ?_⟩
  have hqK : q ∈ K := by
    have hnorm := norm_le_of_mem_diskUnion (setOf_infinite_orbit_subset_diskUnion _ _ hq)
    rw [max_self] at hnorm
    apply mem_closedBall_zero_iff.mpr
    have hδ₁ : δ ≤ 1 := min_le_left _ _
    linarith only [hnorm, hδ₁, le_abs_self r]
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hT hqK)
  have hδε : δ ≤ ε p := (min_le_right _ _).trans (Finset.inf'_le ε hp)
  obtain ⟨hinf, hle⟩ := hlocal p q hqp _ (add_le_add_right hδε r) hq
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hinf⟩, hle⟩

/-- One finite list of seeds works for every subgroup supporting a coset ray at `t`.
For each such subgroup the same listed seed works at every radius above `r`, from every
physical centre active there. -/
theorem exists_gt_finset_forall_hasCosetSwitchRay (n : ℕ) (r : ℝ) :
    ∃ t > r, ∃ S : Finset ℂ, (∀ p ∈ S, (orbit n n r r p).Infinite) ∧
      ∀ (q b : ℂ) (H : AddSubgroup ℂ), HasCosetSwitchRay n t q b H →
        ∃ p ∈ S, ∀ s > r, ∀ c : DiskCenter, dist p (c : ℂ) ≤ s → HasCosetSwitchRay n s p c H := by
  obtain ⟨t, ht, S, hS, hle⟩ := exists_gt_finset_forall_stableShiftSpace_le n r
  refine ⟨t, ht, S, hS, fun q b H h ↦ ?_⟩
  have hn := order_ne_zero_of_nonempty ⟨t, infinite_GG_of_infinite_orbit h.infinite_orbit⟩
  obtain ⟨p, hp, hsub⟩ := hle q h.infinite_orbit
  refine ⟨p, hp, fun s hs c hc ↦ ?_⟩
  obtain ⟨u, hru, hus⟩ := exists_between hs
  exact h.of_stableShiftSpace_le hn hus (hsub u hru) hc

/-- There is a gap to the right of every radius, uniform over all subgroups. A subgroup
supporting a ray at `t` already supports rays at every radius above `r` from a common seed
and initial centre. -/
theorem exists_gt_forall_hasCosetSwitchRay (n : ℕ) (r : ℝ) :
    ∃ t > r, ∀ (q b : ℂ) (H : AddSubgroup ℂ), HasCosetSwitchRay n t q b H →
      ∃ (p : ℂ) (c : DiskCenter), (orbit n n r r p).Infinite ∧ dist p (c : ℂ) ≤ r ∧
        ∀ s > r, HasCosetSwitchRay n s p c H := by
  obtain ⟨t, ht, S, hS, hfix⟩ := exists_gt_finset_forall_hasCosetSwitchRay n r
  refine ⟨t, ht, fun q b H h ↦ ?_⟩
  obtain ⟨p, hp, hray⟩ := hfix q b H h
  obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit (hS p hp)
  exact ⟨p, c, hS p hp, hc, fun s hs ↦ hray s hs c (hc.trans hs.le)⟩

/-- Any subgroup condition that can be met at each larger radius can be met by one subgroup
with a fixed seed and initial centre at all larger radii. -/
theorem forall_gt_exists_hasCosetSwitchRay_iff (P : AddSubgroup ℂ → Prop) :
    (∀ s > r, ∃ (p c : ℂ) (H : AddSubgroup ℂ), P H ∧ HasCosetSwitchRay n s p c H) ↔
      ∃ (p : ℂ) (c : DiskCenter) (H : AddSubgroup ℂ), P H ∧
        (orbit n n r r p).Infinite ∧ dist p (c : ℂ) ≤ r ∧
        ∀ s > r, HasCosetSwitchRay n s p c H := by
  constructor
  · intro h
    obtain ⟨t, ht, hfix⟩ := exists_gt_forall_hasCosetSwitchRay n r
    obtain ⟨q, b, H, hH, hray⟩ := h t ht
    obtain ⟨p, c, hp, hc, hall⟩ := hfix q b H hray
    exact ⟨p, c, H, hH, hp, hc, hall⟩
  · rintro ⟨p, c, H, hH, -, -, hray⟩ s hs
    exact ⟨p, c, H, hH, hray s hs⟩

/-- Dense coset walks at every larger radius admit one dense subgroup with proper integer
height and one initial state for all larger radii. The coset representatives may vary. -/
theorem forall_gt_hasDenseCosetWalk_iff :
    (∀ s > r, HasDenseCosetWalk n s) ↔
      ∃ (p : ℂ) (c : DiskCenter) (H : AddSubgroup ℂ) (h : H →+ ℤ),
        Dense (H : Set ℂ) ∧
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        (orbit n n r r p).Infinite ∧ dist p (c : ℂ) ≤ r ∧
        ∀ s > r, HasCosetSwitchRay n s p c H := by
  constructor
  · intro h
    obtain ⟨t, ht, hfix⟩ := exists_gt_forall_hasCosetSwitchRay n r
    obtain ⟨q, b, H, k, hdense, hproper, hray⟩ := (h t ht).exists_hasCosetSwitchRay
    obtain ⟨p, c, hp, hc, hall⟩ := hfix q b H hray
    exact ⟨p, c, H, k, hdense, hproper, hp, hc, hall⟩
  · rintro ⟨p, c, H, k, hdense, hproper, -, -, hray⟩ s hs
    exact (hray s hs).hasDenseCosetWalk hdense hproper

end TDCSG.CriticalRadius

end
