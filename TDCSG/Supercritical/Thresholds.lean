/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Existence
public import TDCSG.Supercritical.Necklace

import TDCSG.BoundaryContact
import TDCSG.DiskUnion

/-!
# The thresholds for equal radii

For admissible orders the radii with all orbits infinite form a closed upper ray
starting at or above two. The lower bound comes from a disk centre, attainment from
stability, and upward closure from descent. The density thresholds bound open upper
rays without any assumption that they are attained.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Supercritical

/-- Positive radii satisfying an orbit property with the indicated seed domain. -/
def positiveRadii (P : ℝ → Set ℂ → Prop) (D : ℝ → Set ℂ) : Set ℝ :=
  {r | 0 < r ∧ P r (D r)}

/-- Infimum for existence of an infinite orbit. -/
noncomputable def firstRadius (m n : ℕ) : ℝ :=
  sInf (positiveRadii (HasInfinite m n) closedUnion)

/-- Infimum for every seed to have infinite orbit. -/
noncomputable def superRadius (m n : ℕ) : ℝ :=
  sInf (positiveRadii (AllInfinite m n) closedUnion)

/-- Infimum for existence of a dense orbit. -/
noncomputable def denseRadius (m n : ℕ) : ℝ :=
  sInf (positiveRadii (HasDense m n) closedUnion)

/-- Infimum for every seed to have dense orbit. -/
noncomputable def minimalRadius (m n : ℕ) : ℝ :=
  sInf (positiveRadii (AllDense m n) closedUnion)

variable {m n : ℕ} {r : ℝ} {P : ℝ → Set ℂ → Prop} {D : ℝ → Set ℂ}

theorem bddBelow_positiveRadii : BddBelow (positiveRadii P D) :=
  ⟨0, fun _ h ↦ h.1.le⟩

theorem hasInfinite_closedUnion_iff :
    HasInfinite m n r (closedUnion r) ↔ Infinite (GG m n r r) := by
  rw [infinite_GG_iff_exists_infinite_orbit]
  refine ⟨fun ⟨p, _, h⟩ ↦ ⟨p, h⟩, ?_⟩
  rintro ⟨p, h⟩
  refine ⟨p, ?_, h⟩
  by_contra hp
  apply h
  apply (finite_singleton p).subset
  rintro _ ⟨g, hg, rfl⟩
  exact apply_eq_of_notMem_diskUnion hg hp

/-- The first threshold recovers the critical radius for equal orders. -/
theorem firstRadius_eq_criticalRadius (n : ℕ) : firstRadius n n = criticalRadius n := by
  unfold firstRadius criticalRadius
  congr 1
  ext r
  rw [positiveRadii, mem_ofPred_eq, hasInfinite_closedUnion_iff, mem_infiniteRadii]
  exact and_iff_right_of_imp fun h ↦ zero_lt_one.trans_le (one_le_of_mem_infiniteRadii h)

/-- Below two, the left centre is fixed by both generators. -/
theorem orbit_leftCenter_of_lt_two (m n : ℕ) (hr : r < 2) :
    orbit m n r r leftCenter = {leftCenter} := by
  have hf := finite_singleton leftCenter
  refine Subset.antisymm (orbit_subset (mem_singleton _) ?_ ?_)
    (singleton_subset_iff.mpr (mem_orbit_self _ _ _ _ _))
  · apply diskPerm_mem_preserving_of_finite hf
    rintro _ rfl _
    exact rotation_self _ _
  · apply diskPerm_mem_preserving_of_finite hf
    rintro _ rfl h
    have hd : dist leftCenter rightCenter = 2 := by
      rw [dist_comm]
      norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
    exact absurd (hd ▸ mem_closedBall.mp h : 2 ≤ r) hr.not_ge

theorem two_le_of_allInfinite (h : AllInfinite m n r (closedUnion r)) : 2 ≤ r := by
  obtain ⟨p, hp⟩ := h.1
  have hr := pos_of_infinite (h.2 p hp)
  by_contra! hlt
  apply h.2 leftCenter (.inl (mem_closedBall_self hr.le))
  rw [orbit_leftCenter_of_lt_two m n hlt]
  exact finite_singleton _

private theorem upper_mem (h : Admissible m n) :
    upperBound m n ∈ positiveRadii (AllDense m n) closedUnion :=
  ⟨by linarith [two_le_upperBound h], allDense_of_upperBound_le h le_rfl⟩

private theorem minimal_sub_dense :
    positiveRadii (AllDense m n) closedUnion ⊆ positiveRadii (HasDense m n) closedUnion := by
  rintro r ⟨hr, ⟨p, hp⟩, hall⟩
  exact ⟨hr, p, hp, hall p hp⟩

private theorem dense_sub_super :
    positiveRadii (HasDense m n) closedUnion ⊆ positiveRadii (AllInfinite m n) closedUnion :=
  fun _ h ↦ ⟨h.1, h.2.allInfinite h.1⟩

theorem minimalRadius_le_upperBound (h : Admissible m n) : minimalRadius m n ≤ upperBound m n :=
  csInf_le bddBelow_positiveRadii (upper_mem h)

theorem denseRadius_le_minimalRadius (h : Admissible m n) :
    denseRadius m n ≤ minimalRadius m n :=
  csInf_le_csInf bddBelow_positiveRadii ⟨_, upper_mem h⟩ minimal_sub_dense

theorem superRadius_le_denseRadius (h : Admissible m n) :
    superRadius m n ≤ denseRadius m n :=
  csInf_le_csInf bddBelow_positiveRadii ⟨_, minimal_sub_dense (upper_mem h)⟩ dense_sub_super

theorem superRadius_le_upperBound (h : Admissible m n) : superRadius m n ≤ upperBound m n :=
  (superRadius_le_denseRadius h).trans <|
    (denseRadius_le_minimalRadius h).trans (minimalRadius_le_upperBound h)

private theorem super_nonempty (h : Admissible m n) :
    (positiveRadii (AllInfinite m n) closedUnion).Nonempty :=
  ⟨_, dense_sub_super (minimal_sub_dense (upper_mem h))⟩

theorem firstRadius_le_superRadius (h : Admissible m n) :
    firstRadius m n ≤ superRadius m n := by
  apply csInf_le_csInf bddBelow_positiveRadii (super_nonempty h)
  rintro r ⟨hr, ⟨p, hp⟩, hall⟩
  exact ⟨hr, p, hp, hall p hp⟩

theorem two_le_superRadius (h : Admissible m n) : 2 ≤ superRadius m n :=
  le_csInf (super_nonempty h) fun _ hr ↦ two_le_of_allInfinite hr.2

/-- Universal infinitude includes its threshold, even for seeds on the boundary. -/
theorem allInfinite_superRadius (h : Admissible m n) :
    AllInfinite m n (superRadius m n) (closedUnion (superRadius m n)) := by
  apply allInfinite_closedUnion_of_mem_closure
  exact closure_mono (show positiveRadii (AllInfinite m n) closedUnion ⊆
    {s | AllInfinite m n s (closedUnion s)} from fun _ hr ↦ hr.2)
    (csInf_mem_closure (super_nonempty h) bddBelow_positiveRadii)

/-- Universal infinitude in the closed union holds precisely on the closed upper ray. -/
theorem allInfinite_closedUnion_iff {m n : ℕ} {r : ℝ} (h : Admissible m n) :
    AllInfinite m n r (closedUnion r) ↔ superRadius m n ≤ r := by
  refine ⟨fun hr ↦ csInf_le bddBelow_positiveRadii ⟨?_, hr⟩, fun hr ↦ ?_⟩
  · linarith [two_le_of_allInfinite hr]
  · exact (allInfinite_superRadius h).mono_radius h.left_le h.right_le h.orders
      (two_le_superRadius h) hr

/-- The same closed upper ray governs the open union. -/
theorem allInfinite_openUnion_iff (h : Admissible m n) :
    AllInfinite m n r (openUnion r) ↔ superRadius m n ≤ r :=
  allInfinite_openUnion_iff_closedUnion.trans (allInfinite_closedUnion_iff h)

theorem hasDense_of_denseRadius_lt (h : Admissible m n) (hr : denseRadius m n < r) :
    HasDense m n r (closedUnion r) := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt
    (show (positiveRadii (HasDense m n) closedUnion).Nonempty from
      ⟨_, minimal_sub_dense (upper_mem h)⟩) hr
  exact hs.2.mono_radius h.left_le h.right_le h.orders
    (two_le_of_allInfinite (hs.2.allInfinite hs.1)) hsr.le

theorem allDense_of_minimalRadius_lt (h : Admissible m n) (hr : minimalRadius m n < r) :
    AllDense m n r (closedUnion r) := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt
    (show (positiveRadii (AllDense m n) closedUnion).Nonempty from ⟨_, upper_mem h⟩) hr
  exact hs.2.mono_radius h.left_le h.right_le h.orders
    (two_le_of_allInfinite (hs.2.allInfinite hs.1)) hsr.le

/-- A quantitative lower bound for the fivefold supercritical radius. -/
theorem necklaceRadius_five_le_superRadius : necklaceRadius 5 ≤ superRadius 5 5 := by
  have h : Admissible 5 5 := by unfold Admissible; decide
  by_contra! hr
  exact (five_obstructions (by linarith [two_le_superRadius h]) hr _ (.inl rfl)).1
    (allInfinite_superRadius h)

/-- At order five the first and universal thresholds differ strictly. -/
theorem firstRadius_five_lt_superRadius : firstRadius 5 5 < superRadius 5 5 := by
  rw [firstRadius_eq_criticalRadius]
  exact criticalRadius_five_lt_necklaceRadius.trans_le necklaceRadius_five_le_superRadius

end TDCSG.Supercritical
