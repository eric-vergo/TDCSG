/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MovingNeighborhood
public import TDCSG.CriticalRadius.SeedThreshold

/-!
# Seed thresholds near a minimal strict set

Suppose the critical radius is transcendental and a minimal strict set `K` at that radius
has interior. A finite family of algebraic centers describes all sublevel sets of the seed
threshold in a single open neighborhood of `K`. Outside `K` the threshold is the minimum
over branches of the maximum distance to a center in the branch.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- A finite disk description of the seed thresholds on an open neighborhood of a
critical set. At each threshold in the neighborhood the disk set is minimal for strict
moves and its interior is the union of the disk sets with smaller radii. -/
structure IsSeedThresholdNeighborhood (n : ℕ) (K : Set ℂ) (T : Finset (Finset ℂ))
    (W : Set ℂ) : Prop where
  transcendental : ¬ IsAlgebraic ℚ (criticalRadius n)
  interior_nonempty : (interior K).Nonempty
  algebraic : ∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a
  critical : movingDiskSet T (criticalRadius n) = K
  isOpen : IsOpen W
  subset : K ⊆ W
  sublevel : ∀ ⦃x⦄, x ∈ W → ∀ s : ℝ,
    seedThreshold n x ≤ s ↔ criticalRadius n ≤ s ∧ x ∈ movingDiskSet T s
  minimal : ∀ ⦃x⦄, x ∈ W →
    IsMinimalStrictSet n (seedThreshold n x) (movingDiskSet T (seedThreshold n x))
  interior_eq : ∀ ⦃x⦄, x ∈ W → interior (movingDiskSet T (seedThreshold n x)) =
    ⋃ t < seedThreshold n x, movingDiskSet T t

variable {n : ℕ} {K W : Set ℂ} {T : Finset (Finset ℂ)} {x : ℂ}

/-- A minimal strict set with interior at a transcendental critical radius admits one
finite disk description of every seed threshold in an open neighborhood. -/
theorem IsMinimalStrictSet.exists_seedThreshold_neighborhood
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hInt : (interior K).Nonempty)
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ T W, IsSeedThresholdNeighborhood n K T W := by
  let R := criticalRadius n
  obtain ⟨T, hT, he, U, -, -, M, hnear⟩ := hK.exists_movingDiskSet_neighborhood hInt hr
  have hn : (infiniteRadii n).Nonempty :=
    ⟨R, infinite_GG_of_infinite_orbit (hK.infinite _ (interior_subset hInt.choose_spec))⟩
  have hle (x : ℂ) : R ≤ seedThreshold n x :=
    (isLeast_seedThreshold hn).2 (mem_range_self x)
  have hlocal : ∀ᶠ s in 𝓝[≥] R,
      movingDiskSet T s = {x ∈ U | seedThreshold n x ≤ s} ∧
      IsMinimalStrictSet n s (movingDiskSet T s) ∧
      interior (movingDiskSet T s) = ⋃ t < s, movingDiskSet T t := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (eventually_interior_movingDiskSet_eq hr hT).filter_mono nhdsWithin_le_nhds]
      with s hs hrs hsInt
    obtain ⟨heq, hmin, -⟩ := hs.2.2.2 hrs
    exact ⟨by simpa only [infinite_orbit_iff_seedThreshold_le hn] using heq, hmin, hsInt⟩
  obtain ⟨b, hb, hI⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hlocal
  -- Use the interior of the last disk set in this interval. Every point here has
  -- threshold at most b, so the formula automatically extends to all larger radii.
  let W := interior (movingDiskSet T b)
  have hW {x : ℂ} (hx : x ∈ W) : x ∈ U ∧ seedThreshold n x ∈ Icc R b := by
    have h := (hI (right_mem_Icc.2 hb.le)).1.subset (interior_subset hx)
    exact ⟨h.1, hle x, h.2⟩
  refine ⟨T, W, hr, hInt, hT, he, isOpen_interior,
    he.symm.subset.trans (movingDiskSet_subset_interior T hb), ?_,
    fun _ hx ↦ (hI (hW hx).2).2.1, fun _ hx ↦ (hI (hW hx).2).2.2⟩
  intro x hx s
  refine ⟨fun hs ↦ ⟨(hle x).trans hs, ?_⟩, fun hs ↦ ?_⟩
  · rcases le_total s b with hsb | hbs
    · exact (hI ⟨(hle x).trans hs, hsb⟩).1.symm.subset ⟨(hW hx).1, hs⟩
    · exact movingDiskSet_mono T hbs (interior_subset hx)
  · rcases le_total s b with hsb | hbs
    · exact ((hI ⟨hs.1, hsb⟩).1.subset hs.2).2
    · exact (hW hx).2.2.trans hbs

namespace IsSeedThresholdNeighborhood

variable (h : IsSeedThresholdNeighborhood n K T W)
include h

/-- The critical set consists of exactly the seeds at the minimum threshold in `W`. -/
theorem eq_criticalRadius_iff (hx : x ∈ W) :
    seedThreshold n x = criticalRadius n ↔ x ∈ K := by
  have hle := ((h.sublevel hx _).1 le_rfl).1
  rw [← h.critical]
  exact ⟨fun he ↦ ((h.sublevel hx _).1 he.le).2,
    fun hxK ↦ ((h.sublevel hx _).2 ⟨le_rfl, hxK⟩).antisymm hle⟩

/-- An exterior seed attains the minimum over branches of the maximum distance to a center
in the branch. One of the centers realizes the threshold. -/
theorem exists_dist_eq (hx : x ∈ W \ K) :
    ∃ B ∈ T, ∃ a ∈ B, seedThreshold n x = dist x a ∧
      (∀ b ∈ B, dist x b ≤ dist x a) ∧ ∀ C ∈ T, ∃ c ∈ C, dist x a ≤ dist x c := by
  have hbound (C : Finset ℂ) (hC : C ∈ T) : ∃ c ∈ C, seedThreshold n x ≤ dist x c := by
    obtain ⟨a, ha, hlt⟩ : ∃ a ∈ C, criticalRadius n < dist x a := by
      by_contra! hle
      exact hx.2 (h.critical.subset (mem_iUnion₂.2 ⟨C, hC,
        mem_iInter₂.2 fun a ha ↦ mem_closedBall.2 (hle a ha)⟩))
    obtain ⟨c, hc, hmax⟩ := C.exists_max_image (dist x) ⟨a, ha⟩
    exact ⟨c, hc, (h.sublevel hx.1 _).2 ⟨hlt.le.trans (hmax a ha),
      mem_iUnion₂.2 ⟨C, hC, mem_iInter₂.2 fun b hb ↦ mem_closedBall.2 (hmax b hb)⟩⟩⟩
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 (((h.sublevel hx.1 _).1 le_rfl).2)
  obtain ⟨a, ha, hle⟩ := hbound B hB
  have hu (b : ℂ) (hb : b ∈ B) : dist x b ≤ seedThreshold n x :=
    mem_closedBall.1 (mem_iInter₂.1 hxB b hb)
  refine ⟨B, hB, a, ha, hle.antisymm (hu a ha), fun b hb ↦ (hu b hb).trans hle, ?_⟩
  intro C hC
  obtain ⟨c, hc, hc'⟩ := hbound C hC
  exact ⟨c, hc, (hu a ha).trans hc'⟩

/-- Algebraic seeds outside the critical set have algebraic threshold in this neighborhood. -/
theorem isAlgebraic_seedThreshold (hx : x ∈ W \ K) (hp : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (seedThreshold n x) := by
  obtain ⟨B, hB, a, ha, he, -⟩ := h.exists_dist_eq hx
  rw [he]
  exact isAlgebraic_dist hp (h.algebraic B hB a ha)

private theorem interior_nonempty_at_threshold (hx : x ∈ W) :
    (interior (movingDiskSet T (seedThreshold n x))).Nonempty := by
  have hle := ((h.sublevel hx _).1 le_rfl).1
  exact h.interior_nonempty.mono
    (interior_mono (h.critical.symm.subset.trans (movingDiskSet_mono T hle)))

private theorem lt_of_mem_interior (hx : x ∈ W \ K) {y : ℂ} (hy : y ∈ W)
    (hyD : y ∈ interior (movingDiskSet T (seedThreshold n x))) :
    seedThreshold n y < seedThreshold n x := by
  have hlt := ((h.sublevel hx.1 _).1 le_rfl).1.lt_of_ne
    (fun he ↦ hx.2 ((h.eq_criticalRadius_iff hx.1).1 he.symm))
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 ((h.interior_eq hx.1).subset hyD)
  exact ((h.sublevel hy _).2 ⟨le_max_left _ _,
    movingDiskSet_mono T (le_max_right _ _) hyt⟩).trans_lt (max_lt hlt ht)

/-- A seed is interior to the moving disk set at its own threshold exactly when
it is interior to the critical set. -/
theorem mem_interior_iff (hx : x ∈ W) :
    x ∈ interior (movingDiskSet T (seedThreshold n x)) ↔ x ∈ interior K := by
  by_cases hxK : x ∈ K
  · rw [(h.eq_criticalRadius_iff hx).2 hxK, h.critical]
  · exact iff_of_false (fun hi ↦ (h.lt_of_mem_interior ⟨hx, hxK⟩ hx hi).false)
      (fun hi ↦ hxK (interior_subset hi))

/-- The seeds with infinite strict orbit at their own threshold are exactly the interior
points of the critical set in the neighborhood. -/
theorem infinite_strictOrbit_iff (hx : x ∈ W) :
    (strictOrbit n (seedThreshold n x) x).Infinite ↔ x ∈ interior K := by
  constructor
  · intro hinf
    have hmem := ((h.sublevel hx _).1 le_rfl).2
    exact (h.mem_interior_iff hx).1 ((h.minimal hx).mem_interior_of_infinite_strictOrbit
      (h.interior_nonempty_at_threshold hx) hmem hinf)
  · intro hi
    have hr := (h.eq_criticalRadius_iff hx).2 (interior_subset hi)
    exact (h.minimal hx).infinite_strictOrbit_of_mem_interior
      (hr.symm ▸ h.transcendental) ((h.mem_interior_iff hx).2 hi)

/-- On and beyond the frontier the strict orbit at the seed threshold is finite. -/
theorem finite_strictOrbit (hx : x ∈ W \ interior K) :
    (strictOrbit n (seedThreshold n x) x).Finite :=
  not_infinite.1 (fun hinf ↦ hx.2 ((h.infinite_strictOrbit_iff hx.1).1 hinf))

/-- In the neighborhood, all local minima of the threshold are global minima. -/
theorem isLocalMin_iff (hx : x ∈ W) : IsLocalMin (seedThreshold n) x ↔ x ∈ K := by
  constructor
  · intro hmin
    by_contra hxK
    have hxD := ((h.sublevel hx _).1 le_rfl).2
    have hc := (h.minimal hx).closure_interior_eq (h.interior_nonempty_at_threshold hx)
    have hnear : {y | seedThreshold n x ≤ seedThreshold n y} ∈ 𝓝 x := hmin
    obtain ⟨y, ⟨hy, hle⟩, hyD⟩ := mem_closure_iff_nhds.1 (hc.symm.subset hxD) _
      (inter_mem (h.isOpen.mem_nhds hx) hnear)
    exact (h.lt_of_mem_interior ⟨hx, hxK⟩ hy hyD).not_ge hle
  · intro hxK
    change ∀ᶠ y in 𝓝 x, seedThreshold n x ≤ seedThreshold n y
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    rw [(h.eq_criticalRadius_iff hx).2 hxK]
    exact ((h.sublevel hy _).1 le_rfl).1

/-- The local maxima in the neighborhood are precisely the interior points of the
critical set, where the threshold is locally constant. -/
theorem isLocalMax_iff (hx : x ∈ W) : IsLocalMax (seedThreshold n) x ↔ x ∈ interior K := by
  rw [← h.mem_interior_iff hx, mem_interior_iff_mem_nhds]
  constructor
  · intro hmax
    have hnear : {y | seedThreshold n y ≤ seedThreshold n x} ∈ 𝓝 x := hmax
    exact mem_of_superset (inter_mem (h.isOpen.mem_nhds hx) hnear) fun y hy ↦
      ((h.sublevel hy.1 _).1 hy.2).2
  · intro hnear
    change ∀ᶠ y in 𝓝 x, seedThreshold n y ≤ seedThreshold n x
    filter_upwards [h.isOpen.mem_nhds hx, hnear] with y hy hyD
    exact (h.sublevel hy _).2 ⟨((h.sublevel hx _).1 le_rfl).1, hyD⟩

end IsSeedThresholdNeighborhood

end TDCSG.CriticalRadius

end
