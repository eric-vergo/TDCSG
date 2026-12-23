/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.StarModelControls

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel

namespace TDCSG.StarModelReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r : ℝ} {x : ℂ}

-- Even at criticality every orbit point has an integral label in some chart.
theorem orbit_eq_union (x : ℂ) (r : ℝ) :
    orbit 5 5 r r x = ⋃ i, physical x i r := by
  ext z
  rw [mem_iUnion]
  constructor
  · intro hz
    obtain ⟨_, ⟨w, rfl, -⟩, he⟩ := (Continuation.mem_orbit_iff_active (by decide)).mp hz
    obtain ⟨i, a, ha, hw⟩ := globalWord_endpoint w
    exact ⟨i, a, ha, (hw x).symm.trans he, hz⟩
  · rintro ⟨_, _, -, -, h⟩
    exact h

-- At the first radius, the strict sublevel is empty but a chart has an accumulation point.
theorem critical_failure : ∃ i, derivedSet (physical 0 i R) ≠ strictSublevelClosure R := by
  have hi : (orbit 5 5 R R 0).Infinite := five_critical_coexistence.1
  by_contra! he
  apply hi
  rw [orbit_eq_union]
  apply finite_iUnion
  intro i
  by_contra hn
  have hi' : (physical 0 i R).Infinite := hn
  have hsub : physical 0 i R ⊆ closure (orbit 5 5 R R 0) := by
    rintro _ ⟨_, -, -, h⟩
    exact subset_closure h
  obtain ⟨z, -, hz⟩ := hi'.exists_accPt_of_subset_isCompact (isCompact_closure_orbit hi) hsub
  have h : z ∈ derivedSet (physical 0 i R) := hz
  rw [he, strictSublevelClosure_eq_empty_of_le le_rfl] at h
  exact h

-- An arbitrary single chart already recognizes infinitude in the stated range.
theorem meyer_iff_infinite (hr : R < r) (i : Fin 5) :
    IsMeyer (sample x i r) ↔ (orbit 5 5 r r x).Infinite := by
  refine ⟨fun hm hf ↦ ?_, fun h ↦
    (modelSet hr ((infinite_orbit_iff_seedThreshold_le five_radii).mp h) i).1⟩
  let A := {a : Label | weight a = 0 ∧ endpoint x i a ∈ orbit 5 5 r r x}
  have ha : A.Finite := by
    apply Set.Finite.of_finite_image (f := endpoint x i)
    · exact hf.subset (by rintro _ ⟨a, h, rfl⟩; exact h.2)
    · intro a ha b hb he
      apply eq_of_weight_proj (ha.1.trans hb.1.symm)
      rwa [endpoint, endpoint, add_right_inj, mul_right_inj' (by norm_num : (2 : ℂ) ≠ 0)] at he
  obtain ⟨B, hB⟩ := (ha.image internal).isBounded.exists_norm_le
  obtain ⟨D, _, hd⟩ := hm.1
  obtain ⟨_, ⟨a, hw, rfl, he⟩, h⟩ := hd ((B + D + 1 : ℝ) : ℂ)
  have h' := (norm_sub_norm_le ((B + D + 1 : ℝ) : ℂ) (internal a)).trans h
  rw [Complex.norm_real, Real.norm_eq_abs] at h'
  linarith [le_abs_self (B + D + 1), hB _ ⟨a, ⟨hw, he⟩, rfl⟩]

theorem finite_control (i : Fin 5) : ¬ IsMeyer (sample 6 i 4) := by
  rw [meyer_iff_infinite critical_lt_four, infinite_orbit_iff_seedThreshold_le five_radii]
  intro h
  have he := norm_le_add_one h
  norm_num at he

theorem chart_recovers_radius (hr : R < r) (h : (orbit 5 5 r r x).Infinite) (i : Fin 5) :
    radiusOfDiameter (diam (derivedSet (physical x i r))) = r := by
  rw [derivedSet_physical hr ((infinite_orbit_iff_seedThreshold_le five_radii).mp h),
    radiusOfDiameter_strictSublevelClosure hr]

theorem zero_seed_all_charts (hr : R < r) (i : Fin 5) :
    IsMeyer (sample 0 i r) ∧ IsDelone (sample 0 i r) ∧ IsAperiodic (sample 0 i r) ∧
      {a : Label | weight a = 0 ∧ T (endpoint 0 i a) = r}.Finite := by
  have hx : T 0 ≤ r := zero_mem_closedSublevel hr.le
  obtain ⟨hm, hd, ha⟩ := modelSet hr hx i
  exact ⟨hm, hd, ha, finite_contacts hr hx i⟩

theorem strict_part_at_four :
    ∃ y ∈ orbit 5 5 4 4 5, (strictOrbit 5 4 y).Infinite ∧
      (orbit 5 5 4 4 5 \ strictOrbit 5 4 y).Finite ∧ 5 ∉ strictOrbit 5 4 y := by
  obtain ⟨y, hy, hi, he, hf⟩ := strict_component critical_lt_four threshold_five.le
  refine ⟨y, hy, hi, hf, ?_⟩
  rw [he]
  exact fun h ↦ threshold_five.not_lt h.2

theorem offset_value : internal cosetOffset = 5 := by
  have h : internal (cosetOffset - (5 : ℕ) • basis 0) = 0 := by
    rw [internal_eq_zero_iff_proj_eq_zero, map_sub, proj_cosetOffset, map_nsmul, proj_basis]
    norm_num [nsmul_eq_mul]
  rw [internal_sub, internal_nsmul, internal_basis, dir_zero] at h
  norm_num at h
  exact sub_eq_zero.mp h

-- The exceptional pair is at the exact internal coordinates zero and minus five.
theorem exceptional_pair (t : ℂ) :
    t ∈ sample 5 0 4 ∧ t - 5 ∈ sample 5 0 4 ↔ t = 0 := by
  simpa only [offset_value] using unique_pair_four t

theorem exceptional_disk : patchReturns (sample 5 0 4) 0 5 = {0} := by
  ext t
  constructor
  · intro ht
    obtain ⟨h₀, h₅⟩ := (exceptional_pair 0).mpr rfl
    apply (exceptional_pair t).mp
    constructor
    · simpa using (ht 0 (by norm_num)).mp h₀
    · have h := (ht (0 - 5) (by norm_num)).mp h₅
      rwa [show (0 : ℂ) - 5 + t = t - 5 by ring] at h
  · rintro (rfl : t = 0)
    exact fun _ _ ↦ by rw [add_zero]

-- At the very same radius, all patches from a suitable seed recur even in the
-- exceptional chart. The reverse inclusion fails on just the displayed pair.
theorem asymmetric_transfer :
    ∃ x, T x < 4 ∧ ∀ i, IsRepetitive (sample x i 4) ∧
      (∀ c H, RelativelyDense (occurrences (sample x i 4) (sample 5 0 4) c H)) ∧
      ∀ t : ℂ, ¬ (t ∈ sample x i 4 ∧ t - 5 ∈ sample x i 4) := by
  obtain ⟨x, hx, h⟩ := exists_repetitive critical_lt_four
  refine ⟨x, hx, fun i ↦ ⟨h i, relativelyDense_occurrences critical_lt_four hx.le
    threshold_five.le (h i) 0, fun t ↦ ?_⟩⟩
  simpa only [offset_value] using pair_forbidden_four hx.le (h i) t

#print axioms endpoint_add
#print axioms endpoint_zero
#print axioms endpoint_zero_index
#print axioms eq_of_weight_internal
#print axioms five_radii
#print axioms continuous_threshold
#print axioms norm_le_add_one
#print axioms globalWord_endpoint
#print axioms exists_globalWord_endpoint
#print axioms TDCSG.Walls.StarModel.mem_orbit_iff
#print axioms endpoint_mem_orbit_iff
#print axioms internal_mem_sample_iff
#print axioms strict_component
#print axioms finite_contacts
#print axioms relativelyDense_internal
#print axioms relativelyDense_chart
#print axioms relativelyDense_sample
#print axioms derivedSet_physical
#print axioms proj_bound
#print axioms shift_eq_zero
#print axioms physical_nonempty
#print axioms isBounded_physical
#print axioms sample_aperiodic
#print axioms modelSet
#print axioms Joint.open_shifts
#print axioms Joint.repetitive
#print axioms finite_test_shift
#print axioms unique_positive_pattern
#print axioms patchReturns_eq_singleton
#print axioms repetitive_iff_joint
#print axioms occurrences_self
#print axioms relativelyDense_occurrences
#print axioms relativelyDense_copies
#print axioms missing_from_repetitive
#print axioms repetitive_iff_copies
#print axioms repetitive_of_no_contacts
#print axioms dense_ne_threshold
#print axioms dense_nonsingular
#print axioms exists_repetitive
#print axioms critical_lt_four
#print axioms threshold_five
#print axioms tip_pair_iff
#print axioms unique_pair_four
#print axioms not_joint_of_tip
#print axioms pair_forbidden_four
#print axioms not_joint_four
#print axioms exceptional_four
#print axioms orbit_eq_union
#print axioms critical_failure
#print axioms meyer_iff_infinite
#print axioms finite_control
#print axioms chart_recovers_radius
#print axioms zero_seed_all_charts
#print axioms strict_part_at_four
#print axioms offset_value
#print axioms exceptional_pair
#print axioms exceptional_disk
#print axioms asymmetric_transfer

end TDCSG.StarModelReview
