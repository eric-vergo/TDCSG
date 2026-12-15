/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical TDCSG.Walls.OrbitMeter
open scoped goldenRatio

namespace TDCSG.Walls.StarModel.ExceptionalOrbitReview

local notation "T" => seedThreshold 5
local notation "R" => criticalRadius 5
local notation "A" => ({0, -cosetOffset} : Set Label)

private theorem tips_fit (p : ℂ) (r : ℝ) :
    (∀ a ∈ A, T (p + 2 * proj a) ≤ r) ↔ T p ≤ r ∧ T (p - 10) ≤ r := by
  norm_num [map_neg, proj_cosetOffset, sub_eq_add_neg]

private theorem norm_ten : ‖(10 : ℂ)‖ = 10 := by norm_num

/-- The ordered tip displacement has the literal internal coordinate five. -/
theorem internal_offset : internal cosetOffset = 5 := by
  have h : internal (fun _ ↦ 1) = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (by
    simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)])
  rw [cosetOffset, internal_sub, internal_nsmul, internal_basis, dir_zero, h]
  norm_num

/-- The tip pair first fits at four, at one base in the entire plane. -/
theorem tip_marker : OrbitMarker 4 A := by
  have hfit : ∀ a ∈ A, T (5 + 2 * proj a) ≤ 4 := (tips_fit 5 4).mpr
    ⟨threshold_five.le, by
      rw [show (5 : ℂ) - 10 = -5 by norm_num, seedThreshold_neg, threshold_five]⟩
  refine ⟨(finite_singleton _).insert _, ⟨0, by simp⟩, by simp [weight_cosetOffset],
    ⟨⟨5, hfit⟩, ?_⟩, ⟨5, hfit, ?_⟩⟩
  · rintro r ⟨p, hp⟩
    obtain ⟨h₀, h₁⟩ := (tips_fit p r).mp hp
    have h := norm_sub_le p (p - 10)
    rw [sub_sub_cancel, norm_ten] at h
    linarith [norm_le_add_one h₀, norm_le_add_one h₁]
  · intro p hp
    obtain ⟨h₀, h₁⟩ := (tips_fit p 4).mp hp
    have hn := norm_le_add_one h₀
    have h := (Complex.re_le_norm p).trans hn
    have h' := (Complex.re_le_norm (-(p - 10))).trans
      (by simpa only [norm_neg] using norm_le_add_one h₁)
    simp only [Complex.neg_re, Complex.sub_re] at h'
    norm_num at h h' hn
    have hre : p.re = 5 := by linarith
    have hs : ‖p‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by gcongr
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at hs
    exact Complex.ext (by simpa using hre) (by norm_num; nlinarith)

/-- Above four the same positive pair occurs with bounded gaps in every eligible chart. -/
theorem tip_pair_above_four {r : ℝ} (hr : 4 < r) (x : ℂ) (hx : T x ≤ r) (i : Fin 5) :
    RelativelyDense {t | t ∈ sample x i r ∧ t - 5 ∈ sample x i r} := by
  have h := relativelyDense_labelOccurrences (critical_lt_four.trans hr) hx i
    tip_marker.finite tip_marker.weight_zero tip_marker.minimum.1 hr
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  simpa [labelOccurrences, h₀, internal_neg, internal_offset, sub_eq_add_neg, add_comm] using h

/-- A repetitive chart at radius five contains the very pair that detects failure at four. -/
theorem higher_radius_false_positive :
    ∃ x, T x < 5 ∧ IsRepetitive (sample x 0 5) ∧
      ∃ t, t ∈ sample x 0 5 ∧ t - 5 ∈ sample x 0 5 := by
  have hr : (4 : ℝ) < 5 := by norm_num
  obtain ⟨x, hx, h⟩ := exists_repetitive (critical_lt_four.trans hr)
  obtain ⟨d, _, hd⟩ := tip_pair_above_four hr x hx.le 0
  obtain ⟨u, hu, _⟩ := hd 0
  exact ⟨x, hx, h 0, u, hu⟩

private theorem chord_offsets (i j : Fin 5) (hij : dir i ≠ dir j) :
    4 * dir i ∈ contactOffsets 4 4 ∧ -4 * dir j ∈ contactOffsets 4 4 := by
  let a : Label := (2 : ℕ) • (basis i - basis j)
  have hp : proj a = 2 * (dir i - dir j) := by
    rw [show a = _ from rfl, map_nsmul, map_sub, proj_basis, proj_basis, nsmul_eq_mul]
    rfl
  have hi : internal a = 2 * ((dir i) ^ 2 - (dir j) ^ 2) := by
    rw [show a = _ from rfl, internal_nsmul, internal_sub, internal_basis, internal_basis]
    rfl
  have hdir (k : Fin 5) : ‖4 * dir k‖ = 4 := by norm_num [norm_mul]
  have hbase : (weight a = 0 ∨ weight a = 1) ∧ proj a ≠ 0 ∧
      ‖proj a‖ ≤ 4 ∧ ‖internal a‖ ≤ 4 := by
    refine ⟨Or.inl ?_, ?_, ?_, ?_⟩
    · rw [show a = _ from rfl, map_nsmul, map_sub, weight_basis, weight_basis, sub_self,
        smul_zero]
    · rw [hp]
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hij)
    · rw [hp, norm_mul, Complex.norm_two]
      have h := norm_sub_le (dir i) (dir j)
      norm_num at h
      linarith
    · rw [hi, norm_mul, Complex.norm_two]
      have h := norm_sub_le ((dir i) ^ 2) ((dir j) ^ 2)
      norm_num [norm_pow] at h
      linarith
  have hf (k : Fin 5) : 4 * dir k ∈ cyclotomicField 5 :=
    mul_mem (by norm_num) (by simpa using Exterior.proj_mem_cyclotomicField (basis k))
  constructor <;> apply mem_iUnion₂.mpr <;> refine ⟨a, hbase, ⟨?_, ?_⟩, ?_⟩
  · exact mem_sphere_zero_iff_norm.mpr (hdir i)
  · rw [mem_sphere, dist_eq_norm, hp, show 4 * dir i - 2 * (2 * (dir i - dir j)) =
        4 * dir j by ring]
    exact hdir j
  · exact hf i
  · rw [mem_sphere_zero_iff_norm, show -4 * dir j = -(4 * dir j) by ring, norm_neg]
    exact hdir j
  · rw [mem_sphere, dist_eq_norm, hp, show -4 * dir j - 2 * (2 * (dir i - dir j)) =
        -(4 * dir i) by ring, norm_neg]
    exact hdir i
  · rw [show -4 * dir j = -(4 * dir j) by ring]
    exact neg_mem (hf j)

/-- Every ray in the arithmetic upper bound is realized by a genuine chord. -/
theorem contactOffsets_four_eq : contactOffsets 4 4 =
    {z | ∃ i : Fin 5, z = 4 * dir i ∨ z = -4 * dir i} := by
  refine subset_antisymm (fun _ ↦ Four.contact_direction) ?_
  rintro _ ⟨i, hi⟩
  have h01 : dir 0 ≠ dir 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [dir_zero, Complex.one_re, show (dir 1).re = (φ - 1) / 2 by simpa [dir] using re_zeta]
      at hre
    nlinarith [Real.goldenRatio_sq]
  have hj : ∃ j : Fin 5, dir i ≠ dir j := by
    by_cases h : dir i = dir 0
    · exact ⟨1, h ▸ h01⟩
    · exact ⟨0, h⟩
  obtain ⟨j, hj⟩ := hj
  rcases hi with rfl | rfl
  · exact (chord_offsets i j hj).1
  · exact (chord_offsets j i hj.symm).2

/-- Even the chord with half-difference `1` passes both bounds but has a non-field contact. -/
theorem field_condition_needed : ∃ z : ℂ,
    ‖z‖ = 4 ∧ ‖z - 2 * proj (basis 0)‖ = 4 ∧ z ∉ cyclotomicField 5 := by
  let z : ℂ := ⟨1, Real.sqrt 15⟩
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h₀ : ‖z‖ = 4 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    change ‖z‖ ^ 2 = 1 * 1 + Real.sqrt 15 * Real.sqrt 15 at h
    nlinarith [norm_nonneg z]
  have h₁ : ‖z - 2 * proj (basis 0)‖ = 4 := by
    rw [proj_basis, dir_zero, mul_one]
    have h := Complex.sq_norm (z - 2)
    simp [Complex.normSq_apply, z, Complex.sub_re, Complex.sub_im] at h
    nlinarith [norm_nonneg (z - 2)]
  refine ⟨z, h₀, h₁, fun hk ↦ ?_⟩
  have hz : z ∈ contactOffsets 4 4 := mem_iUnion₂.mpr ⟨basis 0,
    by norm_num [proj_basis, internal_basis],
    ⟨mem_sphere_zero_iff_norm.mpr h₀, by rwa [mem_sphere, dist_eq_norm]⟩, hk⟩
  obtain ⟨i, hi⟩ := Four.contact_direction hz
  have hφ : 3 / 2 < φ := by
    rw [Real.goldenRatio]
    have h : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hdir : (dir i).re = 1 ∨ (dir i).re = (φ - 1) / 2 ∨ (dir i).re = -φ / 2 := by
    fin_cases i
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simpa [dir] using re_zeta))
    · exact Or.inr (Or.inr re_zeta_sq)
    · exact Or.inr (Or.inr re_zeta_pow_three)
    · exact Or.inr (Or.inl re_zeta_pow_four)
  rcases hi with hi | hi <;> have h := congrArg Complex.re hi <;>
    simp [z, Complex.mul_re] at h <;> rcases hdir with hdir | hdir | hdir <;> linarith

private theorem necklace_le_four : necklaceRadius 5 ≤ 4 := by
  rw [necklaceRadius_five]
  have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩
  linarith

private theorem cap_threshold : T (-1 + 4 * dir 2) = 4 := by
  let z : ℂ := -1 + 4 * dir 2
  have hl : dist z leftCenter = 4 := by
    rw [dist_eq_norm, leftCenter, show z - -1 = 4 * dir 2 by dsimp [z]; ring]
    norm_num [norm_mul]
  have hh : dist z rightCenter ≥ 4 := by
    rw [dist_eq_norm, rightCenter]
    have h := Complex.re_le_norm (-(z - 1))
    rw [norm_neg, Complex.neg_re, Complex.sub_re, Complex.one_re] at h
    have hre : z.re = -1 - 2 * φ := by
      simp [z, Complex.add_re, Complex.mul_re, show (dir 2).re = -φ / 2 from re_zeta_sq]
      ring
    have hφ : 1 < φ := Real.one_lt_goldenRatio
    linarith
  refine le_antisymm ?_ (le_of_not_gt fun h ↦ ?_)
  · change z ∈ closedSublevel 4
    rw [(closedSublevel_eq_closedUnion_iff critical_lt_four.le).mpr necklace_le_four]
    exact Or.inl (mem_closedBall.mpr hl.le)
  · rcases closedSublevel_subset_closedUnion (T z) (show T z ≤ T z from le_rfl) with hz | hz
    · exact hl.ge.not_gt ((mem_closedBall.mp hz).trans_lt h)
    · exact hh.not_gt ((mem_closedBall.mp hz).trans_lt h)

/-- The interior alternative at three has actual contacts despite its joint strict shift. -/
theorem interior_candidate_has_contact : T (3 : ℂ) ≤ 4 ∧ IsRepetitive (sample 3 0 4) ∧
    ∃ a : Label, weight a = 0 ∧ T (endpoint 3 0 a) = 4 := by
  have hx : T (3 : ℂ) ≤ 4 := by
    change (3 : ℂ) ∈ closedSublevel 4
    rw [(closedSublevel_eq_closedUnion_iff critical_lt_four.le).mpr necklace_le_four]
    exact Or.inl (by norm_num [leftDisk, mem_closedBall, leftCenter, dist_eq_norm])
  refine ⟨hx, (repetitive_iff_joint critical_lt_four hx 0).mpr
    (Four.joint_of_three (a := 0) (map_zero _) (Or.inl (by simp))), ?_⟩
  let a : Label := (2 : ℕ) • (basis 2 - basis 0)
  refine ⟨a, ?_, ?_⟩
  · rw [show a = _ from rfl, map_nsmul, map_sub, weight_basis, weight_basis, sub_self, smul_zero]
  · rw [endpoint_zero_index, show (3 : ℂ) + 2 * proj a = -1 + 4 * dir 2 by
      rw [show a = _ from rfl, map_nsmul, map_sub, proj_basis, proj_basis, dir_zero, nsmul_eq_mul]
      norm_num
      ring]
    exact cap_threshold

#print axioms tip_marker
#print axioms internal_offset
#print axioms higher_radius_false_positive
#print axioms contactOffsets_four_eq
#print axioms field_condition_needed
#print axioms interior_candidate_has_contact
#print axioms finite_exceptionalOrbits
#print axioms exists_orbitMarker_menu
#print axioms OrbitMarker.decode
#print axioms Exceptional.one_le_mul
#print axioms Four.radius_two
#print axioms Four.exceptionalClasses_eq
#print axioms Four.exceptionalOrbits_eq

end TDCSG.Walls.StarModel.ExceptionalOrbitReview
