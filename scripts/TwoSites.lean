/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Controls for leakage from two occupation bits -/

set_option autoImplicit false

noncomputable section

open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open MeasureTheory TDCSG.Walls.OrbitMeter
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.SiteDecoder TDCSG.Physics.TwoSites
open scoped lp

namespace TDCSG.Physics.TwoSitesChecks

/-- The displacement is the positive orientation of the exceptional pair. -/
theorem probe :
    weight cosetOffset = 0 ∧ 2 * proj cosetOffset = 10 ∧ internal cosetOffset = 5 := by
  refine ⟨weight_cosetOffset, by norm_num [proj_cosetOffset], ?_⟩
  have h : internal (cosetOffset - (5 : ℕ) • basis 0) = 0 := by
    rw [internal_eq_zero_iff_proj_eq_zero, map_sub, proj_cosetOffset, map_nsmul, proj_basis]
    norm_num [nsmul_eq_mul]
  rw [internal_sub, internal_nsmul, internal_basis, dir_zero] at h
  norm_num at h
  exact sub_eq_zero.mp h

/-- Each site can be copied and corrected by itself. Their conjunction
leaks on the same encoding when only the occupation register is copied. -/
theorem separate_and_joint :
    ∃ (C : Code (pair 4 5)) (t : ℂ), t ≠ 0 ∧ Swapped C t ∧
      (∀ z, Corrects (bit C.encoder (site (pair 4 5) z)) (law (C.profile z))) ∧
      Channel (bit C.encoder (event (pair 4 5) 10)) ∧
      joint C 10 false = 0 ∧ 1 / 328 ≤ joint C 10 true := by
  have hr := TDCSG.Walls.StarModel.critical_lt_four
  obtain ⟨t, C, ht, hC⟩ := exists_swapped (s := 5) hr (hr.trans (by norm_num)) (by norm_num)
  exact ⟨C, t, ht, hC, corrects_site C, event_channel C 10, joint_four_five hC⟩

/-- Repeating the same site gives exactly its marginal for both labels. -/
theorem repeated_site {r s : ℝ} (C : Code (pair r s)) :
    joint C 0 false = joint C 0 true := by rw [joint_zero, joint_zero]

theorem saturation :
    ∃ (C : Code (pair 4 14)) (t : ℂ), Swapped C t ∧
      joint C 10 false = 0 ∧ joint C 10 true = C.profile 0 ∧ 0 < C.profile 0 := by
  have hr := TDCSG.Walls.StarModel.critical_lt_four
  obtain ⟨t, C, _, hC⟩ := exists_swapped (s := 14) hr (hr.trans (by norm_num)) (by norm_num)
  obtain ⟨h₀, h₁⟩ := joint_four_fourteen hC
  exact ⟨C, t, hC, h₀, h₁, hC.profile_zero_mem.1⟩

/-- Leakage occurs with distinct radii in every prescribed right neighborhood. -/
theorem close_radii {r ε : ℝ} (hr : criticalRadius 5 < r) (hε : 0 < ε) :
    ∃ s ∈ Set.Ioo r (r + ε), ∃ (C : Code (pair r s)) (t z : ℂ),
      Swapped C t ∧ z ≠ 0 ∧ ‖z‖ ≤ s - r ∧
        joint C z false < C.profile 0 ∧ joint C z true = C.profile 0 := by
  obtain ⟨s, hrs, hs⟩ := exists_between (lt_add_of_pos_right r hε)
  obtain ⟨t, C, _, hC⟩ := exists_swapped hr (hr.trans hrs) hrs.ne
  let z : ℂ := (↑(s - r) : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hrs).ne'
  have hnorm : ‖z‖ ≤ s - r := by
    rw [show z = (↑(s - r) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hrs.le)]
  exact ⟨s, ⟨hrs, hs⟩, C, t, z, hC, hz, hnorm, joint_small hC hrs hz hnorm⟩

/-- A large physical displacement excludes simultaneous occupation for both letters. -/
theorem outside_physical_span {r s : ℝ} {C : Code (pair r s)} {t z : ℂ}
    (h : Swapped C t) (hrs : r ≤ s) (hz : r + s + 2 < ‖z‖) (k : Bool) :
    joint C z k = 0 := by
  rw [joint_eq h hrs]
  have he : overlap r (pair r s k) z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hy⟩
    have hleft : ‖x‖ ≤ r + 1 := TDCSG.Walls.StarModel.norm_le_add_one hx
    have hright : ‖z - x‖ ≤ pair r s k + 1 := TDCSG.Walls.StarModel.norm_le_add_one hy
    have hpair : pair r s k ≤ s := by cases k <;> simp [pair, hrs]
    have hsum := norm_add_le x (z - x)
    rw [show x + (z - x) = z by ring] at hsum
    linarith
  simp [he]

/-- The second label can be outside any named internal crop even when the
copied occupation event prevents exact recovery. -/
theorem distant_copied_event {r s : ℝ} {C : Code (pair r s)} {t : ℂ}
    (h : Swapped C t) (hrs : r < s) (H : ℝ)
    {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))) :
    ∃ a : Label, weight a = 0 ∧ H < ‖internal a‖ ∧
      ¬ Restores (bit C.encoder (event (pair r s) (2 * proj a))) D := by
  obtain ⟨a, hweight, hfar, hzero, hpos⟩ := exists_distant_exclusion h hrs H
  exact ⟨a, hweight, hfar, not_restores (hzero.trans_lt hpos).ne D⟩

theorem copied_event_obstruction {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {C : Code (pair 4 5)} {t : ℂ} (h : Swapped C t)
    (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))) :
    ¬ Restores (bit C.encoder (event (pair 4 5) (2 * proj cosetOffset))) D := by
  rw [probe.2.1]
  exact not_restores_four_five h D

#print axioms joint_eq
#print axioms overlap_four_four
#print axioms closedBall_subset_four_five
#print axioms joint_small
#print axioms not_restores_four_five
#print axioms exists_distant_exclusion
#print axioms probe
#print axioms separate_and_joint
#print axioms repeated_site
#print axioms saturation
#print axioms close_radii
#print axioms outside_physical_span
#print axioms distant_copied_event
#print axioms copied_event_obstruction

end TDCSG.Physics.TwoSitesChecks
