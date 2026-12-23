/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Walls.PinGerm
import TDCSG.Continuation.RadiusEndpoint

/-! # Replay the fivefold threshold at the prescribed vertex and nearby seeds -/

open TDCSG TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.CriticalRadius
open TDCSG.Walls.PinGerm Metric Set
open TDCSG.Physics.HiddenLocation.Crop (origin)
open scoped goldenRatio

-- Check the prescribed predicate and both chart radii independently of enumeration.
example : target ⟨-3, 6, 8, 4⟩ ∧ inDisk 22 origin pin ∧ ¬inDisk 13 origin pin := pin_annulus

example : targetPoint pin = ⟨-55, -2, -32, -36⟩ := by decide +kernel

/-- The pin lies strictly inside the first annular band in the magnified chart. -/
theorem PinGermChecks.pin_norm :
    ‖pin.embed‖ ^ 2 = 63 + 74 * φ ∧ 13 < ‖pin.embed‖ ∧ ‖pin.embed‖ < 16 := by
  have he : pin.mul pin.conj = ⟨63, 0, -74, -74⟩ := by decide
  have h := Cyc.norm_embed_sq (v := pin) (by rw [he]) (by rw [he])
  rw [he] at h
  change ‖pin.embed‖ ^ 2 = ((63 : ℤ) : ℝ) - (-74 : ℤ) * φ at h
  have hl := nonneg_of_nonnegCheck (a := -3) (b := 2) (by decide)
  push_cast at h hl
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 13) (norm_nonneg _),
    ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)]
  exact ⟨by linarith, by linarith, by linarith [Real.goldenRatio_lt_two]⟩

-- Executable cross-check with the full crop generator.
#guard (targetCrop 22).contains pin

example : y ∉ orbit 5 5 (√(3 + φ + 1 / 100)) (√(3 + φ + 1 / 100)) 0 := by
  rw [y, physical_targetPoint]
  exact pin_notMem_training_orbit

example : y ∈ orbit 5 5 R R 0 ∧ y ∉ strictOrbit 5 R 0 := by
  rw [y, pin_mem_orbit_iff, pin_mem_strictOrbit_iff]
  exact ⟨le_rfl, lt_irrefl _⟩

example : escapeWord.length = 103 ∧ applyWord 5 R escapeWord y = 0 := by
  refine ⟨escapeWord_length, ?_⟩
  simpa only [norm_v, add_zero, mul_zero] using
    applyWord_escapeWord (h := 0) (by norm_num) le_rfl

example : seedThreshold 5 y = √(14753 - 9114 * φ) := by
  simpa only [add_zero, norm_v, R] using seedThreshold_add (h := 0) (by norm_num)

example : (strictOrbit 5 R y).ncard = 40 ∧ (orbit 5 5 R R y).Infinite := by
  have hh : ‖(0 : ℂ)‖ ≤ 1 / 1000 := by norm_num
  simpa only [add_zero, norm_v] using And.intro (strictOrbit_ncard hh)
    ((infinite_orbit_iff hh _).mpr le_rfl)

-- The rim contact is unique at the edge of the closed neighborhood too.
example (h : ℂ) (hh : ‖h‖ = 1 / 1000) :
    strictOrbit 5 ‖v + h‖ (y + h) ∩ diskBoundary ‖v + h‖ = {gate + zeta * h} := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    obtain ⟨c, hc, he⟩ := mem_diskBoundary_iff.mp hb
    exact ((strictOrbit_contact_iff hh.le).mp ⟨hz, hc, mem_sphere.mp he⟩).1
  · rintro rfl
    obtain ⟨hz, hc, he⟩ :=
      (strictOrbit_contact_iff (z := gate + zeta * h) (c := leftCenter) hh.le).mpr ⟨rfl, rfl⟩
    exact ⟨hz, mem_diskBoundary_iff.mpr ⟨leftCenter, hc, mem_sphere.mpr he⟩⟩

example : ∃ z ∈ closedBall y (1 / 1000), seedThreshold 5 z = R + 1 / 1000 := by
  change R + 1 / 1000 ∈ seedThreshold 5 '' closedBall y (1 / 1000)
  rw [image_seedThreshold, mem_Icc]
  exact ⟨by linarith, le_rfl⟩

open TDCSG.Continuation in
/-- The infimum of the costs of all words between the moving endpoints. -/
theorem PinGermChecks.endpoint {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    (disks 5).endpoint (zeta ^ 4 * h) (y + h) = ENNReal.ofReal ‖v + h‖ := by
  have hp : 0 < ‖v + h‖ := by linarith [(threshold_bounds hh).1]
  have hlt (r : ℝ) (hr : 0 < r) :
      (disks 5).endpoint (zeta ^ 4 * h) (y + h) < ENNReal.ofReal r ↔ ‖v + h‖ < r := by
    rw [← mem_strictOrbit_iff_endpoint_lt (by decide) hr,
      TDCSG.Walls.PinGerm.mem_strictOrbit_iff hh]
  apply le_antisymm
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨r, _, ht, hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
    have hr := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hp).trans ht)
    exact ((hlt r hr).mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp ht)).trans hu
  · exact le_of_not_gt fun ht ↦ (lt_irrefl _) ((hlt _ hp).mp ht)

#print axioms PinGermChecks.pin_norm
#print axioms PinGermChecks.endpoint
#print axioms physical_targetPoint
#print axioms pin_annulus
#print axioms norm_v
#print axioms R_bounds
#print axioms threshold_bounds
#print axioms dist_gate
#print axioms strictOrbit_finite
#print axioms strictOrbit_ncard
#print axioms norm_ge_of_mem_strictOrbit
#print axioms strictOrbit_contact_iff
#print axioms escapeWord_length
#print axioms applyWord_escapeWord
#print axioms TDCSG.Walls.PinGerm.mem_orbit_iff
#print axioms TDCSG.Walls.PinGerm.mem_strictOrbit_iff
#print axioms pin_mem_orbit_iff
#print axioms pin_mem_strictOrbit_iff
#print axioms pin_notMem_training_orbit
#print axioms infinite_orbit_iff
#print axioms infinite_strictOrbit_iff
#print axioms seedThreshold_add
#print axioms seedThreshold_gate
#print axioms seedThreshold_eq_dist
#print axioms level_eq_sphere
#print axioms image_seedThreshold
