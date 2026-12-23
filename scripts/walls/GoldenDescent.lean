/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.GoldenDescentGeometry
import TDCSG.Walls.GoldenDescentPenrose

open Filter Metric Set TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Supercritical TDCSG.Walls TDCSG.Walls.FiniteCut

#print axioms enlargedOrbitClosure_eq_of_mem
#print axioms exact_five_iff_descent
#print axioms exact_five_iff_uniform_descent
#print axioms exact_five_iff_seedThreshold_eq_iInf
#print axioms min_norm_mem_kite
#print axioms not_exact_five_iff_min_norm_quadrant
#print axioms finite_two_and_min_norm
#print axioms dist_enlargedOrbitClosure_gt_of_min_norm
#print axioms exists_unattained_seedThreshold_iInf
#print axioms pinGerm_descent_at_threshold
#print axioms pinGerm_local_unrestricted_endpoint
#print axioms pinGerm_penroseCropTransport_at_threshold

namespace TDCSG.Checks.GoldenDescent

theorem pin_neighborhood_threshold_between {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    criticalRadius 5 < seedThreshold 5 (PinGerm.y + h) ∧
      seedThreshold 5 (PinGerm.y + h) < 5 / 2 ∧ 5 / 2 < necklaceRadius 5 := by
  have hR : criticalRadius 5 ≤ 9 / 4 := by
    rw [criticalRadius_five, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  rw [PinGerm.seedThreshold_add hh]
  refine ⟨by linarith [(PinGerm.threshold_bounds hh).1],
    by linarith [(PinGerm.threshold_bounds hh).2], ?_⟩
  have hs : √(5 : ℝ) < 12 / 5 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (12 : ℝ) / 5) h 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hs' : 5 / 4 < √(4 - √5) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith only [hs])
  rw [necklaceRadius_five]
  linarith

theorem forty_site_strict_contact_and_closed_crops {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    let p := PinGerm.y + h
    let t := seedThreshold 5 p
    let a := zeta ^ 4 * h
    (strictOrbit 5 t p).ncard = 40 ∧ PenroseCropTransport t p a := by
  dsimp only
  obtain ⟨s, hs, ha, hc, hexact⟩ := pinGerm_penroseCropTransport_at_threshold hh
  exact ⟨by rw [PinGerm.seedThreshold_add hh]; exact PinGerm.strictOrbit_ncard hh, hc⟩

theorem pin_exact_penrose_cost :
    ∀ L : ℝ, ∀ᶠ k : ℕ in atTop, ∀ m P,
      P ∈ rhombTiles (penroseSide m) → (P ∩ closedBall 0 L).Nonempty →
      ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ P = gridRhomb z i j ∧
        ∀ q ∈ rhombVertices z i j,
          (disks 5).endpoint PinGerm.y (chordScale k * q) = ENNReal.ofReal PinGerm.R := by
  have hh : ‖(0 : ℂ)‖ ≤ 1 / 1000 := by norm_num
  obtain ⟨s, hs, ha, hc, hexact⟩ := pinGerm_penroseCropTransport_at_threshold hh
  have ht : seedThreshold 5 PinGerm.y = PinGerm.R := by
    simpa only [add_zero, PinGerm.norm_v] using PinGerm.seedThreshold_add hh
  simpa only [add_zero, mul_zero, zero_add, ht] using hexact

theorem penrose_crops_below_five_halves {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    ∃ s < 5 / 2, PenroseCropTransport s (PinGerm.y + h) (zeta ^ 4 * h) :=
  (pinGerm_zero_closure_and_penroseCropTransport hh).2 _ (pin_neighborhood_threshold_between hh).2.1

end TDCSG.Checks.GoldenDescent
