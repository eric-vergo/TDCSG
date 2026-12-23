/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.PenroseWindowTransport
import TDCSG.Walls.CutDescentAttainment
import TDCSG.Physics.Rhomb

open Filter Set TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Five
open TDCSG.Supercritical TDCSG.Walls TDCSG.Walls.FiniteCut
open scoped goldenRatio Real Topology

#print axioms FullLens.shrink
#print axioms FullLens.step
#print axioms infinite_orbit_of_three_lenses
#print axioms seedThreshold_add_le_of_three_lenses
#print axioms PenroseWindow.seedThreshold_add_le
#print axioms CyclotomicWindow.penroseWindow
#print axioms CyclotomicWindow.rescale
#print axioms CyclotomicWindow.seedThreshold_add_le
#print axioms cyclotomicWindow_of_infinite
#print axioms exists_cyclotomicWindow_lt
#print axioms isGLB_cyclotomicWindow
#print axioms isLeast_cyclotomicWindow
#print axioms sInf_penroseWindow_mem
#print axioms tendsto_sInf_penroseWindow
#print axioms eventually_penroseWindow_iff
#print axioms strict_penroseWindow_iff
#print axioms PenroseCropTransport.threshold_lt
#print axioms penroseCropTransport_self
#print axioms PenroseCropTransport.mem_orbit
#print axioms penroseCropTransport_iff
#print axioms strict_penroseCropTransport_iff
#print axioms exists_small_penroseCropTransport
#print axioms exists_penroseCropTransport_iff
#print axioms exists_anchor_iff
#print axioms exists_strict_penroseCropTransport_iff
#print axioms isGLB_penroseCropTransport
#print axioms penroseCropTransport_at_threshold_iff
#print axioms PenroseCropTransport.endpoint_eq
#print axioms PenroseCropTransport.corner_prices

namespace TDCSG.Checks.PenroseWindow

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

theorem zero_threshold : T 0 = R := by
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩
  exact ((infinite_orbit_iff_seedThreshold_le hn).mp five_critical_coexistence.1).antisymm
    ((isLeast_seedThreshold hn).2 (mem_range_self _))

theorem infinite_without_transport :
    (orbit 5 5 R R 0).Infinite ∧ ¬ ∃ a, PenroseCropTransport R 0 a :=
  ⟨five_critical_coexistence.1, fun h ↦ (lt_irrefl _) (exists_anchor_iff.mp h).1⟩

theorem finite_fans_without_lenses :
    let r := √(79 - 46 * φ)
    Rhomb.Fan r 1 0 1 [0, 2, 4, 6] ∧
      Rhomb.Patch r 1 0 (Rhomb.sectors [4, 5, 8, 1]) ∧
      (∀ j, Rhomb.matchesFan j [4, 5, 8, 1] = false) ∧
      ¬ PenroseWindow r 4 0 (chordScale 1) := by
  dsimp only
  obtain ⟨hm, hu⟩ := Rhomb.unmatched_patch le_rfl
  refine ⟨(Rhomb.orbit_fans le_rfl).1, hm, hu, fun hw ↦ ?_⟩
  have hb : R / 2 ≤ 4 := by
    rw [criticalRadius_five, div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  have h := hw.seedThreshold_add_le hb (chordScale_ne_zero _)
  rw [zero_threshold] at h
  have hr : √(79 - 46 * φ) < R := by rw [criticalRadius_five]; exact Rhomb.patch_radius_lt
  linarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg (chordScale 1))]

theorem collapsed_scale (r B : ℝ) (c : ℂ) : PenroseWindow r B c 0 := by
  intro i f
  exact ⟨[], by simp [globalWord], fun _ _ _ ↦ trivial⟩

theorem zero_window_bounds (k : ℕ) {B : ℝ} (hb : R / 2 ≤ B) :
    sInf {r | PenroseWindow r B 0 (chordScale k)} ∈
      Icc (R + (B - R / 2) * ‖chordScale k‖) (R + B * ‖chordScale k‖) := by
  simpa only [zero_threshold] using sInf_penroseWindow_mem 0 k hb

theorem fixed_disk_limit {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun k ↦ sInf {r | PenroseWindow r (ρ / ‖chordScale k‖) 0 (chordScale k)})
      atTop (𝓝 (R + ρ)) := by
  simpa only [zero_threshold] using tendsto_sInf_penroseWindow 0 hρ

theorem pin_contact :
    PenroseCropTransport (T PinGerm.y) PinGerm.y 0 ∧
      0 ∉ strictOrbit 5 (T PinGerm.y) PinGerm.y ∧
      (disks 5).endpoint PinGerm.y 0 = ENNReal.ofReal (T PinGerm.y) ∧
      ¬ PenroseCropTransport (T PinGerm.y) PinGerm.y PinGerm.y := by
  have hh : ‖(0 : ℂ)‖ ≤ 1 / 1000 := by norm_num
  have hc : PenroseCropTransport (T PinGerm.y) PinGerm.y 0 := by
    simpa only [add_zero, mul_zero] using
      (pinGerm_penroseCropTransport_at_threshold hh).choose_spec.2.2.1
  obtain ⟨hn, he⟩ := hc.endpoint_eq (mem_strictOrbit_self ..)
  exact ⟨hc, hn, he, fun h ↦ (lt_irrefl _) h.threshold_lt⟩

theorem strict_margin_required (x : ℂ) :
    ¬ ∃ a ∈ strictOrbit 5 (T x) x, PenroseCropTransport (T x) x a := by
  rintro ⟨a, ha, hc⟩
  exact (hc.endpoint_eq (mem_strictOrbit_self ..)).1 ha

theorem fixed_anchor_test {x a : ℂ} {r : ℝ} :
    PenroseCropTransport r x a ↔ (∃ w, globalWord 5 w x = a) ∧ T x ≤ r ∧ T a < r := by
  constructor
  · intro hc
    obtain ⟨_, ⟨w, rfl, -⟩, hw⟩ := (mem_orbit_iff_active (by decide)).mp hc.mem_orbit
    exact ⟨⟨w, hw⟩, (exists_anchor_iff.mp ⟨a, hc⟩).2, hc.threshold_lt⟩
  rintro ⟨⟨w, rfl⟩, hx, ha⟩
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩
  have hr := ((isLeast_seedThreshold hn).2 (mem_range_self _)).trans_lt ha
  exact penroseCropTransport_iff.mpr
    ⟨(active_of_infinite_orbits_five hr ⟨w, rfl⟩
      ((infinite_orbit_iff_seedThreshold_le hn).mpr hx)
      ((infinite_orbit_iff_seedThreshold_le hn).mpr ha.le)).mem_orbit, ha⟩

theorem fixed_anchor_price {x a : ℂ} (hw : ∃ w, globalWord 5 w x = a) :
    IsGLB {r : ℝ | PenroseCropTransport r x a} (max (T x) (T a)) := by
  refine ⟨fun r hr ↦ ?_, fun b hb ↦ le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_⟩
  · obtain ⟨-, hx, ha⟩ := fixed_anchor_test.mp hr
    exact max_le hx ha.le
  · exact hb (fixed_anchor_test.mpr ⟨hw, (max_lt_iff.mp ht).1.le, (max_lt_iff.mp ht).2⟩)

#print axioms zero_threshold
#print axioms infinite_without_transport
#print axioms finite_fans_without_lenses
#print axioms collapsed_scale
#print axioms zero_window_bounds
#print axioms fixed_disk_limit
#print axioms pin_contact
#print axioms strict_margin_required
#print axioms fixed_anchor_test
#print axioms fixed_anchor_price

end TDCSG.Checks.PenroseWindow
