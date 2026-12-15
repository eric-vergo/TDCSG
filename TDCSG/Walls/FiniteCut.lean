/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutTen
public import TDCSG.Walls.FiniteCutZero
public import TDCSG.Walls.PinGerm
import TDCSG.CriticalRadius.SplitExamples

/-!
# Finite barriers for endpoint prices

The fivefold critical split and the moving pin separate three questions. Can
a word attain its price? Can a finite barrier match it? Does the choice of
which endpoint to fence change the supremum?
-/

public section

open Set TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Supercritical
open scoped ENNReal goldenRatio

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5

private theorem five_nonempty : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

/-- A sharp path between two boundary sites. The correct supremum is approached
by finite barriers, but neither orientation admits one at the price. -/
theorem critical_split :
    ∃ x ∈ diskBoundary R, ∃ y ∈ diskBoundary R,
      (disks 5).endpoint x y = ENNReal.ofReal R ∧
      (∃ w, (disks 5).run w x = y ∧ (disks 5).price w x = R) ∧
      (⨆ s : ℝ, ⨆ _ : Fence 5 s x y ∨ Fence 5 s y x, ENNReal.ofReal s) = ENNReal.ofReal R ∧
      ∀ s : ℝ, 0 < s → (Fence 5 s x y ∨ Fence 5 s y x ↔ s < R) := by
  obtain ⟨x, hx, y, ⟨hy, hy'⟩, hi, hj, hd⟩ := exists_disjoint_infinite_strictOrbits_five
  have hr := zero_lt_one.trans_le (one_le_criticalRadius five_nonempty)
  have he := endpoint_eq_of_mem (by decide) hr hy fun h ↦
    disjoint_left.mp hd h (mem_strictOrbit_self _ _ _)
  have ht : R ≤ seedThreshold 5 x := (isLeast_seedThreshold five_nonempty).2 (mem_range_self x)
  refine ⟨x, hx, y, hy', he, (mem_orbit_iff_attained (by decide) hr.le he).mp hy, ?_, ?_⟩
  · rw [iSup_either five_nonempty, he, min_eq_left]
    exact ENNReal.ofReal_le_ofReal (ht.trans (le_max_left _ _))
  · intro s hs
    constructor
    · intro h
      by_contra! hle
      have h' := h.imp (fun hx ↦ hx.mono hle) (fun hy ↦ hy.mono hle)
      exact ((either_at_endpoint_iff (by decide) hr he).mp h').elim hi hj
    · intro hlt
      exact .inl (fence_of_lt_seedThreshold five_nonempty hs (hlt.trans_le ht)
        ((ENNReal.ofReal_le_ofReal hlt.le).trans_eq he.symm))

/-- The moving pin has an exact minimum of forty sites even if the cheaper
orientation may be chosen. The near-zero side alone has a strictly smaller value. -/
theorem pin_budget {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    let z := Five.zeta ^ 4 * h
    let p := PinGerm.y + h
    let r := ‖PinGerm.v + h‖
    (disks 5).endpoint z p = ENNReal.ofReal r ∧
    (⨆ s : ℝ, ⨆ _ : Fence 5 s z p, ENNReal.ofReal s) ≤ ENNReal.ofReal (R + ‖h‖) ∧
    R + ‖h‖ < r ∧ ¬ Fence 5 r z p ∧
    (∀ N, Within 5 r p z N ↔ 40 ≤ N) := by
  have hb : R ≤ 9 / 4 := by
    rw [criticalRadius_five, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩
  have hr : 0 < ‖PinGerm.v + h‖ := by linarith [(PinGerm.threshold_bounds hh).1]
  have he := endpoint_eq_of_threshold (by decide) hr (PinGerm.mem_orbit_iff hh)
  have ht := (infinite_orbit_iff_seedThreshold_le five_nonempty).mp
    (infinite_orbit_add_dist five_critical_coexistence.1 (Five.zeta ^ 4 * h))
  rw [dist_zero_left, norm_mul, norm_pow, Five.norm_zeta, one_pow, one_mul] at ht
  have hlt : R + ‖h‖ < ‖PinGerm.v + h‖ := by linarith [(PinGerm.threshold_bounds hh).1]
  refine ⟨he, ?_, hlt, fun hf ↦ hlt.not_ge ((hf.le_seedThreshold five_nonempty).trans ht), ?_⟩
  · rw [iSup_fence five_nonempty]
    exact min_le_of_right_le (ENNReal.ofReal_le_ofReal ht)
  · intro N
    have he' := ((disks 5).endpoint_comm _ _).trans he
    rw [within_iff (by decide) hr, fence_at_endpoint_iff (by decide) hr he',
      and_iff_right (PinGerm.strictOrbit_finite hh), PinGerm.strictOrbit_ncard hh]

end TDCSG.Walls.FiniteCut
