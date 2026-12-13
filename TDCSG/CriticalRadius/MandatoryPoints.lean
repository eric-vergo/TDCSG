/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentDirection
import TDCSG.CriticalRadius.MandatoryHeights
import TDCSG.CriticalRadius.OrbitQuotient
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.WidthContacts
import TDCSG.Family.SegmentLine

/-!
# Boundary points shared by critical orbit closures

For a fixed direction and reference height, each critical infinite orbit whose
short shifts have the prescribed direction and whose height differs from the
reference by an algebraic number must approach one of finitely many points.
-/

public section

open Complex Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {x V W : ℂ} {h : ℝ}

private theorem exists_widthSupport_with_orbit_contacts
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hW : ‖W‖ = 1) (hWa : IsAlgebraic ℚ W)
    (hdir : ∃ δ > 0, ∀ v, FrameShift n (criticalRadius n) x v → ‖v‖ < δ →
      (v / W).im = 0)
    (hh : IsAlgebraic ℚ ((x / W).im - h)) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ), IsNormalizedWidthSupport (criticalRadius n) (-h) S q ∧
      ∀ u ∈ S, ∃ z d : ℂ, d ∈ ({leftCenter, rightCenter} : Set ℂ) ∧
        d + z ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) x) ∧
        (-z / W).im = u ∧ |(-z / W).re| = Real.sqrt (criticalRadius n ^ 2 - u ^ 2) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  obtain ⟨δ, hδ, hδdir⟩ := hdir
  have hfin := finite_switch_heights hδ hδdir hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  have hheight : IsAlgebraic ℚ (((a 0 - x) / W).im - -h) := by
    rw [hzero, sub_div, sub_im, ← sub_add_eq_sub_sub]
    exact (isAlgebraic_im ((isAlgebraic_of_mem_centers (hc 0)).mul hWa.inv)).sub hh
  obtain ⟨S, q, hS, hboundary⟩ := exists_normalized_width_support_of_parallel_slices
    hn hW ha hc hactive hstep hfin 0 hheight
  refine ⟨S, q, hS, fun u hu ↦ ?_⟩
  obtain ⟨z, d, hd⟩ := exists_boundarySliceContact_of_mem_boundarySliceHeights
    ha hc hactive hstep (hboundary u hu)
  refine ⟨z, d, hd.center, ?_, hd.height, (hd.halfWidth_eq hW).symm⟩
  simpa only [hzero, add_comm (c 0), sub_add_cancel] using hd.mem_closure_orbit

/-- At a transcendental critical radius, every infinite seed with the prescribed
short shift direction and reference height has an orbit closure meeting one
common finite set of boundary points. The direction may vary by a root of unity. -/
theorem exists_finite_inter_closure_orbit_of_shiftDirection
    (htr : Transcendental ℚ (criticalRadius n)) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (h : ℝ) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ x α : ℂ, α ^ n = 1 →
      (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite →
      HasShiftDirection n (criticalRadius n) x (α * V) →
      IsAlgebraic ℚ ((x / (α * V)).im - h) →
      (B ∩ closure (orbit n n (criticalRadius n) (criticalRadius n) x)).Nonempty := by
  by_cases hex : ∃ x α : ℂ, α ^ n = 1 ∧
      (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite ∧
      HasShiftDirection n (criticalRadius n) x (α * V) ∧ IsAlgebraic ℚ ((x / (α * V)).im - h)
  · obtain ⟨x, α, hα, hx, hdir, hh⟩ := hex
    have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
    have hR := zero_lt_one.trans (one_lt_of_infinite hx)
    have hnorm {β : ℂ} (hβ : β ^ n = 1) : ‖β * V‖ = 1 := by
      rw [norm_mul, norm_eq_one_of_pow_eq_one hβ hn, hV, one_mul]
    have halg {β : ℂ} (hβ : β ^ n = 1) : IsAlgebraic ℚ (β * V) :=
      (isAlgebraic_of_pow_eq_one hn hβ).mul hVa
    obtain ⟨S, q, hS, -⟩ := exists_widthSupport_with_orbit_contacts hx (hnorm hα) (halg hα)
      hdir.2 hh
    obtain ⟨u, hu⟩ := hS.nonempty
    let w := Real.sqrt (criticalRadius n ^ 2 - u ^ 2)
    let P := {β : ℂ | β ^ n = 1} ×ˢ ({leftCenter, rightCenter} : Set ℂ) ×ˢ ({w, -w} : Set ℝ)
    let contact (p : ℂ × ℂ × ℝ) : ℂ := p.2.1 - ((p.2.2 : ℂ) + (u : ℂ) * I) * (p.1 * V)
    have hP : P.Finite := (finite_setOf_pow_eq_one hn).prod
      (((finite_singleton rightCenter).insert leftCenter).prod ((finite_singleton (-w)).insert w))
    refine ⟨contact '' P, hP.image _, fun y β hβ hy hyDir hyh ↦ ?_⟩
    obtain ⟨T, b, hT, hcontact⟩ := exists_widthSupport_with_orbit_contacts hy
      (hnorm hβ) (halg hβ) hyDir.2 hyh
    have huT : u ∈ T := (hS.unique hT hR htr).1 ▸ hu
    obtain ⟨z, d, hd, hz, hzim, hzre⟩ := hcontact u huT
    have hmem : (-z / (β * V)).re ∈ ({w, -w} : Set ℝ) := by
      rw [mem_insert_iff, mem_singleton_iff]
      exact (abs_eq (Real.sqrt_nonneg _)).1 hzre
    refine ⟨d + z, ⟨(β, d, (-z / (β * V)).re), ⟨hβ, hd, hmem⟩, ?_⟩, hz⟩
    have hcoord : ((-z / (β * V)).re : ℂ) + (u : ℂ) * I = -z / (β * V) := by
      rw [← hzim]
      exact re_add_im _
    have hne := norm_ne_zero_iff.mp ((hnorm hβ).trans_ne one_ne_zero)
    change d - (_ + (u : ℂ) * I) * (β * V) = d + z
    rw [hcoord, div_mul_cancel₀ _ hne, sub_neg_eq_add]
  · exact ⟨∅, finite_empty, fun x α hα hx hdir hh ↦ (hex ⟨x, α, hα, hx, hdir, hh⟩).elim⟩

end TDCSG.CriticalRadius

end
