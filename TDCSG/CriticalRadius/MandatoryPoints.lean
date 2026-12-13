/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentDirection
import TDCSG.CriticalRadius.MandatoryHeights
import TDCSG.CriticalRadius.OrbitQuotient
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.WidthContacts
import TDCSG.Family.SegmentLine

/-!
# Boundary points shared by critical orbit closures

For a fixed direction and reference height, each critical infinite orbit whose
short shifts have the prescribed direction and whose height differs from the
reference by an algebraic number must approach one of finitely many points.
At a transcendental critical radius four full orbits suffice to supply all
these contacts, independently of the order.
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
        ‖z‖ = criticalRadius n ∧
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
  refine ⟨z, d, hd.center, hd.norm, ?_, hd.height, (hd.halfWidth_eq hW).symm⟩
  simpa only [hzero, add_comm (c 0), sub_add_cancel] using hd.mem_closure_orbit

private theorem orbit_eq_of_rotation {r : ℝ} {d z β : ℂ} (hn : n ≠ 0)
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (hz : ‖z‖ = r) (hβ : β ^ n = 1) :
    orbit n n r r (d + z) = orbit n n r r (d + β * z) := by
  let := NeZero.mk hn
  obtain ⟨k, -, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hβ
  have hmem : d + z ∈ Metric.closedBall d r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hz]
  apply Eq.symm
  apply orbit_eq_of_mem
  convert (reachableFrame_rotation_pow (n := n) hd hmem k).eval_mem_orbit using 1
  dsimp only
  ring

/-- Four orbits supply a common finite set of contacts for a fixed direction and
height class. The two choices are the disk center and the sign of the real
coordinate on a common slice. Rotating the frame leaves the orbit unchanged. -/
theorem exists_four_orbits_of_shiftDirection
    (htr : Transcendental ℚ (criticalRadius n)) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (h : ℝ) :
    ∃ B : Set ℂ, B.Finite ∧ ∃ c : Bool × Bool → ℂ, ∀ x α : ℂ, α ^ n = 1 →
      (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite →
      HasShiftDirection n (criticalRadius n) x (α * V) →
      IsAlgebraic ℚ ((x / (α * V)).im - h) →
      ∃ b ∈ B ∩ closure (orbit n n (criticalRadius n) (criticalRadius n) x),
        ∃ i, orbit n n (criticalRadius n) (criticalRadius n) b =
          orbit n n (criticalRadius n) (criticalRadius n) (c i) := by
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
    let c (i : Bool × Bool) := contact (1, if i.1 then leftCenter else rightCenter,
      if i.2 then w else -w)
    refine ⟨contact '' P, hP.image _, c, fun y β hβ hy hyDir hyh ↦ ?_⟩
    obtain ⟨T, b, hT, hcontact⟩ := exists_widthSupport_with_orbit_contacts hy
      (hnorm hβ) (halg hβ) hyDir.2 hyh
    have huT : u ∈ T := (hS.unique hT hR htr).1 ▸ hu
    obtain ⟨z, d, hd, hnormz, hz, hzim, hzre⟩ := hcontact u huT
    have hmem : (-z / (β * V)).re ∈ ({w, -w} : Set ℝ) := by
      rw [mem_insert_iff, mem_singleton_iff]
      exact (abs_eq (Real.sqrt_nonneg _)).1 hzre
    have hcoord : ((-z / (β * V)).re : ℂ) + (u : ℂ) * I = -z / (β * V) := by
      rw [← hzim]
      exact re_add_im _
    have hne := norm_ne_zero_iff.mp ((hnorm hβ).trans_ne one_ne_zero)
    have he : contact (β, d, (-z / (β * V)).re) = d + z := by
      change d - (_ + (u : ℂ) * I) * (β * V) = d + z
      rw [hcoord, div_mul_cancel₀ _ hne, sub_neg_eq_add]
    refine ⟨d + z, ⟨⟨(β, d, (-z / (β * V)).re), ⟨hβ, hd, hmem⟩, he⟩, hz⟩, ?_⟩
    have hrot : d + β⁻¹ * z = contact (1, d, (-z / (β * V)).re) := by
      change d + β⁻¹ * z = d - (_ + (u : ℂ) * I) * (1 * V)
      rw [hcoord, one_mul, div_mul_eq_div_div, div_mul_cancel₀ _
        (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)), neg_div, sub_neg_eq_add, div_eq_inv_mul]
    rw [orbit_eq_of_rotation hn hd hnormz (β := β⁻¹) (by rw [inv_pow, hβ, inv_one]), hrot]
    rcases hd with rfl | rfl <;> rcases hmem with hmem | hmem <;>
      rw [show (-z / (β * V)).re = _ from hmem]
    · exact ⟨(true, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(false, false), rfl⟩
  · exact ⟨∅, finite_empty, fun _ ↦ 0, fun x α hα hx hdir hh ↦ (hex ⟨x, α, hα, hx, hdir, hh⟩).elim⟩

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
  obtain ⟨B, hB, c, hhit⟩ := exists_four_orbits_of_shiftDirection htr hV hVa h
  refine ⟨B, hB, fun x α hα hx hdir hh ↦ ?_⟩
  obtain ⟨b, hb, -⟩ := hhit x α hα hx hdir hh
  exact ⟨b, hb⟩

end TDCSG.CriticalRadius

end
