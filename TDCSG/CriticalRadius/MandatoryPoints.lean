/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentDirection
import TDCSG.CriticalRadius.MandatoryHeights
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.WidthContacts
import TDCSG.Family.SegmentLine

/-!
# Boundary points shared by critical orbit closures

For a fixed direction and reference height, each critical infinite orbit whose
short shifts have the prescribed direction and whose height differs from the
reference by an algebraic number must approach one of finitely many points.
At a transcendental critical radius four points suffice, independently of
the order. Each point can be approached from its own closed disk.
-/

public section

open Complex Metric Set TDCSG.Family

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
        d + z ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) x ∩
          closedBall d (criticalRadius n)) ∧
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
  -- Keep the disk label while taking the limit of the active switch states.
  let r := criticalRadius n
  let S (e : ℂ) := orbit n n r r x ∩ closedBall e r
  have hfin : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  have hlim : (d + z, d) ∈ closure (⋃ e ∈ ({leftCenter, rightCenter} : Set ℂ),
      S e ×ˢ ({e} : Set ℂ)) := by
    have hm : MapsTo (fun p : ℂ × ℂ ↦ (p.2 + p.1, p.2))
        ((fun i ↦ (x - a i, c i)) '' {i | 0 ≤ i ∧ ((a i - x) / W).im = u})
        (⋃ e ∈ ({leftCenter, rightCenter} : Set ℂ), S e ×ˢ ({e} : Set ℂ)) := by
      rintro _ ⟨i, -, rfl⟩
      refine mem_iUnion₂.mpr ⟨c i, hc i, ⟨?_, ?_⟩, rfl⟩
      · convert (reachableFrame_of_normalized_switch_walk
          hn hzero hc hactive hstep i).eval_mem_orbit using 1
        dsimp only
        ring
      · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hactive i
    exact hm.closure (by fun_prop) (hd.tail 0)
  rw [hfin.closure_biUnion] at hlim
  obtain ⟨e, -, he⟩ := mem_iUnion₂.mp hlim
  rw [closure_prod_eq, closure_singleton] at he
  obtain rfl : d = e := mem_singleton_iff.mp he.2
  exact he.1

private theorem rotation_mem_closure_orbit_inter_closedBall {r : ℝ} {d z β : ℂ}
    (hn : n ≠ 0) (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (hβ : β ^ n = 1)
    (hz : d + z ∈ closure (orbit n n r r x ∩ closedBall d r)) :
    d + β * z ∈ closure (orbit n n r r x ∩ closedBall d r) := by
  let := NeZero.mk hn
  let S := orbit n n r r x ∩ closedBall d r
  have hm : MapsTo (fun y ↦ d + β * (y - d)) S S := by
    rintro y ⟨hy, hball⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hβ
      rw [← orbit_eq_of_mem hy]
      convert (reachableFrame_rotation_pow (n := n) hd hball k).eval_mem_orbit using 1
      dsimp only
      ring
    · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        norm_eq_one_of_pow_eq_one hβ hn, one_mul] using hball
  simpa only [add_sub_cancel_left] using hm.closure (by fun_prop) hz

/-- Each seed of the class approaches one of four points from its own closed disk.
The choices are the disk center and the sign of the real coordinate on a fixed
slice. Rotating active switch states removes the frame factor. -/
theorem exists_four_contacts_of_shiftDirection
    (htr : Transcendental ℚ (criticalRadius n)) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (h : ℝ) :
    ∃ c d : Bool × Bool → ℂ, ∀ x α : ℂ, α ^ n = 1 →
      (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite →
      HasShiftDirection n (criticalRadius n) x (α * V) →
      IsAlgebraic ℚ ((x / (α * V)).im - h) →
      ∃ i, d i ∈ ({leftCenter, rightCenter} : Set ℂ) ∧ dist (c i) (d i) = criticalRadius n ∧
        c i ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) x ∩
          closedBall (d i) (criticalRadius n)) := by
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
    let D (i : Bool × Bool) := if i.1 then leftCenter else rightCenter
    let c (i : Bool × Bool) : ℂ := D i - (((if i.2 then w else -w : ℝ) : ℂ) + (u : ℂ) * I) * V
    refine ⟨c, D, fun y β hβ hy hyDir hyh ↦ ?_⟩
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
    let t := (-z / (β * V)).re
    obtain ⟨i, hD, ht⟩ : ∃ i, D i = d ∧ (if i.2 then w else -w) = t := by
      rcases hd with rfl | rfl <;> rcases hmem with hmem | hmem
      · exact ⟨(true, true), rfl, hmem.symm⟩
      · exact ⟨(true, false), rfl, (mem_singleton_iff.mp hmem).symm⟩
      · exact ⟨(false, true), rfl, hmem.symm⟩
      · exact ⟨(false, false), rfl, (mem_singleton_iff.mp hmem).symm⟩
    have hrot : c i = d + β⁻¹ * z := by
      unfold c
      rw [hD, ht, show (t : ℂ) + (u : ℂ) * I = _ from hcoord,
        div_mul_eq_div_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)),
        neg_div, sub_neg_eq_add, div_eq_inv_mul]
    refine ⟨i, ?_⟩
    rw [hD, hrot]
    refine ⟨hd, ?_, rotation_mem_closure_orbit_inter_closedBall hn hd
      (by rw [inv_pow, hβ, inv_one]) hz⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_inv,
      norm_eq_one_of_pow_eq_one hβ hn, inv_one, one_mul, hnormz]
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun x α hα hx hdir hh ↦
      (hex ⟨x, α, hα, hx, hdir, hh⟩).elim⟩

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
  obtain ⟨c, d, hhit⟩ := exists_four_contacts_of_shiftDirection htr hV hVa h
  refine ⟨range c, finite_range c, fun x α hα hx hdir hh ↦ ?_⟩
  obtain ⟨i, -, -, hi⟩ := hhit x α hα hx hdir hh
  exact ⟨c i, mem_range_self i, closure_mono inter_subset_left hi⟩

end TDCSG.CriticalRadius

end
