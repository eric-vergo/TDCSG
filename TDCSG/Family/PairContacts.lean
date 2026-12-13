/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameReturnTube
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.CriticalRadius.PairWidths
import TDCSG.CriticalRadius.SevenTipOrbit
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.SegmentLine

/-!
# Two circles through a point of a single orbit closure

Suppose an infinite critical seed has no independent small shifts at some radius at least
the critical radius. At any point of that orbit closure, two distinct algebraic centres at
critical distance must subtend an obtuse angle, unless the critical radius is algebraic.
In particular, an intersection of the two physical boundary circles suffices for
algebraicity when the critical radius is at least the square root of two.
At order seven, `Seven.add_dist_common_boundary_gt_of_mem_closure_orbit` excludes such
an intersection in every infinite orbit closure at radii up to `1.71`.
-/

public section

open Complex Set TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Family

variable {n : ℕ} {s : ℝ} {x y A B : ℂ}

/-- At a transcendental critical radius, one algebraic direction at an orbit limit
puts any two distinct algebraic centres at critical distance in opposite open quadrants. -/
theorem opposite_signs_of_boundary_pair_mem_closure_orbit
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hs : criticalRadius n ≤ s) (hb : ¬ HasSmallFrameBasis n s x)
    (hy : y ∈ closure (orbit n n s s x)) (hr : Transcendental ℚ (criticalRadius n)) :
    ∃ W : ℂ, ‖W‖ = 1 ∧ IsAlgebraic ℚ W ∧
      ∀ A B : ℂ, IsAlgebraic ℚ A → IsAlgebraic ℚ B → A ≠ B →
        dist y A = criticalRadius n → dist y B = criticalRadius n →
        ((A - y) / W).im * ((B - y) / W).im < 0 ∧
        ((A - y) / W).re * ((B - y) / W).re < 0 ∧ 2 * criticalRadius n ^ 2 < dist A B ^ 2 := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  have hx' := hx.mono (orbit_mono n n hs hs x)
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hx' hb
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  have hdir' (v : ℂ) (hv : FrameShift n (criticalRadius n) x v) := hdir v (hv.mono hs)
  have hfin := finite_switch_heights hδ hdir' hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV ha hc hstep hfin
  obtain ⟨P, hP, hcover⟩ := exists_frame_lines_of_direction hx' hV hδ hdir
  obtain ⟨f, hf, t, he⟩ := hcover y hy
  have hframe : ReachableFrame n s x f := hP hf
  have hα := hframe.pow_fst_eq_one hn
  have hnorm := norm_eq_one_of_pow_eq_one hα hn
  have hα₀ := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let W := f.1 * V
  have hW : ‖W‖ = 1 := by rw [show W = f.1 * V from rfl, norm_mul, hnorm, hV, one_mul]
  have hWa : IsAlgebraic ℚ W := (isAlgebraic_of_pow_eq_one hn hα).mul hVa
  -- Translating along the frame line changes only the real coordinate.
  have hproj : ((y - f.2) / W).im = (x / V).im := by
    rw [he, add_sub_cancel_right, show W = f.1 * V from rfl, div_mul_eq_div_div,
      mul_div_cancel_left₀ _ hα₀, add_div, mul_div_cancel_right₀ _ hV₀, add_im, ofReal_im,
      add_zero]
  let u (A : ℂ) := (A - y) / W
  have hsq (A : ℂ) : (u A).re ^ 2 + (u A).im ^ 2 = dist y A ^ 2 := by
    rw [pow_two, pow_two, ← normSq_apply, ← Complex.sq_norm, dist_comm, dist_eq_norm]
    simp only [u, norm_div, hW, div_one]
  refine ⟨W, hW, hWa, fun A B hA hB hne hya hyb ↦ ?_⟩
  have hdiff : IsAlgebraic ℚ ((u A).im - ((a 0 - x) / V).im) := by
    have hA' := isAlgebraic_im ((hA.sub (hframe.isAlgebraic_snd hn)).mul hWa.inv)
    have hc' := isAlgebraic_im ((isAlgebraic_of_mem_centers (hc 0)).mul hVa.inv)
    have hsub : u A = (A - f.2) / W - (y - f.2) / W := by
      rw [← sub_div, sub_sub_sub_cancel_right]
    rw [hsub, sub_im, hproj, hzero, sub_div (c 0) x, sub_im, sub_sub_sub_cancel_right,
      div_eq_mul_inv, div_eq_mul_inv]
    exact hA'.sub hc'
  have hdiff' : u B - u A = (B - A) / W := by
    simp only [u, ← sub_div, sub_sub_sub_cancel_right]
  have halg : IsAlgebraic ℚ (u B - u A) := by
    rw [hdiff', div_eq_mul_inv]
    exact (hB.sub hA).mul hWa.inv
  have hne' : ((u A).re, (u A).im) ≠ ((u B).re, (u B).im) := by
    intro heq
    have h : u A = u B := Complex.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    have hW₀ := norm_ne_zero_iff.mp (hW.trans_ne one_ne_zero)
    apply hne
    simpa only [u, div_mul_cancel₀ _ hW₀, sub_left_inj] using congrArg (· * W) h
  obtain ⟨him, hre, hdist⟩ := opposite_signs_of_boundary_pair_of_parallel_slices
      hn hV ha hc hactive hstep hfin hr 0 hdiff (by rw [← sub_im]; exact isAlgebraic_im halg)
      (by rw [← sub_re]; exact isAlgebraic_re halg) ((hsq A).trans (congrArg (· ^ 2) hya))
      ((hsq B).trans (congrArg (· ^ 2) hyb)) hne'
  rw [← sub_re, ← sub_im, pow_two ((u B - u A).re), pow_two ((u B - u A).im),
    ← normSq_apply, ← Complex.sq_norm, hdiff', norm_div, hW, div_one, ← dist_eq_norm,
    dist_comm B A] at hdist
  exact ⟨him, hre, hdist⟩

/-- Two sufficiently close algebraic centres at critical distance from one orbit limit
force algebraicity if the seed has no independent small shifts at that radius. -/
theorem isAlgebraic_criticalRadius_of_close_boundary_pair_mem_closure_orbit
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hs : criticalRadius n ≤ s) (hb : ¬ HasSmallFrameBasis n s x)
    (hy : y ∈ closure (orbit n n s s x))
    (hA : IsAlgebraic ℚ A) (hB : IsAlgebraic ℚ B) (hne : A ≠ B)
    (hya : dist y A = criticalRadius n) (hyb : dist y B = criticalRadius n)
    (hdist : dist A B ^ 2 ≤ 2 * criticalRadius n ^ 2) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  obtain ⟨_, -, -, hpair⟩ := opposite_signs_of_boundary_pair_mem_closure_orbit
    hx hs hb hy hr
  exact hdist.not_gt (hpair A B hA hB hne hya hyb).2.2

/-- If the critical radius is at least the square root of two, a common boundary point
of the two disks in one such orbit closure forces algebraicity. -/
theorem isAlgebraic_criticalRadius_of_common_boundary_mem_closure_orbit
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hs : criticalRadius n ≤ s) (hb : ¬ HasSmallFrameBasis n s x)
    (hy : y ∈ closure (orbit n n s s x)) (hr : √2 ≤ criticalRadius n)
    (hl : dist y leftCenter = criticalRadius n) (hri : dist y rightCenter = criticalRadius n) :
    IsAlgebraic ℚ (criticalRadius n) := by
  refine isAlgebraic_criticalRadius_of_close_boundary_pair_mem_closure_orbit
    hx hs hb hy
    (isAlgebraic_of_mem_centers (by simp)) (isAlgebraic_of_mem_centers (by simp))
    (by norm_num [leftCenter, rightCenter]) hl hri ?_
  have hcenters : dist leftCenter rightCenter = 2 := by
    rw [leftCenter, rightCenter, dist_eq_norm]
    norm_num
  rw [hcenters]
  linarith only [(Real.sqrt_le_iff.mp hr).2]

/-- At order seven a common boundary point in one such orbit closure forces
algebraicity. Such a limit can occur only at an enlarged radius `s > 1.71`. -/
theorem isAlgebraic_criticalRadius_seven_of_common_boundary_mem_closure_orbit
    (hx : (orbit 7 7 (criticalRadius 7) (criticalRadius 7) x).Infinite)
    (hs : criticalRadius 7 ≤ s) (hb : ¬ HasSmallFrameBasis 7 s x)
    (hy : y ∈ closure (orbit 7 7 s s x))
    (hl : dist y leftCenter = criticalRadius 7) (hri : dist y rightCenter = criticalRadius 7) :
    IsAlgebraic ℚ (criticalRadius 7) := by
  have hr : √2 ≤ criticalRadius 7 := Real.sqrt_le_iff.mpr
    ⟨dist_nonneg.trans hl.le, (by norm_num : (2 : ℝ) ≤ 2.5).trans Seven.sq_criticalRadius_lower.le⟩
  exact isAlgebraic_criticalRadius_of_common_boundary_mem_closure_orbit hx hs hb hy hr hl hri

end TDCSG.Family
