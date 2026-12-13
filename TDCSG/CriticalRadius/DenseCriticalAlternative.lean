/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseTripleWalk
public import TDCSG.CriticalRadius.SwitchDiskReduction
public import TDCSG.CriticalRadius.UniformCosetWalk
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.FrameReturn

/-!
# Dense coset walks just above the critical radius

If the critical radius is transcendental, dense coset walks at every larger radius yield
an infinite critical seed with arbitrarily small independent frame shifts. The converse
holds whenever the degree of the rotation field is not divisible by four.
-/

@[expose] public section

open Complex Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ}

/-- At a transcendental critical radius, a dense coset walk at every larger radius
forces independent small shifts at an infinite critical seed. -/
theorem exists_hasSmallFrameBasis_of_forall_gt_hasDenseCosetWalk
    (htr : Transcendental ℚ (criticalRadius n))
    (h : ∀ s > criticalRadius n, HasDenseCosetWalk n s) :
    ∃ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      HasSmallFrameBasis n (criticalRadius n) p := by
  obtain ⟨p, c, H, k, hdense, hproper, hp, hc, hray⟩ := forall_gt_hasDenseCosetWalk_iff.mp h
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  refine (exists_diskDenseSwitchWalk_iff_exists_hasSmallFrameBasis htr).mp ⟨p, c, hp, hc, ?_⟩
  exact (forall_gt_hasDiskDenseSwitchWalk_iff_forall_gt_hasSmallFrameBasis hn c.2 hc).mpr
    fun s hs ↦ (hray s hs).hasSmallFrameBasis hdense hproper

/-- If four does not divide the degree, one infinite seed with independent small shifts
gives dense coset walks at every larger radius. -/
theorem forall_gt_hasDenseCosetWalk_of_hasSmallFrameBasis {r : ℝ} {p : ℂ}
    (hφ : ¬ 4 ∣ n.totient) (hp : (orbit n n r r p).Infinite) (hb : HasSmallFrameBasis n r p) :
    ∀ s > r, HasDenseCosetWalk n s := by
  have hn : 3 ≤ n := by
    have h := infiniteRadii_nonempty_iff.mp ⟨r, infinite_GG_of_infinite_orbit hp⟩
    omega
  obtain ⟨H, k, hdense, hproper, -, hray⟩ :=
    (forall_gt_hasSmallFrameBasis_iff_exists_dense_coset_switch_ray hn hφ).mp
      (fun _ hs ↦ hb.mono hs.le)
  obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit hp
  exact fun s hs ↦ (hray s hs c (hc.trans hs.le)).hasDenseCosetWalk hdense hproper

/-- For degree not divisible by four and transcendental critical radius, dense coset walks
at every larger radius are equivalent to independent small shifts at some infinite
critical seed. -/
theorem forall_gt_hasDenseCosetWalk_iff_exists_hasSmallFrameBasis (hφ : ¬ 4 ∣ n.totient)
    (htr : Transcendental ℚ (criticalRadius n)) :
    (∀ s > criticalRadius n, HasDenseCosetWalk n s) ↔
      ∃ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
        HasSmallFrameBasis n (criticalRadius n) p := by
  refine ⟨exists_hasSmallFrameBasis_of_forall_gt_hasDenseCosetWalk htr, ?_⟩
  rintro ⟨p, hp, hb⟩
  exact forall_gt_hasDenseCosetWalk_of_hasSmallFrameBasis hφ hp hb

/-- Under the same degree and transcendence assumptions, dense coset walks at every
larger radius are equivalent to failure of uniform finite switch heights at every
larger radius. -/
theorem forall_gt_hasDenseCosetWalk_iff_not_exists_gt_hasUniformSwitchHeights
    (hφ : ¬ 4 ∣ n.totient) (htr : Transcendental ℚ (criticalRadius n)) :
    (∀ s > criticalRadius n, HasDenseCosetWalk n s) ↔
      ¬ ∃ t > criticalRadius n, HasUniformSwitchHeights n t := by
  rw [forall_gt_hasDenseCosetWalk_iff_exists_hasSmallFrameBasis hφ htr,
    ← exists_diskDenseSwitchWalk_iff_exists_hasSmallFrameBasis htr]
  exact exists_diskDenseSwitchWalk_iff_not_exists_gt_hasUniformSwitchHeights htr

/-- At any order, dense coset walks arbitrarily close from above force algebraicity if
every infinite critical seed lacks independent small shifts. -/
theorem isAlgebraic_criticalRadius_of_forall_gt_hasDenseCosetWalk_of_not_hasSmallFrameBasis
    (h : ∀ s > criticalRadius n, HasDenseCosetWalk n s)
    (hbase : ∀ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
      ¬ HasSmallFrameBasis n (criticalRadius n) p) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨p, hp, hb⟩ := exists_hasSmallFrameBasis_of_forall_gt_hasDenseCosetWalk htr h
  exact hbase p hp hb

/-- At each infinite critical seed, it suffices to cover the endpoints of the reachable
translations by finitely many parallel lines. The direction may depend on the seed. -/
theorem isAlgebraic_criticalRadius_of_forall_gt_hasDenseCosetWalk_of_parallel_lines
    (h : ∀ s > criticalRadius n, HasDenseCosetWalk n s)
    (hlines : ∀ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
      ∃ V : ℂ, ‖V‖ = 1 ∧
        ((fun z : ℂ ↦ (z / V).im) '' frameEndpoints n (criticalRadius n) p 1).Finite) :
    IsAlgebraic ℚ (criticalRadius n) := by
  apply isAlgebraic_criticalRadius_of_forall_gt_hasDenseCosetWalk_of_not_hasSmallFrameBasis h
  intro p hp hb
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨a, c, ha, hc, hactive, hstep, hheight⟩ :=
    (hasInfiniteSwitchHeights_iff_hasSmallFrameBasis hn).mpr hb
  obtain ⟨V, hV, hfin⟩ := hlines p hp
  have hf := reachableFrame_of_normalized_switch_walk hn ha hc hactive hstep
  have hend (i : ℕ) : p + (c i - a i) ∈ frameEndpoints n (criticalRadius n) p 1 := by
    rw [mem_frameEndpoints_iff_reachableFrame hn, one_mul, add_sub_cancel_left]
    exact hf i
  have hcentres := ((finite_singleton rightCenter).insert leftCenter).image
    (fun d : ℂ ↦ (d / V).im)
  refine hheight V hV ((hcentres.image2 (· - ·) hfin).subset ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨_, mem_image_of_mem _ (hc i), _, mem_image_of_mem _ (hend i), ?_⟩
  change (c i / V).im - ((p + (c i - a i)) / V).im = ((a i - p) / V).im
  rw [← sub_im, ← sub_div, show c i - (p + (c i - a i)) = a i - p by abel]

/-- If a larger radius lacks dense coset walks while uniform finite heights fail at
every larger radius, the critical radius is algebraic in degree not divisible by four. -/
theorem isAlgebraic_criticalRadius_of_not_forall_gt_hasDenseCosetWalk_of_not_uniform
    (hφ : ¬ 4 ∣ n.totient) (h : ¬ ∀ s > criticalRadius n, HasDenseCosetWalk n s)
    (hheight : ¬ ∃ t > criticalRadius n, HasUniformSwitchHeights n t) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  exact h ((forall_gt_hasDenseCosetWalk_iff_not_exists_gt_hasUniformSwitchHeights
    hφ htr).mpr hheight)

end TDCSG.CriticalRadius

end
