/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AtlasSlices
public import TDCSG.CriticalRadius.DirectionAtlas
public import TDCSG.CriticalRadius.SwitchComponent
public import TDCSG.CriticalRadius.SwitchPredicates
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Order.Interval.Set.Infinite
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.Family.SegmentContacts
import TDCSG.Family.SegmentLine

/-!
# Disk-dense switch walks and finite height covers

Independent short shifts at all larger radii give one switch walk per radius whose
centres with the starting disk label are dense in a disk in every tail. At a
transcendental critical radius, the absence of independent short shifts at every
infinite critical seed gives a common finite height cover for all walks below a
fixed larger radius.
-/

public section

open Complex Metric Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)

variable {n : ℕ} {r s t : ℝ} {p c : ℂ}

private theorem infinite_range_of_infinite_heights {a : ℕ → ℂ} {V : ℂ}
    (h : (range fun i ↦ ((a i - p) / V).im).Infinite) : (range a).Infinite := by
  intro ha
  refine h ((ha.image fun x ↦ ((x - p) / V).im).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨a i, mem_range_self i, rfl⟩

private theorem coveredByLines_closure_range_of_finite_heights {a : ℕ → ℂ} {V : ℂ} (hV : V ≠ 0)
    (h : (range fun i ↦ ((a i - p) / V).im).Finite) : CoveredByLines (closure (range a)) := by
  classical
  let line (b : ℝ) := (p + (b : ℂ) * I * V, V)
  let T := h.toFinset.image line
  have hcover : closure (range a) ⊆ ⋃ l ∈ T, realAffineLine l := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun l _ ↦ isClosed_realAffineLine l)
    rintro _ ⟨i, rfl⟩
    let z := (a i - p) / V
    refine mem_iUnion₂.mpr ⟨line z.im, Finset.mem_image_of_mem _ (h.mem_toFinset.mpr
      (mem_range_self i)), z.re, ?_⟩
    change p + (z.im : ℂ) * I * V + (z.re : ℂ) * V = a i
    calc
      _ = p + ((z.re : ℂ) + (z.im : ℂ) * I) * V := by ring
      _ = a i := by
        rw [re_add_im, show z = (a i - p) / V from rfl, div_mul_cancel₀ _ hV]
        abel
  refine ⟨T, fun x hx ↦ ?_⟩
  obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.mp (hcover hx)
  exact ⟨l, hl, u, hu.symm⟩

/-- Centres whose closure contains a disk of positive radius visit infinitely many
parallel lines in every nonzero direction. -/
theorem infinite_heights_of_closedBall_subset_closure_range {a : ℕ → ℂ} {x V : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hball : closedBall x ε ⊆ closure (range a)) (hV : V ≠ 0) :
    (range fun i ↦ ((a i - p) / V).im).Infinite := by
  intro hfin
  have hline := coveredByLines_closure_range_of_finite_heights hV hfin
  refine ((Ico_infinite Real.two_pi_pos).image
    (injOn_circleMap_of_abs_sub_le' (c := x) hε.ne' (by rw [sub_zero]))) ?_
  refine (hline.finite_inter_sphere x ε).subset ?_
  rintro _ ⟨θ, -, rfl⟩
  exact ⟨hball (circleMap_mem_closedBall x hε.le θ), circleMap_mem_sphere x hε.le θ⟩

/-- A walk dense in a disk of positive radius visits infinitely many parallel
lines in every unit direction. -/
theorem HasDiskDenseSwitchWalk.hasInfiniteSwitchHeights (h : HasDiskDenseSwitchWalk n r s p c)
    (hrs : r < s) : HasInfiniteSwitchHeights n s p := by
  obtain ⟨a, d, ha, hd, hc, hactive, hstep, hball⟩ := h
  refine ⟨a, d, ha.trans hd.symm, hc, fun i ↦ (hactive i).le, hstep, fun V hV ↦ ?_⟩
  exact infinite_heights_of_closedBall_subset_closure_range (sub_pos.mpr hrs)
    ((hball 0).trans (closure_mono (image_subset_range _ _)))
    (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))

/-- The same walk visits infinitely many lines after enlarging the disks. -/
theorem HasInfiniteSwitchHeights.mono (h : HasInfiniteSwitchHeights n t p) (ht : t ≤ s) :
    HasInfiniteSwitchHeights n s p := by
  obtain ⟨a, c, hzero, hc, ha, hstep, hheight⟩ := h
  exact ⟨a, c, hzero, hc, fun i ↦ (ha i).trans ht, hstep, hheight⟩

/-- A normalized walk visiting infinitely many parallel lines in every direction
gives an infinite physical orbit at its seed. -/
theorem HasInfiniteSwitchHeights.infinite_orbit (h : HasInfiniteSwitchHeights n t p)
    (hn : n ≠ 0) : (orbit n n t t p).Infinite := by
  obtain ⟨a, c, hzero, hc, ha, hstep, hheight⟩ := h
  have hframes := reachableFrame_of_normalized_switch_walk hn hzero hc ha hstep
  have hi := infinite_range_of_infinite_heights (hheight 1 norm_one)
  intro hfin
  let eval (i : ℕ) := 1 * p + (c i - a i)
  refine hi ((((finite_singleton rightCenter).insert leftCenter).prod hfin).image
    (fun z : ℂ × ℂ ↦ p + z.1 - z.2) |>.subset ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨(c i, eval i), ⟨hc i, (hframes i).eval_mem_orbit⟩, ?_⟩
  dsimp only [eval]
  ring

/-- A normalized walk visiting infinitely many parallel lines in every direction
forces independent arbitrarily short shifts at the same seed and radius. -/
theorem HasInfiniteSwitchHeights.hasSmallFrameBasis (h : HasInfiniteSwitchHeights n t p)
    (hn : n ≠ 0) : HasSmallFrameBasis n t p := by
  have hinf := h.infinite_orbit hn
  obtain ⟨a, c, hzero, hc, ha, hstep, hheight⟩ := h
  by_contra hb
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hinf hb
  exact hheight V hV (finite_switch_heights hδ hdir hc ha
    (reachableFrame_of_normalized_switch_walk hn hzero hc ha hstep))

private theorem exists_active_center_of_hasSmallFrameBasis (h : HasSmallFrameBasis n t p) :
    ∃ c : DiskCenter, dist p c ≤ t := by
  by_contra! hc
  have hidentity {f : ℂ × ℂ} (hf : ReachableFrame n t p f) : f = (1, 0) := by
    induction hf with
    | one => rfl
    | @step u b d _ hd hmem ih =>
      obtain ⟨hu, hb⟩ := Prod.mk.inj ih
      have hpd : p ∈ closedBall d t := by simpa only [hu, hb, one_mul, add_zero] using hmem
      exact (not_lt_of_ge (mem_closedBall.mp hpd) (hc ⟨d, hd⟩)).elim
  obtain ⟨u, v, ⟨a, b, hf, hg⟩, _, _, hdet⟩ := h 1 zero_lt_one
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hidentity hf)
  have hu : u = 0 := by
    simpa only [Prod.snd, one_mul, zero_add] using congrArg Prod.snd (hidentity hg)
  exact hdet (by simp [hu, determinant])

/-- At a fixed seed and closed radius, arbitrarily short independent shifts
are equivalent to a normalized walk with infinitely many heights in every direction. -/
theorem hasInfiniteSwitchHeights_iff_hasSmallFrameBasis (hn : n ≠ 0) :
    HasInfiniteSwitchHeights n t p ↔ HasSmallFrameBasis n t p := by
  refine ⟨fun h ↦ h.hasSmallFrameBasis hn, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_active_center_of_hasSmallFrameBasis h
  exact hasInfiniteSwitchHeights_of_hasSmallFrameBasis hn c.2 hc h

/-- The finite directions and height differences from an atlas apply to all
infinite-range walks at or below any radius strictly below the atlas radius. -/
theorem HasSegmentAtlas.hasUniformSwitchHeights (h : HasSegmentAtlas n s) (hn : n ≠ 0)
    (ht : t < s) : HasUniformSwitchHeights n t :=
  h.exists_finite_switch_heights hn ht

/-- Uniform height differences exclude any walk visiting infinitely many
parallel lines in every direction. -/
theorem HasUniformSwitchHeights.not_hasInfiniteSwitchHeights (h : HasUniformSwitchHeights n t) :
    ¬ HasInfiniteSwitchHeights n t p := by
  obtain ⟨D, H, -, hH, hD, -, hcover⟩ := h
  rintro ⟨a, c, -, hc, ha, hstep, hheight⟩
  obtain ⟨V, hV, hadd⟩ := hcover (infinite_range_of_infinite_heights (hheight 1 norm_one))
    hc ha hstep
  refine hheight V (hD V hV).1 ((hH.image fun b ↦ b + ((a 0 - p) / V).im).subset ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨_, hadd i 0, ?_⟩
  dsimp only
  rw [← add_im, ← add_div, sub_add_sub_cancel]

local notation "R" => criticalRadius n

/-- Without independent small shifts at any infinite seed of a transcendental
critical radius, one pair of finite sets governs every walk up to a fixed larger
radius. -/
theorem exists_gt_hasUniformSwitchHeights_of_forall_not_hasSmallFrameBasis
    (htr : Transcendental ℚ R)
    (hbase : ∀ p : ℂ, (orbit n n R R p).Infinite → ¬ HasSmallFrameBasis n R p) :
    ∃ t > R, HasUniformSwitchHeights n t := by
  have hne : (infiniteRadii n).Nonempty := by
    by_contra he
    exact htr (isAlgebraic_criticalRadius_of_not_nonempty he)
  obtain ⟨s, hs, h⟩ := exists_gt_segmentAtlas_of_forall_not_hasSmallFrameBasis htr hbase
  obtain ⟨t, ht, hts⟩ := exists_between hs
  exact ⟨t, ht, h.hasUniformSwitchHeights (order_ne_zero_of_nonempty hne) hts⟩

/-- At a fixed active centre, independent small shifts at every larger radius
are equivalent to a disk-dense switch walk at every larger radius. -/
theorem forall_gt_hasDiskDenseSwitchWalk_iff_forall_gt_hasSmallFrameBasis
    (hn : n ≠ 0) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : dist p c ≤ r) :
    (∀ s > r, HasDiskDenseSwitchWalk n r s p c) ↔ ∀ s > r, HasSmallFrameBasis n s p := by
  refine ⟨fun h s hs ↦ ((h s hs).hasInfiniteSwitchHeights hs).hasSmallFrameBasis hn, ?_⟩
  exact fun h s hs ↦ exists_switch_walk_of_forall_gt_hasSmallFrameBasis hn h hc hp hs

/-- At a transcendental critical radius, a fixed infinite critical seed and fixed
active centre give disk-dense walks at every larger radius exactly when some
infinite critical seed has independent short shifts at the critical radius. -/
theorem exists_diskDenseSwitchWalk_iff_exists_hasSmallFrameBasis (htr : Transcendental ℚ R) :
    (∃ (p : ℂ) (c : DiskCenter), (orbit n n R R p).Infinite ∧ dist p c ≤ R ∧
      ∀ s > R, HasDiskDenseSwitchWalk n R s p c) ↔
    ∃ p : ℂ, (orbit n n R R p).Infinite ∧ HasSmallFrameBasis n R p := by
  constructor
  · rintro ⟨p, c, -, -, hwalk⟩
    by_contra hbase
    obtain ⟨t, ht, h⟩ := exists_gt_hasUniformSwitchHeights_of_forall_not_hasSmallFrameBasis
      htr (fun q hq hb ↦ hbase ⟨q, hq, hb⟩)
    exact h.not_hasInfiniteSwitchHeights ((hwalk t ht).hasInfiniteSwitchHeights ht)
  · rintro ⟨p, hp, hbase⟩
    have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
    obtain ⟨c, hpc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit hp
    refine ⟨p, c, hp, hpc, ?_⟩
    exact (forall_gt_hasDiskDenseSwitchWalk_iff_forall_gt_hasSmallFrameBasis hn c.2 hpc).mpr
      (fun _ hs ↦ hbase.mono hs.le)

/-- At a transcendental critical radius, disk-dense walks at every larger radius
from one infinite critical seed and one physical centre and uniform algebraic
height differences at one larger radius are exclusive and exhaustive. -/
theorem exists_diskDenseSwitchWalk_iff_not_exists_gt_hasUniformSwitchHeights
    (htr : Transcendental ℚ R) :
    (∃ (p : ℂ) (c : DiskCenter), (orbit n n R R p).Infinite ∧ dist p c ≤ R ∧
      ∀ s > R, HasDiskDenseSwitchWalk n R s p c) ↔
    ¬ ∃ t > R, HasUniformSwitchHeights n t := by
  constructor
  · rintro ⟨p, c, -, -, hwalk⟩ ⟨t, ht, h⟩
    exact h.not_hasInfiniteSwitchHeights ((hwalk t ht).hasInfiniteSwitchHeights ht)
  · intro h
    apply (exists_diskDenseSwitchWalk_iff_exists_hasSmallFrameBasis htr).mpr
    by_contra hbase
    exact h (exists_gt_hasUniformSwitchHeights_of_forall_not_hasSmallFrameBasis htr
      fun p hp hb ↦ hbase ⟨p, hp, hb⟩)

/-- At a transcendental critical radius, an infinite-height walk at the critical
radius exists exactly when uniform algebraic switch heights fail at every larger radius. -/
theorem exists_critical_hasInfiniteSwitchHeights_iff_not_exists_gt_hasUniformSwitchHeights
    (htr : Transcendental ℚ R) :
    (∃ p : ℂ, HasInfiniteSwitchHeights n R p) ↔ ¬ ∃ t > R, HasUniformSwitchHeights n t := by
  constructor
  · rintro ⟨p, hp⟩ ⟨t, ht, h⟩
    exact h.not_hasInfiniteSwitchHeights (hp.mono ht.le)
  · intro h
    have hw := (exists_diskDenseSwitchWalk_iff_not_exists_gt_hasUniformSwitchHeights htr).mpr h
    obtain ⟨p, hp, hb⟩ := (exists_diskDenseSwitchWalk_iff_exists_hasSmallFrameBasis htr).mp hw
    have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
    exact ⟨p, (hasInfiniteSwitchHeights_iff_hasSmallFrameBasis hn).mpr hb⟩

/-- The critical radius is algebraic, one infinite critical seed and one active centre
give disk-dense walks at every larger radius, or finite algebraic sets of directions
and height differences work for all infinite walks up to a fixed larger radius. -/
theorem isAlgebraic_or_exists_diskDenseSwitchWalk_or_hasUniformSwitchHeights (n : ℕ) :
    IsAlgebraic ℚ (criticalRadius n) ∨
    (∃ (p : ℂ) (c : DiskCenter), (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      dist p c ≤ criticalRadius n ∧
      ∀ s > criticalRadius n, HasDiskDenseSwitchWalk n (criticalRadius n) s p c) ∨
    ∃ t > criticalRadius n, HasUniformSwitchHeights n t := by
  by_cases htr : Transcendental ℚ (criticalRadius n)
  · by_cases h : ∃ t > criticalRadius n, HasUniformSwitchHeights n t
    · exact .inr (.inr h)
    have hw := (exists_diskDenseSwitchWalk_iff_not_exists_gt_hasUniformSwitchHeights htr).mpr h
    exact .inr (.inl hw)
  exact .inl (not_not.mp htr)

end TDCSG.CriticalRadius

end
