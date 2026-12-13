/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionCover
public import TDCSG.CriticalRadius.SegmentAtlas
public import TDCSG.CriticalRadius.SegmentHeight
import TDCSG.CriticalRadius.DirectionOverlap
import TDCSG.CriticalRadius.DirectionSegments
import TDCSG.CriticalRadius.WidthContacts

/-!
# Local and global segment charts from parallel short shifts

At a transcendental critical radius, an invariant set of infinite seeds without
independent short shifts traps the larger-radius orbit limits of each of its
seeds. When every infinite critical seed has parallel short shifts, these
neighborhoods give a finite atlas valid above the critical radius.
-/

public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {P : Set ℂ} {p V : ℂ}

local notation "R" => criticalRadius n

/-- An orbit-closure invariant set without independent arbitrarily short shifts
is a labelled finite union of segments inside each direction class. -/
theorem exists_isLabelledSegmentUnion_inter_directionClass
    (htr : Transcendental ℚ R) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V)
    (hP : ∀ x ∈ P, closure (orbit n n R R x) ⊆ P)
    (hbase : ∀ x ∈ P, ¬ HasSmallFrameBasis n R x) (h : ℝ) :
    ∃ f, IsLabelledSegmentUnion n R (P ∩ directionClass n V h) f V :=
  exists_isLabelledSegmentUnion htr inter_subset_right
    (exists_finite_iUnion_closure_orbit_eq_inter_directionClass htr hV hVa hP hbase h)
    (fun _ hx ↦ closure_orbit_subset_inter_directionClass hP hbase hx)

private theorem exists_isLabelledSegmentUnion_and_subset
    (htr : Transcendental ℚ R) (hp : (orbit n n R R p).Infinite)
    (hP : ∀ x ∈ P, closure (orbit n n R R x) ⊆ P)
    (hbase : ∀ x ∈ P, ¬ HasSmallFrameBasis n R x) (hpP : p ∈ P) :
    ∃ V f, ‖V‖ = 1 ∧ IsAlgebraic ℚ V ∧ p ∈ P ∩ directionClass n V (p / V).im ∧
      IsLabelledSegmentUnion n R (P ∩ directionClass n V (p / V).im) f V ∧
      (⋂ t > R, closure (orbit n n t t p)) ⊆ P ∩ directionClass n V (p / V).im := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, hpD⟩ := exists_inDirectionClass_of_not_hasSmallFrameBasis hp (hbase p hpP)
  obtain ⟨f, hf⟩ := exists_isLabelledSegmentUnion_inter_directionClass
    htr hpD.norm hpD.algebraic hP hbase (p / V).im
  exact ⟨V, f, hpD.norm, hpD.algebraic, ⟨hpP, 1, hpD⟩, hf,
    hf.iInter_closure_orbit_subset hn hpD.norm hpD.algebraic ⟨hpP, 1, hpD⟩⟩

/-- If an invariant set containing an infinite critical seed has no independent
arbitrarily short shifts, it contains the limits of that seed's orbit closures
as the radius decreases to the critical radius. -/
theorem iInter_closure_orbit_subset_of_not_hasSmallFrameBasis
    (htr : Transcendental ℚ R) (hp : (orbit n n R R p).Infinite)
    (hP : ∀ x ∈ P, closure (orbit n n R R x) ⊆ P)
    (hbase : ∀ x ∈ P, ¬ HasSmallFrameBasis n R x) (hpP : p ∈ P) :
    (⋂ t > R, closure (orbit n n t t p)) ⊆ P := by
  obtain ⟨V, f, -, -, -, -, hsub⟩ := exists_isLabelledSegmentUnion_and_subset htr hp hP hbase hpP
  exact hsub.trans inter_subset_left

/-- The intersection of the larger-radius orbit closures of a seed is preserved
by taking critical orbit closures. -/
theorem closure_orbit_subset_iInter_closure_orbit {x : ℂ} (hn : n ≠ 0)
    (hx : x ∈ ⋂ t > R, closure (orbit n n t t p)) :
    closure (orbit n n R R x) ⊆ ⋂ t > R, closure (orbit n n t t p) := by
  intro y hy
  refine mem_iInter₂.mpr fun t ht ↦ ?_
  obtain ⟨u, hu, hut⟩ := exists_between ht
  have hxu := mem_iInter₂.mp hx u hu
  have heq := closure_strictOrbit_eq_of_mem_closure_orbit hn hut hxu
  have hsub : orbit n n R R x ⊆ strictOrbit n t x := fun _ hz ↦ ⟨R, ht, hz⟩
  have hy' := closure_mono hsub hy
  rw [heq] at hy'
  exact closure_mono (strictOrbit_subset_orbit n t p) hy'

/-- The intersection of the orbit closures at all larger radii is a labelled
finite union of segments if none of its points has independent short shifts
at the transcendental critical radius. -/
theorem exists_isLabelledSegmentUnion_iInter_closure_orbit
    (htr : Transcendental ℚ R) (hp : (orbit n n R R p).Infinite)
    (hbase : ∀ x ∈ ⋂ t > R, closure (orbit n n t t p), ¬ HasSmallFrameBasis n R x) :
    ∃ f V, ‖V‖ = 1 ∧ IsAlgebraic ℚ V ∧ IsLabelledSegmentUnion n R
      (⋂ t > R, closure (orbit n n t t p)) f V := by
  let P := ⋂ t > R, closure (orbit n n t t p)
  have hpP : p ∈ P := mem_iInter₂.mpr fun t _ ↦ subset_closure (mem_orbit_self n n t t p)
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, f, hV, hVa, -, hf, hsub⟩ := exists_isLabelledSegmentUnion_and_subset htr hp
    (fun _ hx ↦ closure_orbit_subset_iInter_closure_orbit hn hx) hbase hpP
  have heq : P = P ∩ directionClass n V (p / V).im := hsub.antisymm inter_subset_left
  refine ⟨f, V, hV, hVa, ?_⟩
  change IsLabelledSegmentUnion n R P f V
  rw [heq]
  exact hf

/-- The labelled union of the larger-radius orbit limits admits an open chart
valid above the critical radius. -/
theorem exists_gt_segmentChart_iInter_closure_orbit
    (htr : Transcendental ℚ R) (hp : (orbit n n R R p).Infinite)
    (hbase : ∀ x ∈ ⋂ t > R, closure (orbit n n t t p), ¬ HasSmallFrameBasis n R x) :
    ∃ s > R, ∃ U f g V, (⋂ t > R, closure (orbit n n t t p)) ⊆ U ∧
      IsSegmentChart n s U f g V ∧
      ∀ x ∈ ⋂ t > R, closure (orbit n n t t p), segmentHeight f g V x = 0 := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨f, V, hV, hVa, hf⟩ := exists_isLabelledSegmentUnion_iInter_closure_orbit htr hp hbase
  obtain ⟨s, hs, U, F, G, hsub, -, hchart, hzero⟩ :=
    hf.exists_segmentChart hn hV hVa (ε := 1) zero_lt_one
  exact ⟨s, hs, U, F, G, V, hsub, hchart, hzero⟩

/-- If no infinite critical seed has independent arbitrarily short shifts at a
transcendental radius, a finite atlas exists above the critical radius. -/
theorem exists_gt_segmentAtlas_of_forall_not_hasSmallFrameBasis
    (htr : Transcendental ℚ R)
    (hbase : ∀ x : ℂ, (orbit n n R R x).Infinite → ¬ HasSmallFrameBasis n R x) :
    ∃ s > R, HasSegmentAtlas n s := by
  refine exists_gt_segmentAtlas_of_forall_exists fun x hx ↦ ?_
  let P := {x : ℂ | (orbit n n R R x).Infinite}
  have hP (y : ℂ) (hy : y ∈ P) : closure (orbit n n R R y) ⊆ P :=
    fun _ hz ↦ infinite_orbit_of_mem_closure_orbit hy hz
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨V, f, hV, hVa, hxD, hf, -⟩ :=
    exists_isLabelledSegmentUnion_and_subset htr hx hP (fun y hy ↦ hbase y hy) hx
  obtain ⟨s, hs, U, F, G, hsub, -, hchart, -⟩ :=
    hf.exists_segmentChart hn hV hVa (ε := 1) zero_lt_one
  exact ⟨s, hs, U, F, G, V, hsub hxD, hchart⟩

/-- At a transcendental critical radius, absence of independent arbitrarily
short shifts at all infinite critical seeds is equivalent to an atlas at a
larger radius. -/
theorem exists_gt_segmentAtlas_iff_forall_not_hasSmallFrameBasis
    (htr : Transcendental ℚ R) :
    (∃ s > R, HasSegmentAtlas n s) ↔
      ∀ x : ℂ, (orbit n n R R x).Infinite → ¬ HasSmallFrameBasis n R x := by
  refine ⟨?_, exists_gt_segmentAtlas_of_forall_not_hasSmallFrameBasis htr⟩
  rintro ⟨s, hs, h⟩ x hx
  exact h.not_hasSmallFrameBasis hs.le (hx.mono (orbit_mono n n hs.le hs.le x))

/-- The critical radius is algebraic, some infinite critical seed has
independent arbitrarily short shifts, or a finite atlas works above it. -/
theorem isAlgebraic_or_hasSmallFrameBasis_or_segmentAtlas (n : ℕ) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      (∃ x : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite ∧
      HasSmallFrameBasis n (criticalRadius n) x) ∨
      ∃ s > criticalRadius n, HasSegmentAtlas n s := by
  by_cases hR : IsAlgebraic ℚ (criticalRadius n)
  · exact .inl hR
  by_cases h : ∃ x : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite ∧
      HasSmallFrameBasis n (criticalRadius n) x
  · exact .inr (.inl h)
  exact .inr (.inr (exists_gt_segmentAtlas_of_forall_not_hasSmallFrameBasis hR
    fun x hx hb ↦ h ⟨x, hx, hb⟩))

end TDCSG.CriticalRadius

end
