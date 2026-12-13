/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionClass
import TDCSG.CriticalRadius.MandatoryPoints
import TDCSG.CriticalRadius.SegmentDecomposition
import TDCSG.CriticalRadius.StrictThickening
import TDCSG.Family.SegmentContacts

/-!
# Finite orbit covers of critical direction classes

At a transcendental critical radius, a class of infinite seeds with a common
direction and height modulo algebraic numbers, restricted to a set closed under
full orbit closures and with parallel short shifts, is a finite union of full
orbit closures.
-/

public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- Intersecting with a direction class preserves closure invariance when the
underlying set has parallel small shifts at all its infinite seeds. -/
theorem closure_orbit_subset_inter_directionClass {n : ℕ} {P : Set ℂ} {x V : ℂ} {h : ℝ}
    (hP : ∀ x ∈ P, closure (orbit n n (criticalRadius n) (criticalRadius n) x) ⊆ P)
    (hbase : ∀ x ∈ P, ¬ HasSmallFrameBasis n (criticalRadius n) x)
    (hx : x ∈ P ∩ directionClass n V h) :
    closure (orbit n n (criticalRadius n) (criticalRadius n) x) ⊆ P ∩ directionClass n V h := by
  intro y hy
  exact ⟨hP x hx.1 hy, closure_orbit_subset_directionClass
    (fun z hz ↦ hbase z (hP x hx.1 hz)) hx.2 hy⟩

/-- The intersection of a direction class with an orbit-closure invariant set is
covered by the orbit closures of finitely many of its seeds. Infinite strict orbit
closures contain one of the common boundary points. Finite strict orbits are
reached from infinite strict orbits in their full orbit. -/
theorem exists_finite_iUnion_closure_orbit_eq_inter_directionClass {n : ℕ} {P : Set ℂ} {V : ℂ}
    (htr : Transcendental ℚ (criticalRadius n)) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V)
    (hP : ∀ x ∈ P, closure (orbit n n (criticalRadius n) (criticalRadius n) x) ⊆ P)
    (hbase : ∀ x ∈ P, ¬ HasSmallFrameBasis n (criticalRadius n) x) (h : ℝ) :
    ∃ F : Set ℂ, F.Finite ∧ F ⊆ P ∩ directionClass n V h ∧
      P ∩ directionClass n V h =
        ⋃ x ∈ F, closure (orbit n n (criticalRadius n) (criticalRadius n) x) := by
  let R := criticalRadius n
  let D := P ∩ directionClass n V h
  obtain ⟨B, hB, hhit⟩ := exists_finite_inter_closure_orbit_of_shiftDirection htr hV hVa h
  let A := B ∩ D
  let C := ⋃ x ∈ A, closure (orbit n n R R x)
  have hA : A.Finite := hB.subset inter_subset_left
  have hD {x : ℂ} (hx : x ∈ D) : closure (orbit n n R R x) ⊆ D :=
    closure_orbit_subset_inter_directionClass hP hbase hx
  have hC : C ⊆ D := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp hx
    exact hD hy.2 hyx
  have hlines {x : ℂ} (hx : x ∈ D) : CoveredByLines (closure (orbit n n R R x)) := by
    obtain ⟨α, hα⟩ := hx.2
    exact coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hα.infinite (hbase x hx.1)
  have hstrict {x : ℂ} (hx : x ∈ D) (hxinf : (strictOrbit n R x).Infinite) : x ∈ C := by
    let K := closure (strictOrbit n R x)
    have hKsub : K ⊆ closure (orbit n n R R x) := closure_mono (strictOrbit_subset_orbit n R x)
    obtain ⟨T, hT⟩ := hlines hx
    have hKline : CoveredByLines K := ⟨T, fun y hy ↦ hT y (hKsub hy)⟩
    have hK := isMinimalStrictSet_closure_strictOrbit_of_coveredByLines hxinf hKline
    have hKD : K ⊆ D := hKsub.trans (hD hx)
    obtain ⟨y, hy, -, hyfree⟩ := hK.exists_boundary_free (S := ∅) countable_empty
    obtain ⟨α, hα⟩ := (hKD hy).2
    have hyEq := strictOrbit_eq_orbit_of_disjoint_diskBoundary hK.order_ne_zero hyfree
    have hKy : closure (orbit n n R R y) = K :=
      hyEq ▸ hK.dense y hy (hyEq.symm ▸ hα.infinite)
    obtain ⟨b, hb, hby⟩ := hhit y α hα.pow hα.infinite hα.dir hα.height
    have hbK : b ∈ K := hKy ▸ hby
    exact mem_iUnion₂.mpr ⟨b, ⟨hb, hKD hbK⟩, hK.subset_closure_orbit hbK
      (subset_closure (mem_strictOrbit_self n R x))⟩
  have hboundary : (C ∩ diskBoundary R).Finite := by
    have hfinite (y : ℂ) (hy : y ∈ A) :
        (closure (orbit n n R R y) ∩ diskBoundary R).Finite := by
      have hl := hlines hy.2
      rw [diskBoundary, inter_union_distrib_left]
      exact (hl.finite_inter_sphere _ _).union (hl.finite_inter_sphere _ _)
    refine (hA.biUnion hfinite).subset ?_
    rintro x ⟨hx, hxb⟩
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y, hy, hyx, hxb⟩
  let F := A ∪ (C ∩ diskBoundary R)
  have hF : F ⊆ D := union_subset inter_subset_right (inter_subset_left.trans hC)
  refine ⟨F, hA.union hboundary, hF, Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_cases hxi : (strictOrbit n R x).Infinite
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hstrict hx hxi)
      exact mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩
    obtain ⟨α, hα⟩ := hx.2
    have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hα.infinite⟩
    have hmeet : ¬ Disjoint (orbit n n R R x) (diskBoundary R) := fun hd ↦
      hxi ((strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hd).symm ▸ hα.infinite)
    obtain ⟨y, hy, hyb⟩ := not_disjoint_iff.mp hmeet
    obtain ⟨z, ⟨hz, hzb⟩, hzi⟩ := exists_infinite_strictOrbit_of_infinite_orbit hn hyb
      (orbit_eq_of_mem hy ▸ hα.infinite)
    have hzx : z ∈ orbit n n R R x := orbit_eq_of_mem hy ▸ hz
    have hzD := hD hx (subset_closure hzx)
    refine mem_iUnion₂.mpr ⟨z, Or.inr ⟨hstrict hzD hzi, hzb⟩, subset_closure ?_⟩
    rw [orbit_eq_of_mem hzx]
    exact mem_orbit_self _ _ _ _ _
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp hx
    exact hD (hF hy) hyx

end TDCSG.CriticalRadius

end
