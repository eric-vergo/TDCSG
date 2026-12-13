/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Locus
public import TDCSG.Walls.OrbitDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Regular and singular points of the exterior action

The discontinuity locus is meagre and null. At noncrystallographic orders
both the regular mobile points and the singular mobile points are dense
throughout the mobile set.
-/

@[expose] public section

open Set Metric MeasureTheory TDCSG.Family TDCSG.Supercritical

namespace TDCSG.Exterior

/-- Mobile points at which every physical exterior word is continuous. -/
def regular (n : ℕ) (r : ℝ) : Set ℂ := {x | Mobile r x} \ Locus n r

variable {n : ℕ} {r : ℝ}

theorem countable_centers (n : ℕ) : (centers n).Countable := by
  let : Finite Letter := Set.finite_univ_iff.mp (by
    refine (Set.finite_singleton Letter.bInv |>.insert Letter.b |>.insert Letter.aInv
      |>.insert Letter.a).subset ?_
    rintro (_ | _ | _ | _) _ <;> simp)
  apply (countable_range (fun p : List Letter × Letter ↦ globalWord n p.1 p.2.center)).mono
  rintro _ ⟨w, l, rfl⟩
  exact ⟨(w, l), rfl⟩

theorem dense_centers (hn : Admissible n n) : Dense (centers n) := by
  apply (dense_globalWord hn (-1)).mono
  rintro _ ⟨w, rfl⟩
  exact ⟨w, .a, rfl⟩

theorem mem_closure_mobile_iff (hr : 0 < r) {x : ℂ} :
    x ∈ closure {y | Mobile r y} ↔ r ≤ dist x (-1 : ℂ) ∨ r ≤ dist x 1 := by
  have he : {y | Mobile r y} = (closedBall (-1 : ℂ) r)ᶜ ∪ (closedBall (1 : ℂ) r)ᶜ := by
    ext z
    simp [Mobile]
  rw [he, closure_union, closure_compl, closure_compl, interior_closedBall _ hr.ne',
    interior_closedBall _ hr.ne']
  simp

/-- The entire locus is a countable union of circles clipped to the closed mobile region. -/
theorem locus_eq_circles (hn : 2 < n) (hr : 0 < r) :
    Locus n r = (⋃ c ∈ centers n, sphere c r) ∩ closure {y | Mobile r y} := by
  ext x
  simp only [mem_locus_iff hn hr, mem_inter_iff, mem_iUnion, mem_sphere, mem_closure_mobile_iff hr,
    exists_prop, and_comm]

theorem isMeagre_locus (hn : 2 < n) (hr : 0 < r) : IsMeagre (Locus n r) := by
  rw [locus_eq_circles hn hr]
  refine (isMeagre_biUnion (f := fun c ↦ sphere c r) (countable_centers n)
    fun c _ ↦ IsNowhereDense.isMeagre ?_).inter
  rw [IsNowhereDense, isClosed_sphere.closure_eq, interior_sphere c hr.ne']

theorem measure_locus (hn : 2 < n) (hr : 0 < r) (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    μ (Locus n r) = 0 := by
  rw [locus_eq_circles hn hr]
  exact measure_mono_null inter_subset_left ((measure_biUnion_null_iff (countable_centers n)).mpr
    fun c _ ↦ Measure.addHaar_sphere μ c r)

theorem volume_locus (hn : 2 < n) (hr : 0 < r) : volume (Locus n r) = 0 :=
  measure_locus hn hr volume

theorem closure_regular (hn : 2 < n) (hr : 0 < r) :
    closure (regular n r) = closure {y | Mobile r y} := by
  have hd : Dense (Locus n r)ᶜ := dense_of_mem_residual (isMeagre_locus hn hr)
  refine le_antisymm (closure_mono sdiff_subset) (closure_minimal ?_ isClosed_closure)
  intro y hy
  rw [regular, sdiff_eq, inter_comm]
  exact (isOpen_mobile r).closure_inter ⟨hd y, hy⟩

theorem closure_locus_inter_mobile (hn : Admissible n n) (hr : 0 < r) :
    closure (Locus n r ∩ {y | Mobile r y}) = closure {y | Mobile r y} := by
  have hd : Dense (⋃ c ∈ centers n, sphere c r) := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, hc, hcy⟩ := Metric.mem_closure_iff.mp (dense_centers hn (y - r)) ε hε
    refine ⟨c + r, mem_iUnion₂.mpr ⟨c, hc, ?_⟩, ?_⟩
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
    · rw [dist_eq_norm] at hcy ⊢
      rwa [show y - (c + r) = y - r - c by ring]
  rw [locus_eq_circles hn.1 hr, inter_assoc, inter_eq_self_of_subset_right subset_closure]
  refine le_antisymm (closure_mono inter_subset_right) (closure_minimal ?_ isClosed_closure)
  exact fun y hy ↦ (isOpen_mobile r).closure_inter ⟨hd y, hy⟩

theorem closure_locus (hn : Admissible n n) (hr : 0 < r) :
    closure (Locus n r) = closure {y | Mobile r y} := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) ?_
  · rw [locus_eq_circles hn.1 hr]
    exact inter_subset_right
  · rw [← closure_locus_inter_mobile hn hr]
    exact closure_mono inter_subset_left

end TDCSG.Exterior

end
