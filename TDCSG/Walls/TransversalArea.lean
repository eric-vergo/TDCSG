/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Area of a bounded encoding by disjoint translates

An infinite family of pairwise disjoint translates inside a bounded set forces the
original set to have zero area. For countably many translates the union has zero area.
-/

@[expose] public section

open Bornology MeasureTheory Set
open scoped Function Pointwise

namespace TDCSG

/-- A measurable set whose infinitely many translates are disjoint inside a common bounded
set has zero area. -/
theorem volume_eq_zero_of_bounded_disjoint_translates {ι : Type*} [Infinite ι]
    {A B : Set ℂ} (hA : MeasurableSet A) (hB : IsBounded B) (b : ι → ℂ)
    (hd : Pairwise (Disjoint on fun i ↦ (b i + ·) '' A))
    (hsub : ∀ i, (b i + ·) '' A ⊆ B) : volume A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact measure_empty
  let e := Infinite.natEmbedding ι
  obtain ⟨r, hr⟩ := hB.subset_closedBall a
  have hb : IsBounded (range (b ∘ e)) := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset
    rintro _ ⟨n, rfl⟩
    have hn := hr (hsub (e n) (mem_image_of_mem _ ha))
    simpa [Metric.mem_closedBall, dist_eq_norm, Function.comp_apply] using hn
  apply Measure.addHaar_eq_zero_of_disjoint_translates volume (b ∘ e) hb _ hA
  intro i j hij
  simpa only [Function.onFun, Function.comp_apply, singleton_add] using hd (e.injective.ne hij)

/-- If an encoding by adding an address and a residual is injective and bounded, and its
addresses are countably infinite, then the residual image and the whole image have zero area. -/
theorem volume_range_add_eq_zero_of_bounded {ι Ω : Type*} [Infinite ι] [Countable ι]
    [MeasurableSpace Ω] {b : ι → ℂ} {η : Ω → ℂ} (hη : MeasurableEmbedding η)
    (hinj : Function.Injective (fun p : ι × Ω ↦ b p.1 + η p.2))
    (hb : IsBounded (range fun p : ι × Ω ↦ b p.1 + η p.2)) :
    volume (range η) = 0 ∧ volume (range fun p : ι × Ω ↦ b p.1 + η p.2) = 0 := by
  have hsub (i : ι) : (b i + ·) '' range η ⊆ range (fun p : ι × Ω ↦ b p.1 + η p.2) := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨(i, u), rfl⟩
  have hd : Pairwise (Disjoint on fun i ↦ (b i + ·) '' range η) := by
    intro i j hij
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨_, ⟨v, rfl⟩, h⟩
    have he : (j, v) = (i, u) := hinj h
    exact hij (congrArg Prod.fst he.symm)
  have hzero := volume_eq_zero_of_bounded_disjoint_translates hη.measurableSet_range hb b hd hsub
  refine ⟨hzero, ?_⟩
  have hrange : range (fun p : ι × Ω ↦ b p.1 + η p.2) = ⋃ i, (b i + ·) '' range η := by
    apply Subset.antisymm
    · rintro _ ⟨⟨i, u⟩, rfl⟩
      exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_range_self u)⟩
    · exact iUnion_subset hsub
  rw [hrange]
  exact measure_iUnion_null fun i ↦ by rw [image_add_left, measure_preimage_add, hzero]

end TDCSG

end
