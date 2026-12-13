/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.LocalHaar

/-!
# Extending local uniqueness to a compact region

Let `U ⊆ D` be nonempty open in the plane, with `D` compact and `D \ U` of area zero.
Assume a finite measure `μ` is carried by `D`, and translations from a dense set
preserve measure whenever both endpoints lie in `D`. Then

* `μ (D \ U) = 0`;
* `μ = (μ univ / volume D) • volume.restrict D`.

Translations may carry points from one component to another, so the normalization
is common to the whole region.
-/

@[expose] public section

open MeasureTheory Set

namespace TDCSG

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {D U T : Set ℂ}

/-- The missing part of the open set has zero mass. Each point in it has a
neighbourhood that a single allowed translation moves into the open set. -/
theorem measure_sdiff_eq_zero_of_dense (hD : IsCompact D) (hU : IsOpen U) (hne : U.Nonempty)
    (hUD : U ⊆ D) (harea : volume (D \ U) = 0) (hT : Dense T)
    (h : ∀ t ∈ T, ∀ A : Set ℂ, MeasurableSet A → A ⊆ D → (fun z ↦ z + t) '' A ⊆ D →
      μ ((fun z ↦ z + t) '' A) = μ A) :
    μ (D \ U) = 0 := by
  refine (hD.diff hU).induction_on (p := fun E ↦ μ E = 0) (measure_empty)
    (fun _ _ ↦ measure_mono_null) (fun _ _ ↦ measure_union_null) ?_
  intro x _
  have ho : IsOpen ((fun t ↦ x + t) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨t, ht, hxt⟩ := hT.exists_mem_open ho ⟨y - x, by simpa using hy⟩
  let V := (fun z ↦ z + t) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  let A := (D \ U) ∩ V
  refine ⟨A, inter_mem_nhdsWithin _ (hV.mem_nhds hxt), ?_⟩
  have hA : MeasurableSet A := (hD.diff hU).measurableSet.inter hV.measurableSet
  have hAU : (fun z ↦ z + t) '' A ⊆ U := image_subset_iff.mpr inter_subset_right
  have hm : MeasurableSet ((fun z ↦ z + t) '' A) := by
    rw [image_add_right]
    exact hA.preimage (measurable_id.add_const _)
  have hv : volume ((fun z ↦ z + t) '' A) = 0 := by
    rw [image_add_right, measure_preimage_add_right]
    exact measure_mono_null inter_subset_left harea
  rw [← h t ht A hA (inter_subset_left.trans sdiff_subset) (hAU.trans hUD)]
  apply (ENNReal.mul_left_inj (hU.measure_pos volume ⟨y, hy⟩).ne'
    (ne_of_lt ((measure_mono hUD).trans_lt hD.measure_lt_top))).mp
  rw [localHaar hU hT (fun s hs E hE hEU hsE ↦ h s hs E hE (hEU.trans hUD) (hsE.trans hUD))
    hm hAU hU.measurableSet Subset.rfl, hv, mul_zero, zero_mul]

/-- A finite measure carried by a compact region and invariant under a dense
family of local translations is proportional to area, provided the region
contains a nonempty open set of full area. -/
theorem localHaar_closed (hD : IsCompact D) (hU : IsOpen U) (hne : U.Nonempty)
    (hUD : U ⊆ D) (harea : volume (D \ U) = 0) (hs : μ Dᶜ = 0) (hT : Dense T)
    (h : ∀ t ∈ T, ∀ A : Set ℂ, MeasurableSet A → A ⊆ D → (fun z ↦ z + t) '' A ⊆ D →
      μ ((fun z ↦ z + t) '' A) = μ A) :
    μ = (μ univ / volume D) • volume.restrict D := by
  have hnull := measure_sdiff_eq_zero_of_dense hD hU hne hUD harea hT h
  have hμ (A : Set ℂ) : μ (A ∩ U) = μ A := by
    have hsub : Uᶜ ⊆ Dᶜ ∪ D \ U := by grind
    exact measure_inter_conull (measure_mono_null hsub (measure_union_null hs hnull))
  have hv (A : Set ℂ) : volume (A ∩ U) = volume (A ∩ D) := by
    have he := measure_inter_conull' (s := A ∩ D)
      (measure_mono_null (sdiff_subset_sdiff_left inter_subset_right) harea)
    rwa [inter_assoc, inter_eq_self_of_subset_right hUD] at he
  have hvD : volume D ≠ 0 := ((hU.measure_pos volume hne).trans_le (measure_mono hUD)).ne'
  ext A hA
  have he := localHaar hU hT (fun t ht E hE hEU htE ↦ h t ht E hE (hEU.trans hUD) (htE.trans hUD))
    (hA.inter hU.measurableSet) inter_subset_right (MeasurableSet.univ.inter hU.measurableSet)
    inter_subset_right
  rw [hμ, hv, hμ, hv, univ_inter] at he
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  apply (ENNReal.mul_left_inj hvD hD.measure_lt_top.ne).mp
  rw [he, mul_right_comm, ENNReal.div_mul_cancel hvD hD.measure_lt_top.ne]

end TDCSG
