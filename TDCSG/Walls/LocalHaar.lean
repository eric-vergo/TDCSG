/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local uniqueness of area

Let `μ` be a finite Borel measure on the plane and `U` open. Suppose translations
from a dense set preserve the measure of every Borel set whose source and image
lie in `U`. Then

* every translation preserves measure under the same endpoint condition;
* `μ A * volume B = μ B * volume A` for all Borel subsets `A` and `B` of `U`.

No boundedness, connectedness or support condition is required.
-/

@[expose] public section

open MeasureTheory Set

namespace TDCSG

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {U T A B : Set ℂ}

private theorem measure_le_translate_of_dense (hU : IsOpen U) (hT : Dense T)
    (h : ∀ t ∈ T, ∀ A : Set ℂ, MeasurableSet A → A ⊆ U → (fun z ↦ z + t) '' A ⊆ U →
      μ ((fun z ↦ z + t) '' A) = μ A)
    (t : ℂ) (hA : MeasurableSet A) (hAU : A ⊆ U) (ht : (fun z ↦ z + t) '' A ⊆ U) :
    μ A ≤ μ ((fun z ↦ z + t) '' A) := by
  rw [hA.measure_eq_iSup_isCompact μ, Set.measure_eq_iInf_isOpen ((fun z ↦ z + t) '' A)]
  refine iSup_le fun K ↦ iSup₂_le fun hKA hK ↦ le_iInf fun V ↦ le_iInf₂ fun hV hVo ↦ ?_
  have hsub : K ×ˢ {t} ⊆ (fun p : ℂ × ℂ ↦ p.1 + p.2) ⁻¹' (U ∩ V) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y = t at hy
    subst y
    exact ⟨ht (mem_image_of_mem _ (hKA hx)), hV (mem_image_of_mem _ (hKA hx))⟩
  obtain ⟨W, N, -, hNo, hKW, htN, hWN⟩ := generalized_tube_lemma hK isCompact_singleton
    ((hU.inter hVo).preimage (continuous_fst.add continuous_snd)) hsub
  obtain ⟨s, hs, hsN⟩ := hT.exists_mem_open hNo ⟨t, htN rfl⟩
  have hsK : (fun z ↦ z + s) '' K ⊆ U ∩ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hWN (a := (x, s)) ⟨hKW hx, hsN⟩
  rw [← h s hs K hK.measurableSet (hKA.trans hAU) (hsK.trans inter_subset_left)]
  exact measure_mono (hsK.trans inter_subset_right)

/-- On an open set, local invariance under a dense set of translations implies
local invariance under every translation. -/
theorem measure_translate_of_dense (hU : IsOpen U) (hT : Dense T)
    (h : ∀ t ∈ T, ∀ A : Set ℂ, MeasurableSet A → A ⊆ U → (fun z ↦ z + t) '' A ⊆ U →
      μ ((fun z ↦ z + t) '' A) = μ A)
    (t : ℂ) (hA : MeasurableSet A) (hAU : A ⊆ U) (ht : (fun z ↦ z + t) '' A ⊆ U) :
    μ ((fun z ↦ z + t) '' A) = μ A := by
  have he : (fun z ↦ z + -t) '' ((fun z ↦ z + t) '' A) = A := by
    rw [image_image]
    simp
  have hm : MeasurableSet ((fun z ↦ z + t) '' A) := by
    rw [image_add_right]
    exact hA.preimage (measurable_id.add_const _)
  refine le_antisymm ?_ (measure_le_translate_of_dense hU hT h t hA hAU ht)
  simpa only [he] using measure_le_translate_of_dense hU hT h (-t) hm ht (he.subset.trans hAU)

private theorem measure_mul_volume_eq_lintegral (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ A * volume B = ∫⁻ t : ℂ, μ (A ∩ (fun z ↦ z + t) ⁻¹' B) := by
  have hp := measurePreserving_prod_add μ volume
  rw [← Measure.prod_prod, ← hp.measure_preimage (hA.prod hB).nullMeasurableSet,
    Measure.prod_apply_symm (hp.measurable (hA.prod hB))]
  rfl

/-- A finite Borel measure locally invariant under a dense set of translations
agrees with area up to a common factor on an open set, in cross-multiplied form. -/
theorem localHaar (hU : IsOpen U) (hT : Dense T)
    (h : ∀ t ∈ T, ∀ A : Set ℂ, MeasurableSet A → A ⊆ U → (fun z ↦ z + t) '' A ⊆ U →
      μ ((fun z ↦ z + t) '' A) = μ A)
    (hA : MeasurableSet A) (hAU : A ⊆ U) (hB : MeasurableSet B) (hBU : B ⊆ U) :
    μ A * volume B = μ B * volume A := by
  rw [measure_mul_volume_eq_lintegral μ hA hB, measure_mul_volume_eq_lintegral μ hB hA,
    ← lintegral_neg_eq_self (fun t : ℂ ↦ μ (B ∩ (fun z ↦ z + t) ⁻¹' A))]
  apply lintegral_congr
  intro t
  have hm : MeasurableSet (A ∩ (fun z ↦ z + t) ⁻¹' B) :=
    hA.inter (hB.preimage (measurable_id.add_const t))
  rw [← measure_translate_of_dense hU hT h t hm (inter_subset_left.trans hAU) (by
    rw [image_inter_preimage]
    exact inter_subset_right.trans hBU)]
  rw [image_inter_preimage, image_add_right, inter_comm]

end TDCSG
