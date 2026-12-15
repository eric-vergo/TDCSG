/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarTriangleGeometry
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# A three-point obstruction invisible to pairs

At the explicit radius the triangle in chart zero occurs once. Every
occupied pair transfers with bounded gaps to every eligible chart.
-/

public section

open Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Walls.StarModel.StarTriangle

local notation "T" => seedThreshold 5

theorem radius_sq : radius ^ 2 = (325 + 37 * φ) / 16 := by
  unfold radius
  linear_combination Real.goldenRatio_sq / 16

/-- The squared radius lies in the fifth cyclotomic field but is not
integral over the integers. -/
theorem not_integral_sq : ¬ IsIntegral ℤ ((radius : ℂ) ^ 2) := by
  intro h
  let x := (radius : ℂ) ^ 2
  have he : (116281 / 16 : ℂ) = 687 * x - 16 * x ^ 2 := by
    have hx : x = (325 + 37 * (φ : ℂ)) / 16 := by
      dsimp [x]
      exact_mod_cast radius_sq
    have hφ : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
    rw [hx]
    linear_combination (1369 / 16 : ℂ) * hφ
  have hi : IsIntegral ℤ (116281 / 16 : ℂ) := by
    rw [he]
    exact ((isIntegral_intCast (R := ℤ) (B := ℂ) 687).mul h).sub
      ((isIntegral_intCast (R := ℤ) (B := ℂ) 16).mul (h.pow 2))
  obtain ⟨a, ha⟩ := hi.mem_range_ratCast_iff.mp ⟨116281 / 16, by norm_num⟩
  have hq : (a : ℚ) = 116281 / 16 := Rat.cast_injective (α := ℂ) (by simpa using ha)
  have hmul : (a : ℚ) * 16 = 116281 := by linarith
  have hz : a * 16 = 116281 := by exact_mod_cast hmul
  omega

theorem no_pair (a : Label) : ¬ PairPrice a radius :=
  fun h ↦ not_integral_sq (h.integral_sq necklace_lt_radius)

/-- The least possible number of labels attaining this radius is exactly three. -/
theorem least_size :
    IsLeast {n : ℕ | ∃ A : Set Label, A.Finite ∧ A.ncard = n ∧
      (∀ a ∈ A, weight a = 0) ∧ IsLeast (placementRadii A) radius} 3 := by
  refine ⟨⟨triangle, triangle_finite, triangle_ncard, triangle_weights, triangle_minimum⟩, ?_⟩
  rintro _ ⟨A, hf, rfl, -, hm⟩
  exact three_le_ncard_of_not_integral necklace_lt_radius not_integral_sq hf hm

/-- The three requested points in chart zero occur only at shift zero. -/
theorem unique_occurrence : labelOccurrences triangle (sample seed 0 radius) = {0} := by
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  ext t
  constructor
  · intro ht
    have hm := ht 0 (by simp [triangle])
    rw [h₀, zero_add] at hm
    obtain ⟨b, hb, rfl, -⟩ := hm
    have he : seed + 2 * proj b = seed := by
      apply (placement_iff _).mp
      intro a ha
      have hba : weight (b + a) = 0 := by rw [map_add, hb, triangle_weights a ha, add_zero]
      rw [← endpoint_zero_index seed b, ← endpoint_add,
        ← internal_mem_sample_iff critical_lt_radius threshold_seed.le 0 hba,
        internal_add, add_comm]
      exact ht a ha
    rw [add_eq_left] at he
    exact (internal_eq_zero_iff_proj_eq_zero _).mpr
      ((mul_eq_zero.mp he).resolve_left (by norm_num))
  · rintro (rfl : t = 0) a ha
    rw [add_zero, internal_mem_sample_iff critical_lt_radius threshold_seed.le 0
      (triangle_weights a ha), endpoint_zero_index]
    exact (placement_iff seed).mpr rfl a ha

theorem exceptional : Exceptional radius ∧ ∀ a, ¬ PairPrice a radius :=
  ⟨(exceptional_iff_minimum critical_lt_radius).mpr
    ⟨triangle, triangle_finite, ⟨0, by simp [triangle]⟩, triangle_weights, triangle_minimum⟩,
    no_pair⟩

/-- For the same sample all positive pair tests have bounded gaps, yet
a set of three occupied sites has just one occurrence. -/
theorem pair_gap :
    let S := sample seed 0 radius
    ¬ IsRepetitive S ∧
      (∀ u ∈ S, ∀ v ∈ S, RelativelyDense {t | u + t ∈ S ∧ v + t ∈ S}) ∧
      ∃ P ⊆ S, P.ncard = 3 ∧ {t : ℂ | ∀ u ∈ P, u + t ∈ S} = {0} := by
  let S := sample seed 0 radius
  have ho : (0 : ℂ) ∈ labelOccurrences triangle S :=
    unique_occurrence.symm ▸ mem_singleton 0
  have hf : (labelOccurrences triangle S).Finite :=
    unique_occurrence.symm ▸ finite_singleton 0
  refine ⟨not_repetitive_of_finite_labelOccurrences triangle_finite ⟨0, ho⟩ hf,
    fun _ hu _ hv ↦ pair_recurrence necklace_lt_radius not_integral_sq
      threshold_seed.le threshold_seed.le 0 hu hv,
    internal '' triangle, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simpa using ho a ha
  · have hi : InjOn internal triangle := fun a ha b hb h ↦
      eq_of_weight_internal ((triangle_weights a ha).trans (triangle_weights b hb).symm) h
    rw [hi.ncard_image, triangle_ncard]
  · simpa only [S, labelOccurrences, forall_mem_image] using unique_occurrence

end TDCSG.Walls.StarModel.StarTriangle
