/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModelRepetition

/-!
# Transfer of exact patches between internal charts

Every repetitive chart at a given radius supplies patches to all the other
charts at that radius. A nonrepetitive chart contains a finite collection
of occupied sites that occurs in no repetitive chart.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r : ℝ} {x y : ℂ} {i j : Fin 5}

/-- Translation vectors matching a full closed observation disk from `A` in `B`. -/
def occurrences (A B : Set ℂ) (c : ℂ) (H : ℝ) : Set ℂ :=
  {t | ∀ z : ℂ, ‖z - c‖ ≤ H → (z ∈ A ↔ z + t ∈ B)}

@[simp] theorem occurrences_self (A : Set ℂ) (c : ℂ) (H : ℝ) :
    occurrences A A c H = patchReturns A c H := rfl

/-- The target may be singular and may have a different seed and rotation index. -/
theorem relativelyDense_occurrences (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (hs : IsRepetitive (sample x i r)) (j : Fin 5) (c : ℂ) (H : ℝ) :
    RelativelyDense (occurrences (sample x i r) (sample y j r) c H) := by
  obtain ⟨U, ho, hn, h⟩ := ((repetitive_iff_joint hr hx i).mp hs).open_shifts (H + ‖c‖)
  let d := endpoint y j 0 - endpoint x i 0
  have hc : Continuous fun v ↦ d + v := continuous_const.add continuous_id
  obtain ⟨v, hv⟩ := hn
  apply (relativelyDense_internal (ho.preimage hc) ⟨v - d, by simpa using hv⟩).mono
  rintro _ ⟨b, hb, rfl, hu⟩ z hz
  have hn : ‖z‖ ≤ H + ‖c‖ := by linarith [norm_sub_norm_le z c]
  have hm (a : Label) (ha : weight a = 0) (he : internal a = z) :
      z ∈ sample x i r ↔ z + internal b ∈ sample y j r := by
    have hw : weight (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
    have hpos : endpoint y j (a + b) = endpoint x i a + (d + 2 * proj b) := by
      unfold d
      rw [endpoint_add, endpoint_zero, endpoint_zero, endpoint, endpoint]
      ring
    rw [← he, ← internal_add, internal_mem_sample_iff hr hx i ha,
      internal_mem_sample_iff hr hy j hw, hpos]
    exact h _ hu _ ha (by rwa [he])
  constructor
  · rintro ⟨a, ha, he, hh⟩
    exact (hm a ha he.symm).mp ⟨a, ha, he, hh⟩
  · rintro ⟨a, ha, he, hh⟩
    exact (hm (a - b) (by rw [map_sub, ha, hb, sub_zero])
      (by rw [internal_sub, ← he, add_sub_cancel_right])).mpr ⟨a, ha, he, hh⟩

/-- Bounded gaps persist when only a finite list of occupied sites is requested. -/
theorem relativelyDense_copies (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (hs : IsRepetitive (sample x i r)) (j : Fin 5) {P : Set ℂ}
    (hp : P ⊆ sample x i r) (hf : P.Finite) :
    RelativelyDense {t : ℂ | ∀ z ∈ P, z + t ∈ sample y j r} := by
  obtain ⟨B, hB⟩ := hf.isBounded.exists_norm_le
  apply (relativelyDense_occurrences hr hx hy hs j 0 B).mono
  intro t ht z hz
  exact (ht z (by simpa using hB z hz)).mp (hp hz)

/-- A single finite witness separates the exceptional chart from every
repetitive chart of every infinite seed at this radius. -/
theorem missing_from_repetitive (hr : R < r) (hx : T x ≤ r)
    (hs : ¬ IsRepetitive (sample x i r)) :
    ∃ P ⊆ sample x i r, P.Finite ∧ P.Nonempty ∧
      (∀ t : ℂ, (∀ z ∈ P, z + t ∈ sample x i r) → t = 0) ∧
      ∀ y : ℂ, T y ≤ r → ∀ j, IsRepetitive (sample y j r) →
        ¬ ∃ t : ℂ, ∀ z ∈ P, z + t ∈ sample y j r := by
  obtain ⟨P, hp, hf, hn, h₀⟩ := unique_positive_pattern hr hx
    (fun hj ↦ hs (hj.repetitive hr hx))
  refine ⟨P, hp, hf, hn, h₀, ?_⟩
  rintro y hy j ht ⟨t, hm⟩
  have hp' : (fun u ↦ u + t) '' P ⊆ sample y j r := image_subset_iff.mpr hm
  obtain ⟨B, _, hB⟩ := relativelyDense_copies hr hy hx ht i hp' (hf.image _)
  obtain ⟨v, hv, hd⟩ := hB (((B + 1 : ℝ) : ℂ) - t)
  have he := h₀ (t + v) fun z hz ↦ by
    rw [← add_assoc]
    exact hv _ ⟨z, hz, rfl⟩
  rw [sub_sub, he, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hd
  linarith [le_abs_self (B + 1)]

/-- Testing inclusion of finite collections of occupied sites in one repetitive
chart already decides repetitivity of the source. -/
theorem repetitive_iff_copies (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (ht : IsRepetitive (sample y j r)) :
    IsRepetitive (sample x i r) ↔ ∀ P ⊆ sample x i r, P.Finite →
      ∃ t : ℂ, ∀ z ∈ P, z + t ∈ sample y j r := by
  constructor
  · intro hs P hp hf
    obtain ⟨_, _, h⟩ := relativelyDense_copies hr hx hy hs j hp hf
    obtain ⟨t, hm, -⟩ := h 0
    exact ⟨t, hm⟩
  · intro h
    by_contra hs
    obtain ⟨P, hp, hf, -, -, he⟩ := missing_from_repetitive hr hx hs
    exact he y hy j ht (h _ hp hf)

end TDCSG.Walls.StarModel

end
