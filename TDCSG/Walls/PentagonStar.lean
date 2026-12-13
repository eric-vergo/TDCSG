/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PentagonHull

/-!
# Extracting a pentagonal window by five neighbors
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate Real

namespace TDCSG.Five.Label

/-- Centers whose five translates by the negatives of the unit directions belong to the set. -/
def fiveNeighbors (S : Set ℂ) : Set ℂ := {z | ∀ i : Fin 5, z - dir i ∈ S}

/-- Weight-zero points selected by the decagon test with internal displacement `u`. -/
def shiftedSwitchLimit (u : ℂ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧
    ∀ j : Fin 5, |((internal a + u) * conj (dir j)).re| ≤ φ * √5 / 2}

/-- Weight-one points selected by the pentagon test with internal displacement `u`. -/
def shiftedPentagon (u : ℂ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 1 ∧ proj a = z ∧ internal a + u ∈ convexHull ℝ (Set.range dir)}

private theorem component_le_one {z : ℂ} (hz : z ∈ convexHull ℝ (Set.range dir))
    (j : Fin 5) : (z * conj (dir j)).re ≤ 1 := by
  have hl : IsLinearMap ℝ (fun w : ℂ ↦ (w * conj (dir j)).re) :=
    ⟨fun x y ↦ by rw [add_mul, add_re],
      fun c x ↦ by rw [smul_mul_assoc, smul_re, smul_eq_mul]⟩
  have hs : Set.range dir ⊆ {w : ℂ | (w * conj (dir j)).re ≤ 1} := by
    rintro _ ⟨i, rfl⟩
    exact (component_dir_bounds i j).2
  exact convexHull_min hs (convex_halfSpace_le hl 1) hz

/-- The five translates of the closed decagon intersect in the regular pentagon. -/
theorem decagon_translates_iff {z : ℂ} :
    (∀ i j : Fin 5, |((z - dir i ^ 2) * conj (dir j)).re| ≤ φ * √5 / 2) ↔
      z ∈ convexHull ℝ (Set.range dir) := by
  simp only [sub_mul, sub_re, sq (dir _), ← dir_add, decagon_apothem]
  constructor
  · intro h
    refine mem_pentagon_iff.mpr fun j ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, i + i = j := (by decide : ∀ j : Fin 5, ∃ i, i + i = j) j
    have h' := (abs_le.mp (h i j)).1
    rw [hi, dir_mul_conj_dir, sub_self j, dir_zero, one_re] at h'
    linarith
  · intro hz i j
    obtain ⟨hl, hu⟩ := component_dir_bounds (i + i) j
    have hz₁ := mem_pentagon_iff.mp hz j
    have hz₂ := component_le_one hz j
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The five-neighbor condition recovers the weight-one pentagonal model set. -/
theorem fiveNeighbors_shiftedSwitchLimit (u : ℂ) :
    fiveNeighbors (shiftedSwitchLimit u) = shiftedPentagon u := by
  ext z
  change (∀ i : Fin 5, z - dir i ∈ shiftedSwitchLimit u) ↔
    ∃ a : Label, weight a = 1 ∧ proj a = z ∧ internal a + u ∈ convexHull ℝ (Set.range dir)
  constructor
  · intro h
    obtain ⟨b, hb, hp, -⟩ := h 0
    let a := b + basis 0
    have ha : weight a = 1 := by simp [a, hb]
    have hza : proj a = z := by simp [a, hp]
    refine ⟨a, ha, hza, decagon_translates_iff.mp fun i j ↦ ?_⟩
    obtain ⟨c, hc, hzc, hg⟩ := h i
    have he : c = a - basis i := eq_of_weight_proj
      (by simpa [ha] using hc) (by simpa [hza] using hzc)
    simpa only [he, internal_sub, internal_basis, sub_add_eq_add_sub] using hg j
  · rintro ⟨a, ha, hza, hz⟩ i
    refine ⟨a - basis i, by simp [ha], by simp [hza], fun j ↦ ?_⟩
    simpa only [internal_sub, internal_basis, sub_add_eq_add_sub] using
      decagon_translates_iff.mpr hz i j

/-- The switch limit determines the pentagonal model set at zero internal displacement. -/
theorem fiveNeighbors_switchLimit :
    fiveNeighbors switchLimit =
      {z | ∃ a : Label, weight a = 1 ∧ proj a = z ∧ internal a ∈ convexHull ℝ (Set.range dir)} := by
  have h : shiftedSwitchLimit 0 = switchLimit := by
    rw [switchLimit_eq_decagon]
    simp [shiftedSwitchLimit]
  simpa only [h, shiftedPentagon, add_zero] using fiveNeighbors_shiftedSwitchLimit 0


end TDCSG.Five.Label

end
