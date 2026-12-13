/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PentagonStar

/-!
# Four pentagonal windows from the switch limit
-/

@[expose] public section

open Complex
open scoped goldenRatio Pointwise

namespace TDCSG.Five.Label

/-- The physical projection of a fixed weight layer with a scaled, shifted pentagon test. -/
def pentagonLayer (n : ℤ) (c u : ℂ) : Set ℂ :=
  {z | ∃ a : Label, weight a = n ∧ proj a = z ∧
    internal a + u ∈ c • convexHull ℝ (Set.range dir)}

/-- The closed four-window Penrose model set with internal displacement `u`. -/
def penroseWindow (u : ℂ) : Set ℂ :=
  {z | ∃ a : Label, proj a = z ∧
    ((weight a = 1 ∧ internal a + u ∈ convexHull ℝ (Set.range dir)) ∨
      (weight a = 2 ∧ internal a + u ∈ (-(φ : ℂ)) • convexHull ℝ (Set.range dir)) ∨
      (weight a = -2 ∧ internal a + u ∈ (φ : ℂ) • convexHull ℝ (Set.range dir)) ∨
      (weight a = -1 ∧ internal a + u ∈ (-1 : ℂ) • convexHull ℝ (Set.range dir)))}

private theorem proj_const (m : ℤ) : proj (fun _ ↦ m : Label) = 0 := by
  have hs : ∑ i : Fin 5, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  rw [proj_apply, ← Finset.mul_sum, hs, mul_zero]

/-- The adjacent shifts satisfy the golden relation modulo the constant labels. -/
theorem goldenStep_sq_add (a : Label) :
    goldenStep (goldenStep a) + goldenStep a = a + (fun _ ↦ weight a : Label) := by
  apply eq_of_weight_proj
  · simp [weight_goldenStep, weight_apply (fun _ ↦ weight a : Label)]
    omega
  rw [map_add, map_add, proj_const, add_zero, proj_goldenStep, proj_goldenStep a]
  have h : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  linear_combination proj a * h

/-- The image of the weight-one layer under the golden step is the weight-two layer. -/
theorem exists_weight_one_goldenStep_iff {b : Label} :
    (∃ a : Label, weight a = 1 ∧ goldenStep a = b) ↔ weight b = 2 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp [weight_goldenStep, ha]
  · intro hb
    refine ⟨b + goldenStep b - (fun _ ↦ 1 : Label), ?_, ?_⟩
    · simp [weight_goldenStep, hb, weight_apply (fun _ ↦ 1 : Label)]
    · have h := goldenStep_sq_add b
      rw [hb, add_comm (goldenStep (goldenStep b))] at h
      rw [map_sub, map_add, h]
      have hc : goldenStep (fun _ ↦ 1 : Label) = (fun _ ↦ 2 : Label) := by
        funext i
        norm_num [goldenStep_apply]
      rw [hc, add_sub_cancel_right]

/-- The golden step gives a bijection from weight one to weight two. -/
theorem goldenStep_bijOn_weight_one :
    Set.BijOn goldenStep {a : Label | weight a = 1} {b : Label | weight b = 2} := by
  refine ⟨fun a ha ↦ exists_weight_one_goldenStep_iff.mp ⟨a, ha, rfl⟩, ?_,
    fun _ hb ↦ exists_weight_one_goldenStep_iff.mpr hb⟩
  intro a ha b hb he
  apply eq_of_weight_proj (ha.trans hb.symm)
  have hc : (φ : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr Real.one_lt_goldenRatio.ne' : φ - 1 ≠ 0)
  apply mul_left_cancel₀ hc
  rw [← proj_goldenStep, ← proj_goldenStep, he]

/-- The four windows can be considered as separate weight layers. -/
theorem penroseWindow_eq_layers (u : ℂ) :
    penroseWindow u =
      pentagonLayer 1 1 u ∪ pentagonLayer 2 (-φ) u ∪
      pentagonLayer (-2) φ u ∪ pentagonLayer (-1) (-1) u := by
  ext z
  simp only [penroseWindow, pentagonLayer, Set.mem_ofPred_eq, Set.mem_union, one_smul,
    and_or_left, exists_or, and_left_comm, or_assoc]

private theorem pentagonLayer_transport (f : Label → Label) {n : ℤ} {p c : ℂ}
    (hc : c ≠ 0) (hw : ∀ a, weight a = 1 → weight (f a) = n)
    (hs : ∀ b, weight b = n → ∃ a, weight a = 1 ∧ f a = b)
    (hp : ∀ a, proj (f a) = p * proj a) (hi : ∀ a, internal (f a) = c * internal a)
    (u : ℂ) : pentagonLayer n c u = p • shiftedPentagon (u / c) := by
  have h (a : Label) : internal (f a) + u = c * (internal a + u / c) := by
    rw [hi, mul_add, mul_comm c (u / c), div_mul_cancel₀ _ hc]
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨b, hb, rfl, hz⟩
    obtain ⟨a, ha, rfl⟩ := hs b hb
    rw [Set.mem_smul_set] at hz
    obtain ⟨w, hw, he⟩ := hz
    refine ⟨proj a, ⟨a, ha, rfl, ?_⟩, (hp a).symm⟩
    change c * w = internal (f a) + u at he
    rw [h] at he
    rwa [← mul_left_cancel₀ hc he]
  · rintro ⟨_, ⟨a, ha, rfl, hz⟩, rfl⟩
    refine ⟨f a, hw a ha, hp a, ?_⟩
    exact Set.mem_smul_set.mpr ⟨_, hz, (h a).symm⟩

/-- The closed four-window model set is a union of scaled five-neighbor sets. -/
theorem penroseWindow_eq_fiveNeighbors (u : ℂ) :
    penroseWindow u =
      fiveNeighbors (shiftedSwitchLimit u) ∪
      (((φ : ℂ) - 1) • fiveNeighbors (shiftedSwitchLimit (-u / φ))) ∪
      ((-((φ : ℂ) - 1)) • fiveNeighbors (shiftedSwitchLimit (u / φ))) ∪
      ((-1 : ℂ) • fiveNeighbors (shiftedSwitchLimit (-u))) := by
  have hφ : (φ : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  have h₁ : pentagonLayer 1 1 u = shiftedPentagon u := by simp [pentagonLayer, shiftedPentagon]
  have h₂ := pentagonLayer_transport goldenStep (neg_ne_zero.mpr hφ)
    (fun a ha ↦ by simp [weight_goldenStep, ha])
    (fun _ ↦ exists_weight_one_goldenStep_iff.mpr) proj_goldenStep internal_goldenStep u
  have h₃ := pentagonLayer_transport (fun a ↦ -goldenStep a)
    (n := -2) (p := -((φ : ℂ) - 1)) hφ
    (fun a ha ↦ by simp [weight_goldenStep, ha])
    (fun b hb ↦ by
      obtain ⟨a, ha, he⟩ := exists_weight_one_goldenStep_iff.mpr
        (show weight (-b) = 2 by simp [hb])
      exact ⟨a, ha, by rw [he, neg_neg]⟩)
    (fun a ↦ by rw [map_neg, proj_goldenStep, neg_mul])
    (fun a ↦ by rw [internal_neg, internal_goldenStep, neg_mul, neg_neg]) u
  have h₄ := pentagonLayer_transport (fun a ↦ -a)
    (n := -1) (p := -1) (by norm_num : (-1 : ℂ) ≠ 0)
    (fun a ha ↦ by simp [ha])
    (fun b hb ↦ ⟨-b, by simp [hb], neg_neg _⟩)
    (fun a ↦ by simp) (fun a ↦ by simp [internal_neg]) u
  rw [penroseWindow_eq_layers, h₁, h₂, h₃, h₄]
  simp only [div_neg, neg_div, div_one, fiveNeighbors_shiftedSwitchLimit]


end TDCSG.Five.Label

end
