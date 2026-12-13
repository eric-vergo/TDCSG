/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Decagon

/-!
# A patch with only one occurrence

The ten signed adjacent roots project to ten distinct points of the closed model set.
A translate of even the five positively oriented points lies in the set only for the
zero translation.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate Real

namespace TDCSG.Five.Label

private theorem re_dir_bounds (i : Fin 5) : -φ / 2 ≤ (dir i).re ∧ (dir i).re ≤ 1 := by
  have h := Real.one_lt_goldenRatio
  have h' := Real.goldenRatio_lt_two
  by_cases hi : i = 0
  · rw [hi, dir_zero, one_re]
    constructor <;> linarith
  rcases re_dir_of_ne_zero hi with e | e <;> constructor <;> linarith

private theorem root_component (i j k : Fin 5) :
    (internal (basis i - basis j) * conj (dir k)).re =
      (dir (i + i - k)).re - (dir (j + j - k)).re := by
  rw [internal_sub, internal_basis, internal_basis, sq, sq, ← dir_add, ← dir_add, sub_mul,
    dir_mul_conj_dir, dir_mul_conj_dir, sub_re]

/-- The internal projection of each adjacent root saturates two neighboring faces. -/
theorem adjacent_root_faces (i : Fin 5) :
    (internal (goldenRoot 0 i) * conj (dir (i + i))).re = φ * √5 / 2 ∧
    (internal (goldenRoot 0 i) * conj (dir (i + 1 + (i + 1)))).re = -(φ * √5 / 2) := by
  change (internal (basis i - basis (i + 1)) * _).re = _ ∧
    (internal (basis i - basis (i + 1)) * _).re = _
  have h : i + 1 + (i + 1) - (i + i) = 2 := by revert i; decide
  have h' : i + i - (i + 1 + (i + 1)) = 3 := by revert i; decide
  rw [root_component, root_component, sub_self, sub_self, h, h', dir_zero, one_re,
    show dir 2 = zeta ^ 2 by rfl, show dir 3 = zeta ^ 3 by rfl, re_zeta_sq,
    re_zeta_pow_three, decagon_apothem]
  constructor <;> ring

/-- Every ordered difference of pentagon vertices belongs to the switch limit. -/
theorem proj_basis_sub_mem_switchLimit (i j : Fin 5) :
    proj (basis i - basis j) ∈ switchLimit := by
  rw [switchLimit_eq_decagon]
  refine ⟨_, by simp, rfl, fun k ↦ ?_⟩
  rw [root_component, decagon_apothem]
  obtain ⟨h₁, h₂⟩ := re_dir_bounds (i + i - k)
  obtain ⟨h₃, h₄⟩ := re_dir_bounds (j + j - k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem component_bound_of_mem {a : Label} (hw : weight a = 0)
    (hm : proj a ∈ switchLimit) (i : Fin 5) :
    |(internal a * conj (dir i)).re| ≤ φ * √5 / 2 := by
  rw [switchLimit_eq_decagon] at hm
  obtain ⟨b, hb, hp, hg⟩ := hm
  rw [← eq_of_weight_proj (hb.trans hw.symm) hp]
  exact hg i

/-- A translated pentagon touching the ten sides of a scaled window must be centered. -/
theorem eq_zero_of_scaled_components {a : Label} (hw : weight a = 0) (p : ℝ)
    (h : ∀ i j : Fin 5, |(internal a * conj (dir j)).re +
      p * (internal (goldenRoot 0 i) * conj (dir j)).re| ≤ p * (φ * √5 / 2)) :
    a = 0 := by
  funext i
  have hb (j : Fin 5) := abs_le.mp (h j (i + i))
  have h₁ := (hb i).2
  have h₂ := (hb (i - 1)).1
  have he := (adjacent_root_faces (i - 1)).2
  rw [sub_add_cancel] at he
  rw [(adjacent_root_faces i).1] at h₁
  rw [he, mul_neg] at h₂
  have hz : (internal a * conj (dir (i + i))).re = 0 := by linarith
  have hr := golden_residual_eq hw i
  rw [hz, mul_zero] at hr
  have heq : ((-a i - goldenStep a i : ℤ) : ℝ) + a i * φ = 0 := by
    push_cast
    linarith
  exact (eq_zero_of_add_mul_phi_eq_zero heq).2

/-- Centers of translates of the five oriented points are unique even on the label layer. -/
theorem eq_zero_of_adjacent_mem {a : Label} (hw : weight a = 0)
    (h : ∀ i, proj (a + goldenRoot 0 i) ∈ switchLimit) : a = 0 := by
  apply eq_zero_of_scaled_components hw 1
  intro i j
  have hb := component_bound_of_mem
    (by rw [map_add, hw, weight_goldenRoot, add_zero] : weight (a + goldenRoot 0 i) = 0)
    (h i) j
  simpa only [internal_add, add_mul, add_re, one_mul] using hb

/-- Only the untranslated oriented pentagon is present. The center need not be
assumed to belong to the pattern. -/
theorem adjacent_translate_iff (z : ℂ) :
    (∀ i, z + proj (goldenRoot 0 i) ∈ switchLimit) ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb, he, -⟩ := h 0
    let a := b - goldenRoot 0 0
    have hw : weight a = 0 := by simp [a, hb, weight_goldenRoot]
    have hp : proj a = z := by unfold a; rw [map_sub, he, add_sub_cancel_right]
    have ha := eq_zero_of_adjacent_mem hw fun i ↦ by rw [map_add, hp]; exact h i
    rw [← hp, ha, map_zero]
  · rintro rfl i
    rw [zero_add]
    exact proj_basis_sub_mem_switchLimit i (i + 1)

/-- Oriented adjacent root with the indicated sign. -/
def signedAdjacent (p : Bool × Fin 5) : Label :=
  if p.1 then goldenRoot 0 p.2 else -goldenRoot 0 p.2

/-- The ten physical points corresponding to the signed adjacent roots. -/
noncomputable def adjacentDecagon : Set ℂ := Set.range (fun p ↦ proj (signedAdjacent p))

theorem adjacentDecagon_ncard : adjacentDecagon.ncard = 10 := by
  have hinj : Function.Injective signedAdjacent := by unfold Function.Injective; decide
  have hw (p) : weight (signedAdjacent p) = 0 := by
    unfold signedAdjacent
    split <;> simp [weight_goldenRoot]
  have h : Function.Injective (fun p ↦ proj (signedAdjacent p)) := fun p q he ↦
    hinj (eq_of_weight_proj ((hw p).trans (hw q).symm) he)
  rw [adjacentDecagon, Set.ncard_range_of_injective h, Nat.card_eq_fintype_card]
  decide

/-- The ten-point configuration in the physical plane has just one occurrence. -/
theorem adjacentDecagon_translate_iff (z : ℂ) :
    (∀ w ∈ adjacentDecagon, z + w ∈ switchLimit) ↔ z = 0 := by
  constructor
  · intro h
    exact (adjacent_translate_iff z).mp (fun i ↦ h _ ⟨(true, i), rfl⟩)
  · rintro rfl _ ⟨⟨s, i⟩, rfl⟩
    rw [zero_add]
    cases s
    · change proj (-(basis i - basis (i + 1))) ∈ switchLimit
      rw [neg_sub]
      exact proj_basis_sub_mem_switchLimit _ _
    · exact proj_basis_sub_mem_switchLimit i (i + 1)

end TDCSG.Five.Label

end
