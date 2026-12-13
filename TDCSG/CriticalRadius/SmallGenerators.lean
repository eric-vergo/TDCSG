/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTileConverse
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Cardinality

/-!
# Proper integer heights for small generating sets

Any two complex vectors lie in a subgroup with an integer height proper jointly with
the norm. The same holds for three vectors unless they lie on a common real line.
-/

@[expose] public section

open Complex Set

namespace TDCSG.CriticalRadius

variable {D : Set ℂ}

/-- A lattice is contained in a group with a proper integer height. Choose an extra
generator outside the countably many possible rational combinations of the two vectors. -/
private theorem exists_height_of_nonparallel {v w : ℂ} (hdet : determinant v w ≠ 0) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧ v ∈ H ∧ w ∈ H := by
  let f (x : ℕ × ℤ × ℤ) := ((x.2.1 • v + x.2.2 • w) / (x.1 : ℂ)).re
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ range f := by
    by_contra! h
    exact Cardinal.not_countable_real ((countable_range f).mono fun x _ ↦ h x)
  have hne (k : ℕ) (hk : 0 < k) (i j : ℤ) : k • (r : ℂ) ≠ i • v + j • w := by
    intro he
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    apply hr
    refine ⟨(k, i, j), ?_⟩
    change ((i • v + j • w) / (k : ℂ)).re = r
    rw [← he, nsmul_eq_mul, mul_div_cancel_left₀ _ hk', ofReal_re]
  obtain ⟨H, h, hp, hv, hw, _⟩ := exists_addSubgroup_with_proper_height hdet hne
  exact ⟨H, h, hp, hv, hw⟩

/-- A third vector of finite order modulo a lattice belongs to a rescaled lattice. -/
private theorem exists_height_of_three {v w : ℂ} (hdet : determinant v w ≠ 0) (d : ℂ) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  by_cases hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w
  · exact exists_addSubgroup_with_proper_height hdet hne
  push Not at hne
  obtain ⟨k, hk, i, j, he⟩ := hne
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let t := (k : ℝ)⁻¹
  have hdet' : determinant (t • v) (t • w) ≠ 0 := by
    rw [show determinant (t • v) (t • w) = t ^ 2 * determinant v w by
      simp only [determinant, smul_re, smul_im, smul_eq_mul]
      ring]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hk')) hdet
  obtain ⟨H, h, hp, hv, hw⟩ := exists_height_of_nonparallel hdet'
  have hcancel (z : ℂ) : k • (t • z) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk', one_smul]
  have hmem (z : ℂ) (hz : t • z ∈ H) : z ∈ H := hcancel z ▸ H.nsmul_mem hz k
  refine ⟨H, h, hp, hmem v hv, hmem w hw, ?_⟩
  rw [← hcancel d, smul_comm k, he, smul_add, smul_comm t i, smul_comm t j]
  exact H.add_mem (H.zsmul_mem hv i) (H.zsmul_mem hw j)

private theorem exists_height_of_pair_and_remainder {v w : ℂ} (hdet : determinant v w ≠ 0)
    (hf : D.Finite) (hrest : (D \ {v, w}).ncard ≤ 1) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧ D ⊆ H := by
  obtain ⟨d, hd⟩ : ∃ d, D \ {v, w} ⊆ {d} := by
    rcases (ncard_le_one_iff_eq hf.sdiff).1 hrest with he | ⟨d, he⟩
    · exact ⟨0, he ▸ empty_subset _⟩
    · exact ⟨d, he.subset⟩
  obtain ⟨H, h, hp, hv, hw, hd'⟩ := exists_height_of_three hdet d
  refine ⟨H, h, hp, fun z hz ↦ ?_⟩
  by_cases h : z ∈ ({v, w} : Set ℂ)
  · exact pair_subset_iff.2 ⟨hv, hw⟩ h
  exact singleton_subset_iff.2 hd' (hd ⟨hz, h⟩)

/-- Any two vectors are contained in a subgroup with a proper integer height. -/
theorem exists_proper_height_of_ncard_le_two (hf : D.Finite) (hD : D.ncard ≤ 2) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧ D ⊆ H := by
  obtain ⟨v, hv, hrest⟩ : ∃ v : ℂ, v ≠ 0 ∧ (D \ {v}).ncard ≤ 1 := by
    by_cases h : ∃ z ∈ D, z ≠ 0
    · obtain ⟨v, hv, hv0⟩ := h
      refine ⟨v, hv0, ?_⟩
      rw [ncard_sdiff_singleton_of_mem hv]
      omega
    push Not at h
    refine ⟨1, one_ne_zero, (ncard_le_one_iff hf.sdiff).2 ?_⟩
    exact fun ha hb ↦ (h _ ha.1).trans (h _ hb.1).symm
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (normSq_pos.2 hv).ne'
  apply exists_height_of_pair_and_remainder hdet hf
  exact (ncard_le_ncard (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_insert _ _)))
    hf.sdiff).trans hrest

/-- A set of at most three vectors lies in a subgroup with a proper integer height
or in a real line through the origin. -/
theorem exists_proper_height_or_line_of_ncard_le_three (hf : D.Finite) (hD : D.ncard ≤ 3) :
    (∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧ D ⊆ H) ∨
    ∃ V : ℂ, ‖V‖ = 1 ∧ ∀ z ∈ D, (z / V).im = 0 := by
  by_cases h : ∃ v ∈ D, ∃ w ∈ D, determinant v w ≠ 0
  · obtain ⟨v, hv, w, hw, hdet⟩ := h
    have hne : v ≠ w := by
      rintro rfl
      exact hdet (by simp [determinant, mul_comm])
    left
    apply exists_height_of_pair_and_remainder hdet hf
    rw [ncard_sdiff (pair_subset_iff.2 ⟨hv, hw⟩), ncard_pair hne]
    omega
  right
  push Not at h
  by_cases hzero : ∃ z ∈ D, z ≠ 0
  · obtain ⟨v, hv, hv0⟩ := hzero
    refine ⟨v / (‖v‖ : ℂ), ?_, fun z hz ↦ ?_⟩
    · rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hv0)]
    have hz' : (z / v).im = 0 := by
      have he := h v hv z hz
      unfold determinant at he
      rw [div_im, ← sub_div, mul_comm z.im, mul_comm z.re, (mul_eq_zero.mp he).resolve_left
        two_ne_zero, zero_div]
    rw [div_div_eq_mul_div, mul_comm z, mul_div_assoc, mul_im, ofReal_im, hz']
    simp
  push Not at hzero
  exact ⟨1, norm_one, fun z hz ↦ by simp [hzero z hz]⟩

end TDCSG.CriticalRadius

end
