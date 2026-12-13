/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WindowGauge

/-!
# The internal decagon

On the weight-zero layer, labelGauge a is the internal gauge of internal a.
Its sublevel at 2 (2 + (φ − 1)) consists exactly of the points satisfying
|Re (z ζ⁻ⁱ)| ≤ φ √5 / 2 for each i : Fin 5.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate Real

namespace TDCSG.Five.Label

/-- Sum of absolute components along the five pentagon radii, in switch units. -/
noncomputable def internalGauge (z : ℂ) : ℝ :=
  2 / √5 * ∑ i, |(z * conj (dir i)).re|

private theorem re_internal_zero (a : Label) (hw : weight a = 0) :
    2 * (internal a).re = √5 * ((φ - 1) * (a 0 : ℝ) - (goldenStep a 0 : ℝ)) := by
  have hw' : (a 0 : ℝ) + a 1 + a 2 + a 3 + a 4 = 0 := by
    rw [weight_apply, Fin.sum_univ_five] at hw
    exact_mod_cast hw
  change 2 * (∑ i, (a i : ℂ) * dir i ^ 2).re = _
  simp_rw [sq (dir _), ← dir_add]
  rw [re_sum, Fin.sum_univ_five, goldenStep_apply, zero_add, zero_add]
  simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero, Int.cast_add]
  rw [zero_add, dir_zero, one_re,
    show dir (1 + 1) = zeta ^ 2 by rfl, re_zeta_sq,
    show dir (2 + 2) = zeta ^ 4 by rfl, re_zeta_pow_four,
    show dir (3 + 3) = zeta by change zeta ^ 1 = zeta; rw [pow_one], re_zeta,
    show dir (4 + 4) = zeta ^ 3 by rfl, re_zeta_pow_three,
    show √5 = 2 * φ - 1 by rw [Real.goldenRatio]; ring]
  linear_combination ((φ - 1) * hw') - 2 * (a 0 : ℝ) * Real.goldenRatio_sq

/-- A single residual coordinate is a rescaled internal component. -/
theorem golden_residual_eq {a : Label} (hw : weight a = 0) (j : Fin 5) :
    (φ - 1) * (a j : ℝ) - (goldenStep a j : ℝ) =
      2 / √5 * (internal a * conj (dir (j + j))).re := by
  have h := re_internal_zero (fun i ↦ a (i + j)) ((weight_shift a j).trans hw)
  rw [← internal_mul_conj_dir, goldenStep_apply, zero_add, zero_add, zero_add, add_comm 1 j,
    add_comm 4 j] at h
  rw [dir_add, map_mul, ← sq, goldenStep_apply, div_mul_eq_mul_div, h,
    mul_div_cancel_left₀ _ (by positivity : √5 ≠ 0)]

/-- On the root lattice the limiting switch gauge depends only on the internal plane. -/
theorem labelGauge_eq_internalGauge {a : Label} (hw : weight a = 0) :
    labelGauge a = internalGauge (internal a) := by
  unfold labelGauge internalGauge
  simp_rw [golden_residual_eq hw, abs_mul, abs_of_pos (by positivity : 0 < 2 / √5)]
  rw [← Finset.mul_sum]
  congr 1
  let e : Fin 5 ≃ Fin 5 :=
    ⟨fun i ↦ i + i, fun i ↦ i + i + i, by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  exact Equiv.sum_comp e (fun i ↦ |(internal a * conj (dir i)).re|)

private theorem sum_abs_iff (f : Fin 5 → ℝ) (hf : ∑ i, f i = 0) (r : ℝ) :
    ∑ i, |f i| ≤ r ↔ ∀ s : Finset (Fin 5), s.card ≤ 2 → 2 * |∑ i ∈ s, f i| ≤ r := by
  have hc (s : Finset (Fin 5)) : |∑ i ∈ sᶜ, f i| = |∑ i ∈ s, f i| := by
    rw [eq_neg_of_add_eq_zero_left ((Finset.sum_compl_add_sum s f).trans hf), abs_neg]
  constructor
  · intro h s _
    have ht := add_le_add (Finset.abs_sum_le_sum_abs f s) (Finset.abs_sum_le_sum_abs f sᶜ)
    rw [hc, Finset.sum_add_sum_compl, ← two_mul] at ht
    exact ht.trans h
  · intro h
    let s := Finset.univ.filter (fun i ↦ 0 ≤ f i)
    have hs : 2 * |∑ i ∈ s, f i| ≤ r := by
      by_cases hb : s.card ≤ 2
      · exact h s hb
      rw [← hc]
      apply h
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have he : 2 * ∑ i ∈ s, f i = ∑ i, |f i| := by
      unfold s
      rw [Finset.sum_filter, Finset.mul_sum,
        ← show (∑ i, |f i|) + ∑ i, f i = ∑ i, |f i| by rw [hf, add_zero],
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [abs_of_nonneg hi, two_mul]
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
    rw [← he]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans hs

private noncomputable def component (z : ℂ) (i : Fin 5) : ℝ := (z * conj (dir i)).re

private theorem component_sum (z : ℂ) : ∑ i, component z i = 0 := by
  have h : ∑ i, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  unfold component
  rw [← re_sum, ← Finset.mul_sum, ← map_sum, h, map_zero, mul_zero, zero_re]

private theorem component_pair (z : ℂ) (i j k : Fin 5) (c : ℝ) (hc : dir j + dir k = c) :
    component z (i + j) + component z (i + k) = c * component z i := by
  unfold component
  rw [← add_re, ← mul_add, ← map_add, dir_add, dir_add, ← mul_add, hc, map_mul,
    conj_ofReal, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_comm]

private theorem component_adjacent (z : ℂ) (i : Fin 5) :
    |component z (i + 2) + component z (i + 3)| = φ * |component z i| := by
  have h : dir 2 + dir 3 = ((-φ : ℝ) : ℂ) := by
    rw [ofReal_neg]
    exact zeta_sq_add_zeta_cube
  rw [component_pair z i 2 3 (-φ) h, abs_mul, abs_neg, abs_of_pos Real.goldenRatio_pos]

private theorem component_diagonal (z : ℂ) (i : Fin 5) :
    |component z (i + 1) + component z (i + 4)| ≤ φ * |component z i| := by
  have h : dir 1 + dir 4 = ((φ - 1 : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one, show dir 1 = zeta by simp [dir]]
    exact zeta_add_zeta_pow_four
  rw [component_pair z i 1 4 (φ - 1) h, abs_mul,
    abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (abs_nonneg _)

private theorem component_bound_iff (z : ℂ) (r : ℝ) :
    ∑ i, |component z i| ≤ r ↔ ∀ i, 2 * (φ * |component z i|) ≤ r := by
  rw [sum_abs_iff _ (component_sum z)]
  constructor
  · intro h i
    have hne : i + 2 ≠ i + 3 := by simp
    rw [← component_adjacent]
    simpa [hne] using h {i + 2, i + 3} (by simp [hne])
  · intro h s hs
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with he | he | he
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, abs_zero, mul_zero]
      exact (mul_nonneg (by norm_num) (mul_nonneg Real.goldenRatio_pos.le
        (abs_nonneg _))).trans (h 0)
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he
      rw [Finset.sum_singleton]
      exact (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (abs_nonneg _) Real.one_lt_goldenRatio.le)
        (by norm_num : (0 : ℝ) ≤ 2)).trans (h i)
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp he
      rw [Finset.sum_pair hij]
      have cases : ∀ x y : Fin 5, x ≠ y → ∃ k : Fin 5,
          (x = k + 2 ∧ y = k + 3) ∨ (y = k + 2 ∧ x = k + 3) ∨
          (x = k + 1 ∧ y = k + 4) ∨ (y = k + 1 ∧ x = k + 4) := by decide
      obtain ⟨k, hk⟩ := cases i j hij
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) (h k)
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (component_adjacent z k).le
      · rw [add_comm]; exact (component_adjacent z k).le
      · exact component_diagonal z k
      · rw [add_comm]; exact component_diagonal z k

/-- The gauge is a maximum of ten linear forms with equally spaced unit normals. -/
theorem internalGauge_le_iff {z : ℂ} {r : ℝ} :
    internalGauge z ≤ r ↔ ∀ i : Fin 5, 4 * φ / √5 * |(z * conj (dir i)).re| ≤ r := by
  have hp : 0 < 2 / √5 := by positivity
  change 2 / √5 * (∑ i, |component z i|) ≤ r ↔ _
  rw [← le_div_iff₀' hp, component_bound_iff z]
  apply forall_congr'
  intro i
  rw [le_div_iff₀' hp, component]
  ring_nf

theorem decagon_apothem : φ * √5 / 2 = 1 + φ / 2 := by
  rw [show √5 = 2 * φ - 1 by rw [Real.goldenRatio]; ring]
  linarith [Real.goldenRatio_sq]

/-- The limiting window is a closed regular decagon of apothem φ √5 / 2. -/
theorem internalGauge_le_budget_iff {z : ℂ} :
    internalGauge z ≤ 2 * (2 + (φ - 1)) ↔
      ∀ i : Fin 5, |(z * conj (dir i)).re| ≤ φ * √5 / 2 := by
  have hp : 0 < 4 * φ / √5 := by have := Real.goldenRatio_pos; positivity
  have he : 2 * (2 + (φ - 1)) = 4 * φ / √5 * (φ * √5 / 2) := by
    field_simp [Real.goldenRatio_pos]
    nlinarith [Real.goldenRatio_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [internalGauge_le_iff, he]
  exact forall_congr' fun _ ↦ mul_le_mul_iff_right₀ hp

/-- The switch limit is the model set selected by the internal gauge. -/
theorem switchLimit_eq_internalGauge :
    switchLimit = {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      internalGauge (internal a) ≤ 2 * (2 + (φ - 1))} := by
  ext z
  simp only [switchLimit, Set.mem_ofPred_eq]
  exact exists_congr fun a ↦ and_congr_right fun hw ↦ by rw [labelGauge_eq_internalGauge hw]

/-- Explicit closed strips in the internal plane select the physical pattern. -/
theorem switchLimit_eq_decagon :
    switchLimit = {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      ∀ i : Fin 5, |(internal a * conj (dir i)).re| ≤ φ * √5 / 2} := by
  simp_rw [switchLimit_eq_internalGauge, internalGauge_le_budget_iff]

end TDCSG.Five.Label

end
