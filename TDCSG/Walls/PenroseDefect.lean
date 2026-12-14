/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ObserverPenrose
import all TDCSG.Walls.PenroseSlice

/-!
# Lines containing the defect between the two Penrose limits

A vertex can change sides only when its internal projection is on a supporting line.
Conjugating the quadratic integer that specifies that line gives a physical line.
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio ComplexConjugate Pointwise symmDiff

namespace TDCSG.Five.Label

private def layerWeight : Fin 4 → ℤ := ![1, 2, -2, -1]

private noncomputable def layerScale : Fin 4 → ℝ := ![1, -φ, φ, -1]

/-- The Galois conjugates of the four pentagonal window scales. -/
noncomputable def conjugateScale : Fin 4 → ℝ := ![1, -ψ, ψ, -1]

/-- The physical line conjugate to a supporting line of a Penrose window. -/
def penroseDefectLine (l : Fin 4) (j : Fin 5) : Set ℂ :=
  {z | 2 * (z * conj (dir j)).re = -ψ * conjugateScale l}

private theorem layerScale_ne_zero (l : Fin 4) : layerScale l ≠ 0 := by
  fin_cases l <;> simp [layerScale, Real.goldenRatio_pos.ne']

private theorem mem_window_iff {u z : ℂ} :
    z ∈ penroseWindow u ↔ ∃ (l : Fin 4) (a : Label),
      weight a = layerWeight l ∧ proj a = z ∧
        ∀ i : Fin 5, -(φ / 2) ≤ (((internal a + u) / layerScale l) * conj (dir i)).re := by
  have h (l : Fin 4) (a : Label) :
      internal a + u ∈ (layerScale l : ℂ) • convexHull ℝ (Set.range dir) ↔
        ∀ i : Fin 5, -(φ / 2) ≤ (((internal a + u) / layerScale l) * conj (dir i)).re := by
    have hn : (layerScale l : ℂ) ≠ 0 := by exact_mod_cast layerScale_ne_zero l
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨w, hw, he⟩
      change (layerScale l : ℂ) * w = internal a + u at he
      rw [← he, mul_div_cancel_left₀ _ hn]
      exact mem_pentagon_iff.mp hw
    · intro hm
      exact ⟨_, mem_pentagon_iff.mpr hm, mul_div_cancel₀ _ hn⟩
  have h' : (∃ (l : Fin 4) (a : Label), weight a = layerWeight l ∧ proj a = z ∧
      internal a + u ∈ (layerScale l : ℂ) • convexHull ℝ (Set.range dir)) ↔
      ∃ (l : Fin 4) (a : Label), weight a = layerWeight l ∧ proj a = z ∧
        ∀ i : Fin 5, -(φ / 2) ≤ (((internal a + u) / layerScale l) * conj (dir i)).re := by
    simp only [h]
  rw [← h']
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, layerWeight, layerScale,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ofReal_one, ofReal_neg, one_smul]
  simp only [penroseWindow, Set.mem_ofPred_eq, and_or_left, exists_or, and_left_comm]

private theorem weight_diff_dvd_of_proj_eq {a b : Label} (h : proj a = proj b) :
    (5 : ℤ) ∣ weight (a - b) := by
  let d := a - b
  obtain ⟨hw, hp, -⟩ := ones_data
  have hd : proj d = 0 := by simp [d, h]
  have he : (5 : ℤ) • d = weight d • (fun _ ↦ 1 : Label) := by
    apply eq_of_weight_proj
    · rw [map_zsmul, map_zsmul, hw]
      change (5 : ℤ) * weight d = weight d * 5
      exact mul_comm _ _
    · rw [map_zsmul, map_zsmul, hd, hp, smul_zero, smul_zero]
  change (5 : ℤ) ∣ weight d
  refine ⟨d 0, ?_⟩
  simpa only [Pi.smul_apply, Int.zsmul_eq_mul, mul_one] using (congrFun he 0).symm

private theorem layerLabel_unique {a b : Label} {l m : Fin 4}
    (ha : weight a = layerWeight l) (hb : weight b = layerWeight m) (h : proj a = proj b) :
    a = b ∧ l = m := by
  have hd := weight_diff_dvd_of_proj_eq h
  rw [map_sub, ha, hb] at hd
  have he : l = m := by
    fin_cases l <;> fin_cases m <;> first | rfl | norm_num [layerWeight] at hd
  exact ⟨eq_of_weight_proj (ha.trans (he ▸ hb.symm)) h, he⟩

private theorem eventually_affine_nonneg (b d : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (0 ≤ b + ε * d ↔ 0 ≤ b ∧ (b = 0 → 0 ≤ d)) := by
  have ht : Tendsto (fun ε : ℝ ↦ b + ε * d) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun ε : ℝ ↦ b + ε * d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · filter_upwards [ht.eventually (gt_mem_nhds hb)] with ε hε
    simp [not_le.mpr hb, not_le.mpr hε]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    simpa using mul_nonneg_iff_of_pos_left hε (b := d)
  · filter_upwards [ht.eventually (lt_mem_nhds hb)] with ε hε
    simp [hb.le, hb.ne', le_of_lt hε]

private noncomputable def margin (a : Label) (l : Fin 4) (i : Fin 5) : ℝ :=
  φ / 2 + ((internal a / layerScale l) * conj (dir i)).re

private noncomputable def slope (k : ℕ) (l : Fin 4) (i : Fin 5) : ℝ :=
  (((-1 : ℂ) ^ k / layerScale l) * conj (dir i)).re

private theorem proj_mem_side_iff (a : Label) (l : Fin 4) (ha : weight a = layerWeight l)
    (k : ℕ) :
    proj a ∈ penroseSide k ↔
      ∀ i : Fin 5, 0 ≤ margin a l i ∧ (margin a l i = 0 → 0 ≤ slope k l i) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Fin 5,
      0 ≤ margin a l i + ε * slope k l i ↔
        0 ≤ margin a l i ∧ (margin a l i = 0 → 0 ≤ slope k l i) :=
    eventually_all.mpr fun i ↦ eventually_affine_nonneg _ _
  have he (i : Fin 5) (ε : ℝ) :
      φ / 2 + (((internal a + (-1 : ℂ) ^ k * ε) / layerScale l) * conj (dir i)).re =
        margin a l i + ε * slope k l i := by
    rw [margin, slope, add_div, add_mul, add_re,
      show ((-1 : ℂ) ^ k * ε / layerScale l) * conj (dir i) =
        ε * (((-1 : ℂ) ^ k / layerScale l) * conj (dir i)) by ring,
      mul_re ((ε : ℝ) : ℂ), ofReal_re, ofReal_im, zero_mul, sub_zero, add_assoc]
  have hw (ε : ℝ) : proj a ∈ penroseWindow ((-1 : ℂ) ^ k * ε) ↔
      ∀ i : Fin 5, 0 ≤ margin a l i + ε * slope k l i := by
    rw [mem_window_iff]
    constructor
    · rintro ⟨m, b, hb, hba, hs⟩ i
      obtain ⟨rfl, rfl⟩ := layerLabel_unique hb ha hba
      rw [← he]
      linarith [hs i]
    · intro hs
      refine ⟨l, a, ha, rfl, fun i ↦ ?_⟩
      have hi := hs i
      rw [← he] at hi
      linarith
  change (∀ᶠ ε : ℝ in 𝓝[>] 0, proj a ∈ penroseWindow ((-1 : ℂ) ^ k * ε)) ↔ _
  constructor
  · intro hs
    obtain ⟨ε, hε', hs'⟩ := (hε.and hs).exists
    exact fun i ↦ (hε' i).mp ((hw ε).mp hs' i)
  · intro hs
    filter_upwards [hε] with ε hε'
    exact (hw ε).mpr fun i ↦ (hε' i).mpr (hs i)

private theorem golden_dir_pair (j : Fin 5) :
    ∃ m n : ℤ, 2 * (dir j).re = m + n * φ ∧ 2 * (dir (j + j)).re = m + n * ψ := by
  have h1 : (dir 1).re = (φ - 1) / 2 := by simpa [dir] using re_zeta
  fin_cases j
  · exact ⟨2, 0, by simp, by simp⟩
  · exact ⟨-1, 1, by change 2 * (dir 1).re = _; rw [h1]; norm_num; ring,
      by
        change 2 * (zeta ^ 2).re = _
        rw [re_zeta_sq, ← Real.one_sub_goldenConj]
        norm_num
        ring⟩
  · exact ⟨0, -1, by change 2 * (zeta ^ 2).re = _; rw [re_zeta_sq]; norm_num; ring,
      by
        change 2 * (zeta ^ 4).re = _
        rw [re_zeta_pow_four, ← Real.one_sub_goldenConj]
        norm_num
        ring⟩
  · exact ⟨0, -1, by change 2 * (zeta ^ 3).re = _; rw [re_zeta_pow_three]; norm_num; ring,
      by change 2 * (dir 1).re = _; rw [h1, ← Real.one_sub_goldenConj]; norm_num; ring⟩
  · exact ⟨-1, 1, by change 2 * (zeta ^ 4).re = _; rw [re_zeta_pow_four]; norm_num; ring,
      by
        change 2 * (zeta ^ 3).re = _
        rw [re_zeta_pow_three, ← Real.one_sub_goldenConj]
        norm_num
        ring⟩

/-- The physical and internal components in conjugate directions are quadratic conjugates. -/
theorem golden_component_pair (a : Label) (j : Fin 5) :
    ∃ m n : ℤ, 2 * (proj a * conj (dir j)).re = m + n * φ ∧
      2 * (internal a * conj (dir (j + j))).re = m + n * ψ := by
  choose m n h using golden_dir_pair
  refine ⟨∑ i, a i * m (i - j), ∑ i, a i * n (i - j), ?_, ?_⟩
  · rw [proj_apply, Finset.sum_mul, re_sum, Finset.mul_sum, Int.cast_sum, Int.cast_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, dir_mul_conj_dir, mul_re, intCast_re, intCast_im, zero_mul, sub_zero,
      Int.cast_mul, Int.cast_mul]
    linear_combination (a i : ℝ) * (h (i - j)).1
  · change 2 * ((∑ i, (a i : ℂ) * dir i ^ 2) * conj (dir (j + j))).re = _
    rw [Finset.sum_mul, re_sum, Finset.mul_sum, Int.cast_sum, Int.cast_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq, ← dir_add, mul_assoc, dir_mul_conj_dir,
      show i + i - (j + j) = (i - j) + (i - j) by abel,
      mul_re, intCast_re, intCast_im, zero_mul, sub_zero, Int.cast_mul, Int.cast_mul]
    linear_combination (a i : ℝ) * (h (i - j)).2

private theorem support_component_pair (l : Fin 4) :
    ∃ m n : ℤ, -φ * layerScale l = m + n * ψ ∧ -ψ * conjugateScale l = m + n * φ := by
  fin_cases l
  · refine ⟨-1, 1, ?_, ?_⟩
    · norm_num [layerScale, ← Real.one_sub_goldenConj]; ring
    · norm_num [conjugateScale, ← Real.one_sub_goldenConj]; ring
  · refine ⟨2, -1, ?_, ?_⟩
    · norm_num [layerScale, ← Real.one_sub_goldenConj]
      nlinarith [Real.goldenRatio_sq]
    · norm_num [conjugateScale, ← Real.one_sub_goldenRatio]
      nlinarith [Real.goldenConj_sq]
  · refine ⟨-2, 1, ?_, ?_⟩
    · norm_num [layerScale, ← Real.one_sub_goldenConj]
      nlinarith [Real.goldenRatio_sq]
    · norm_num [conjugateScale, ← Real.one_sub_goldenRatio]
      nlinarith [Real.goldenConj_sq]
  · refine ⟨1, -1, ?_, ?_⟩
    · norm_num [layerScale, ← Real.one_sub_goldenConj]
    · norm_num [conjugateScale, ← Real.one_sub_goldenConj]; ring

private theorem physical_line_of_margin_eq_zero {a : Label} {l : Fin 4} {i : Fin 5}
    (h : margin a l i = 0) : ∃ j : Fin 5, proj a ∈ penroseDefectLine l j := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 5, j + j = i := ⟨i + i + i, by fin_cases i <;> rfl⟩
  have hn : (layerScale l : ℂ) ≠ 0 := by exact_mod_cast layerScale_ne_zero l
  have hh : 2 * (internal a * conj (dir (j + j))).re = -φ * layerScale l := by
    have he : internal a * conj (dir (j + j)) =
        (layerScale l : ℂ) * ((internal a / layerScale l) * conj (dir (j + j))) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hn]
    rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    unfold margin at h
    linear_combination 2 * layerScale l * h
  obtain ⟨m, n, hp, hi⟩ := golden_component_pair a j
  obtain ⟨u, v, hs, ht⟩ := support_component_pair l
  have he := hi.symm.trans (hh.trans hs)
  rw [← Real.one_sub_goldenConj] at he
  obtain ⟨hm, hn'⟩ := eq_zero_of_add_mul_phi_eq_zero
    (a := m + n - u - v) (b := v - n) (by push_cast; linarith)
  have hnv : n = v := by omega
  have hmu : m = u := by omega
  exact ⟨j, hp.trans (by rw [hmu, hnv, ht])⟩

private theorem exists_margin_eq_zero_of_mem_side_sdiff {k m : ℕ} {z : ℂ}
    (hk : z ∈ penroseSide k) (hm : z ∉ penroseSide m) :
    ∃ (l : Fin 4) (a : Label) (i : Fin 5), weight a = layerWeight l ∧ proj a = z ∧
      margin a l i = 0 := by
  obtain ⟨_, h⟩ := (show ∀ᶠ ε : ℝ in 𝓝[>] 0,
    z ∈ penroseWindow ((-1 : ℂ) ^ k * ε) from hk).exists
  obtain ⟨l, a, ha, rfl, -⟩ := mem_window_iff.mp h
  have h₀ := (proj_mem_side_iff a l ha k).mp hk
  by_contra! hne
  exact hm ((proj_mem_side_iff a l ha m).mpr fun i ↦
    ⟨(h₀ i).1, fun he ↦ (hne l a i ha rfl he).elim⟩)

/-- All vertices on which the two one-sided Penrose limits disagree lie on twenty lines. -/
theorem penroseSide_symmDiff_subset_lines (k m : ℕ) :
    penroseSide k ∆ penroseSide m ⊆ ⋃ l : Fin 4, ⋃ j : Fin 5, penroseDefectLine l j := by
  intro z hz
  obtain ⟨l, a, i, -, rfl, hi⟩ := (Set.mem_symmDiff.mp hz).elim
    (fun h ↦ exists_margin_eq_zero_of_mem_side_sdiff h.1 h.2)
    (fun h ↦ exists_margin_eq_zero_of_mem_side_sdiff h.1 h.2)
  obtain ⟨j, hj⟩ := physical_line_of_margin_eq_zero hi
  exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, hj⟩⟩

/-- The vertex at one belongs to the odd limit and is absent in the even limit. -/
theorem one_mem_penroseSide_odd_sdiff_even : (1 : ℂ) ∈ penroseSide 1 \ penroseSide 0 := by
  let a : Label := basis 0
  have ha : weight a = layerWeight 0 := by simp [a, layerWeight]
  have hp : proj a = 1 := by simp [a, proj_basis]
  have hi : internal a = 1 := by simp [a, internal_basis]
  have hb (i : Fin 5) : margin a 0 i = φ / 2 + (dir i).re := by
    simp [margin, hi, layerScale]
  have hd (i : Fin 5) : slope 1 0 i = -(dir i).re := by
    simp [slope, layerScale]
  rw [← hp]
  constructor
  · apply (proj_mem_side_iff a 0 ha 1).mpr
    intro i
    rw [hb, hd]
    have hb' : -(φ / 2) ≤ (dir i).re := by simpa using (component_dir_bounds 0 i).1
    exact ⟨by linarith, fun h ↦ by linarith [Real.goldenRatio_pos]⟩
  · intro h
    have he : (dir 2).re = -(φ / 2) := by rw [show dir 2 = zeta ^ 2 from rfl, re_zeta_sq, neg_div]
    have hzero : margin a 0 2 = 0 := by rw [hb, he, add_neg_cancel]
    have hs := ((proj_mem_side_iff a 0 ha 0).mp h 2).2 hzero
    simp [slope, layerScale, he] at hs
    linarith [Real.goldenRatio_pos]

end TDCSG.Five.Label

end
