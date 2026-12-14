/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairFrame
import TDCSG.Supercritical.GoldenDeflationSteps

/-!
# Splitting a pair across the left rim

At large radius place a pair on a line through the left centre, with its
outer point just beyond the rim. A single clockwise left turn affects
only the inner point. After a common horizontal translation, the new
midpoint has enough room for another prescribed joint motion.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.PairFrame

open GoldenBridge

variable {r t : ℝ} {a b v : ℂ}

/-- A decagonal rotation gives a real projection of at least 95% of the length. -/
private theorem direction (hv : v ≠ 0) :
    ∃ (i : ℕ) (a : ℂ), ‖a‖ = 1 ∧ 0.95 ≤ a.re ∧ η ^ i * v = (‖v‖ : ℂ) * a := by
  obtain ⟨i, hi⟩ := inward_step (-conj v) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [ofReal_one, one_mul, add_comm, ← sub_eq_add_neg, ← normSq_eq_norm_sq, normSq_sub, conj_conj,
    normSq_eq_norm_sq, norm_pow, norm_η, one_pow, normSq_eq_norm_sq, norm_neg, norm_conj] at hi
  have hv' := norm_pos_iff.mpr hv
  refine ⟨i, η ^ i * v / ‖v‖, ?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_pow, norm_η, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hv'.le, div_self hv'.ne']
  · rw [div_ofReal_re, le_div_iff₀ hv']
    linarith
  · rw [mul_div_cancel₀ _ (show (‖v‖ : ℂ) ≠ 0 by exact_mod_cast hv'.ne')]

private theorem clockwise_re (ha : ‖a‖ = 1) (ha' : 0.95 ≤ a.re) : 0.55 ≤ (η ^ 9 * a).re := by
  have hη : 0.8 ≤ η.re := by
    rw [re_η]
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  have h₁ : |η.im| ≤ 0.6 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [← sq_norm_sub_sq_re, norm_η]
    nlinarith
  have h₂ : |a.im| ≤ 0.32 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [← sq_norm_sub_sq_re, ha]
    nlinarith
  have h₃ : |η.im * a.im| ≤ 0.6 * 0.32 := by
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)
  rw [← conj_η, mul_re, conj_re, conj_im]
  nlinarith [(abs_le.mp h₃).1]

private theorem radial_sq (ha : ‖a‖ = 1) (t c : ℝ) :
    ‖(t : ℂ) * a - c‖ ^ 2 = t ^ 2 + c ^ 2 - 2 * t * c * a.re := by
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, norm_mul, ha, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, normSq_ofReal, conj_ofReal]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero]
  ring

private theorem radial_bound (ha : ‖a‖ = 1) (t c : ℝ) :
    ‖(t : ℂ) * a - c‖ ≤ |t| + |c| := by
  simpa [norm_mul, ha] using norm_sub_le ((t : ℂ) * a) (c : ℂ)

/-- Right-disk test along a line through the left centre. -/
private theorem right_test (hr : 10 ≤ r) (ha : ‖a‖ = 1) (ha' : 0.55 ≤ a.re)
    (hlo : -2 ≤ t) (hhi : t ≤ r + 0.05) : ‖(t : ℂ) * a - 2‖ < r := by
  rw [← ofReal_ofNat]
  rcases le_total t 0 with ht | ht
  · refine lt_of_le_of_lt (radial_bound ha t 2) ?_
    rw [abs_of_nonpos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith : 0 ≤ r)).mp
  rw [radial_sq ha]
  nlinarith only [hr, mul_le_mul_of_nonneg_left hhi ht, mul_le_mul_of_nonneg_left ha' ht,
    mul_le_mul_of_nonneg_left hhi (show 0 ≤ r - 2.15 by linarith)]

/-- An integer horizontal translation puts both endpoints far enough inside
the right disk to leave more than two units of clearance at the midpoint. -/
private theorem translated_midpoint {s : ℝ} (hr : 40 ≤ r)
    (ha : ‖a‖ = 1) (ha' : 0.95 ≤ a.re) (hb : ‖b‖ = 1) (hb' : 0.55 ≤ b.re)
    (hs : r ≤ s) (hs' : s ≤ r + 0.05) (ht : -2 ≤ t) (ht' : t ≤ r) :
    let k := ⌊0.1875 * r⌋₊
    let X := -1 + (s : ℂ) * a - 4 * (k : ℂ)
    let Z := -1 + (t : ℂ) * b - 4 * (k : ℂ)
    ‖(X + Z) / 2 - 1‖ + ‖(X - Z) / 2‖ < r - 2 := by
  let k := ⌊0.1875 * r⌋₊
  let H := 4 * (k : ℝ) + 2
  have hlo : 0.70 * r ≤ H := by
    dsimp [H, k]
    linarith [Nat.lt_floor_add_one (0.1875 * r)]
  have hhi : H ≤ 0.80 * r := by
    dsimp [H, k]
    linarith [Nat.floor_le (show 0 ≤ 0.1875 * r by linarith)]
  have hH : 0 ≤ H := by linarith
  have hch := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hx : ‖(s : ℂ) * a - H‖ ^ 2 ≤ (r + 0.05) ^ 2 - 1.9 * r * H + H ^ 2 := by
    rw [radial_sq ha]
    have he := mul_le_mul hs ha' (by norm_num) (by linarith : 0 ≤ s)
    nlinarith only [mul_le_mul_of_nonneg_right he hH,
      (sq_le_sq₀ (by linarith : 0 ≤ s) (by linarith : 0 ≤ r + 0.05)).mpr hs']
  have he (u : ℝ) (w : ℂ) : -1 + (u : ℂ) * w - 4 * (k : ℂ) - 1 = u * w - H := by
    unfold H
    push_cast
    ring
  dsimp only
  refine lt_of_le_of_lt (midpoint_bound (show 0 ≤ 0.949 * r by linarith) ?_) (by linarith)
  rw [he, he]
  rcases le_total 0 t with h | h
  · have hz : ‖(t : ℂ) * b - H‖ ^ 2 ≤ r ^ 2 - 1.1 * H * r + H ^ 2 := by
      rw [radial_sq hb]
      nlinarith only [mul_le_mul_of_nonneg_left hb' (mul_nonneg h hH),
        mul_le_mul_of_nonneg_left ht' h,
        mul_le_mul_of_nonneg_left ht' (show 0 ≤ r - 1.1 * H by linarith)]
    nlinarith only [hr, hch, hx, hz]
  · have hz : ‖(t : ℂ) * b - H‖ ≤ H + 2 := by
      refine le_trans (radial_bound hb t H) ?_
      rw [abs_of_nonneg hH, abs_of_nonpos h]
      linarith
    nlinarith only [hr, hch, hx,
      (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ H + 2 by linarith)).mpr hz,
      mul_le_mul_of_nonneg_left hhi (show 0 ≤ r by linarith), hhi]

/-- The midpoint fits the smaller right disk, the two ends straddle the left
rim, and a clockwise left turn puts both inside the right disk. After a common
translation by a multiple of four, the pair has room for a further joint motion. -/
theorem exists_pair_rim (hr : 40 ≤ r) (hv : v ≠ 0) (hd : 2 * ‖v‖ ≤ r + 2) :
    ∃ (u m : ℂ) (k : ℕ), (∃ i : ℕ, u = η ^ i) ∧
      let x := m + u * v
      let y := m - u * v
      let z := -1 + η ^ 9 * (y + 1)
      let X := x - 4 * (k : ℂ)
      let Z := z - 4 * (k : ℂ)
      ‖m - 1‖ < r - ‖v‖ ∧ r < ‖x + 1‖ ∧ ‖y + 1‖ < r ∧
        ‖x - 1‖ < r ∧ ‖z - 1‖ < r ∧ ‖(X + Z) / 2 - 1‖ + ‖(X - Z) / 2‖ < r - 2 := by
  obtain ⟨i, a, ha, ha', he⟩ := direction hv
  let b := η ^ 9 * a
  have hb : ‖b‖ = 1 := by simp [b, norm_pow, norm_η, ha]
  have hb' : 0.55 ≤ b.re := clockwise_re ha ha'
  let δ := min ‖v‖ 0.05
  have hv' := norm_pos_iff.mpr hv
  have hδ : 0 < δ := lt_min hv' (by norm_num)
  have hδv : δ ≤ ‖v‖ := min_le_left _ _
  have hδ' : δ ≤ 0.05 := min_le_right _ _
  let s := r + δ
  let t := s - 2 * ‖v‖
  have hs : r < s := lt_add_of_pos_right _ hδ
  have hs' : s ≤ r + 0.05 := add_le_add le_rfl hδ'
  have ht : -2 ≤ t := by dsimp [t]; linarith
  have ht' : t < r := by dsimp [t, s]; linarith
  let m := -1 + ((s - ‖v‖ : ℝ) : ℂ) * a
  have hx : m + η ^ i * v = -1 + (s : ℂ) * a := by
    dsimp [m]
    rw [he, ofReal_sub]
    ring
  have hy : m - η ^ i * v = -1 + (t : ℂ) * a := by
    dsimp [m, t]
    rw [he]
    push_cast
    ring
  have hz : -1 + η ^ 9 * (-1 + (t : ℂ) * a + 1) = -1 + (t : ℂ) * b := by
    unfold b
    ring
  refine ⟨η ^ i, m, ⌊0.1875 * r⌋₊, ⟨i, rfl⟩, ?_⟩
  dsimp only
  rw [hx, hy, hz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show m - 1 = ((s - ‖v‖ : ℝ) : ℂ) * a - 2 by unfold m; ring]
    exact right_test (by linarith) ha (by linarith) (by linarith) (by linarith)
  · rw [neg_add_cancel_comm, norm_mul, ha, mul_one, Complex.norm_of_nonneg (by linarith : 0 ≤ s)]
    exact hs
  · rw [neg_add_cancel_comm, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, ht'⟩
  · rw [show -1 + (s : ℂ) * a - 1 = s * a - 2 by ring]
    exact right_test (by linarith) ha (by linarith) (by linarith) hs'
  · rw [show -1 + (t : ℂ) * b - 1 = t * b - 2 by ring]
    exact right_test (by linarith) hb hb' ht (by linarith)
  · exact translated_midpoint hr ha ha' hb hb' hs.le hs' ht ht'.le

end TDCSG.Supercritical.PairFrame
