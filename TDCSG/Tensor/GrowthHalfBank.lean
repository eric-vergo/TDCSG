/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.GrowthHalfCount
public import TDCSG.Tensor.CapacitySynthesisBasic

/-! # An explicit movable bank in a two-half-turn orbit -/

@[expose] public noncomputable section

open Metric Complex

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthHalf

variable {m : ℕ} {r δ : ℝ}

private def rightPoint (i : ℕ) (y : ℝ) : ℂ := ⟨1 + 4 * i, y⟩

private def leftPoint (i : ℕ) (y : ℝ) : ℂ := 2 * leftCenter - rightPoint i y

private theorem right_leftPoint (i : ℕ) (y : ℝ) :
    2 * rightCenter - leftPoint i y = rightPoint (i + 1) y := by
  apply Complex.ext
  · simp [leftPoint, rightPoint, leftCenter, rightCenter]
    ring
  · simp [leftPoint, rightPoint, leftCenter, rightCenter]

private theorem disk_of_coords {B : ℝ} {c z : ℂ} (hr : 0 ≤ r) (hc : c.im = 0)
    (hi : z.im ^ 2 = δ ^ 2) (hd : |z.re - c.re| ≤ B) (hb : B ^ 2 + δ ^ 2 ≤ r ^ 2) :
    z ∈ closedBall c r := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr,
    Complex.sq_norm, normSq_apply]
  have hh := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hd)).mpr hd
  rw [sq_abs] at hh
  simp only [sub_re, sub_im, hc, sub_zero, ← sq, hi]
  linarith

private theorem step_left {z : ℂ} (hz : z ∈ orbit 2 2 r r (rightPoint 0 δ))
    (hd : z ∈ leftDisk r) : 2 * leftCenter - z ∈ orbit 2 2 r r (rightPoint 0 δ) := by
  simpa only [permA_apply, genA, diskRotation_of_mem hd, rotation_two] using
    apply_mem_orbit (permA_mem_GG 2 2 r r) hz

private theorem step_right {z : ℂ} (hz : z ∈ orbit 2 2 r r (rightPoint 0 δ))
    (hd : z ∈ rightDisk r) : 2 * rightCenter - z ∈ orbit 2 2 r r (rightPoint 0 δ) := by
  simpa only [permB_apply, genB, diskRotation_of_mem hd, rotation_two] using
    apply_mem_orbit (permB_mem_GG 2 2 r r) hz

private theorem rectangle_mem (hr : 0 ≤ r)
    (hb : (4 * (m : ℝ) - 2) ^ 2 + δ ^ 2 ≤ r ^ 2)
    {y : ℝ} (hy : y = δ ∨ y = -δ) {i : ℕ} (hi : i < m) :
    rightPoint i y ∈ orbit 2 2 r r (rightPoint 0 δ) ∧
      leftPoint i y ∈ orbit 2 2 r r (rightPoint 0 δ) := by
  have hy' : y ^ 2 = δ ^ 2 := by rcases hy with rfl | rfl <;> ring
  have hleft (j : ℕ) (hj : j < m) : rightPoint j y ∈ leftDisk r := by
    refine disk_of_coords hr (by simp [leftCenter]) hy' ?_ hb
    have hm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    simp only [rightPoint, leftCenter, neg_re, one_re, sub_neg_eq_add]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hright (j : ℕ) (hj : j + 1 < m) : leftPoint j y ∈ rightDisk r := by
    refine disk_of_coords hr (by simp [rightCenter]) ?_ ?_ hb
    · simpa [leftPoint, rightPoint, leftCenter] using hy'
    have hm : (j : ℝ) + 2 ≤ m := by exact_mod_cast hj
    simp only [leftPoint, rightPoint, leftCenter, rightCenter, sub_re, one_re]
    have he : (2 * (-1 : ℂ)).re = -2 := by norm_num [mul_re]
    rw [he, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    linarith
  suffices hz : rightPoint i y ∈ orbit 2 2 r r (rightPoint 0 δ) from
    ⟨hz, step_left hz (hleft i hi)⟩
  induction i with
  | zero =>
    rcases hy with rfl | rfl
    · exact mem_orbit_self ..
    · have hd : rightPoint 0 δ ∈ rightDisk r := by
        refine disk_of_coords hr (by simp [rightCenter]) rfl ?_ hb
        have hm : (1 : ℝ) ≤ m := by exact_mod_cast hi
        simp [rightPoint, rightCenter]
        linarith
      convert step_right (mem_orbit_self 2 2 r r (rightPoint 0 δ)) hd using 1
      apply Complex.ext <;> norm_num [rightCenter, rightPoint, mul_re, mul_im]
  | succ j ih =>
    have hz := ih (Nat.lt_of_succ_lt hi)
    rw [← right_leftPoint]
    exact step_right (step_left hz (hleft j (Nat.lt_of_succ_lt hi))) (hright j hi)

private def linkIndex (i : Fin (2 * m)) : ℕ :=
  if i.val < m then i.val else 2 * m - 1 - i.val

private theorem linkIndex_lt (i : Fin (2 * m)) : linkIndex i < m := by
  have hi := i.isLt
  unfold linkIndex
  split <;> omega

private def span (i : Fin (2 * m)) : ℝ := 4 * (linkIndex i : ℝ) + 2

private theorem one_lt_span (i : Fin (2 * m)) : 1 < span i := by
  unfold span
  linarith [Nat.cast_nonneg (α := ℝ) (linkIndex i)]

private def height (δ : ℝ) (i : Fin (2 * m)) : ℝ := if i.val < m then -δ else δ

private def cutSlope (δ : ℝ) (i : Fin (2 * m)) : ℝ :=
  if i.val < m then δ / (span i - 1) else -δ / (span i + 1)

private def plate (δ : ℝ) (x : Fin (2 * m) × Bool) : ℂ :=
  if x.2 then leftPoint (linkIndex x.1) (height δ x.1)
  else rightPoint (linkIndex x.1) (height δ x.1)

private theorem span_lt_left {i j : Fin (2 * m)} (hi : i.val < m) (hj : j.val < m)
    (h : i < j) : span i + 1 < span j := by
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  simp only [span, linkIndex, ite_eq_left hi, ite_eq_left hj]
  linarith

private theorem span_lt_right {i j : Fin (2 * m)} (hi : ¬ i.val < m) (hj : ¬ j.val < m)
    (h : i < j) : span j + 1 < span i := by
  have he : linkIndex j + 1 ≤ linkIndex i := by
    have h' : i.val < j.val := h
    have hj' := j.isLt
    simp only [linkIndex, ite_eq_right hi, ite_eq_right hj]
    omega
  have he' : (linkIndex j : ℝ) + 1 ≤ linkIndex i := by exact_mod_cast he
  unfold span
  linarith

private theorem cut_side (hδ : 0 < δ) (i j : Fin (2 * m)) :
    let v := height δ i + cutSlope δ j * span i
    if i < j then v < 0 else 0 < v := by
  dsimp
  have hb : 0 < span j - 1 := by linarith [one_lt_span j]
  have hc : 0 < span j + 1 := by linarith [one_lt_span j]
  have hi' : 0 < span i := (by norm_num : (0 : ℝ) < 1).trans (one_lt_span i)
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [height, cutSlope, ite_eq_left hi, ite_eq_left hj]
    rw [show -δ + δ / (span j - 1) * span i = δ * ((span i - (span j - 1)) / (span j - 1))
      by field_simp; ring]
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      exact mul_neg_of_pos_of_neg hδ
        (div_neg_of_neg_of_pos (by linarith [span_lt_left hi hj hij]) hb)
    · rw [ite_eq_right hij]
      rcases (le_of_not_gt hij).eq_or_lt with he | he
      · subst j
        exact mul_pos hδ (div_pos (by ring_nf; norm_num) hb)
      · exact mul_pos hδ (div_pos (by linarith [span_lt_left hj hi he]) hb)
  · have hij : i < j := by change i.val < j.val; omega
    simp only [height, cutSlope, ite_eq_left hi, ite_eq_right hj, ite_eq_left hij]
    exact add_neg (neg_neg_of_pos hδ) (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (neg_neg_of_pos hδ) hc) hi')
  · have hij : ¬ i < j := by change ¬ i.val < j.val; omega
    simp only [height, cutSlope, ite_eq_right hi, ite_eq_left hj, ite_eq_right hij]
    exact add_pos hδ (mul_pos (div_pos hδ hb) hi')
  · simp only [height, cutSlope, ite_eq_right hi, ite_eq_right hj]
    rw [show δ + -δ / (span j + 1) * span i = δ * ((span j + 1 - span i) / (span j + 1))
      by field_simp; ring]
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      exact mul_neg_of_pos_of_neg hδ
        (div_neg_of_neg_of_pos (by linarith [span_lt_right hi hj hij]) hc)
    · rw [ite_eq_right hij]
      rcases (le_of_not_gt hij).eq_or_lt with he | he
      · subst j
        exact mul_pos hδ (div_pos (by ring_nf; norm_num) hc)
      · exact mul_pos hδ (div_pos (by linarith [span_lt_right hj hi he]) hc)

private theorem plate_sweep (hδ : 0 < δ) :
    Sweep (n := 2 * m) (plate δ) (cutSlope δ) (fun j ↦ -cutSlope δ j) := by
  have hr (i : Fin (2 * m)) : (plate δ (i, false)).re = -1 + span i := by
    simp [plate, rightPoint, span]
    ring
  have hl (i : Fin (2 * m)) : (plate δ (i, true)).re = -1 - span i := by
    norm_num [plate, leftPoint, rightPoint, leftCenter, span, mul_re]
    ring
  have hri (i : Fin (2 * m)) : (plate δ (i, false)).im = height δ i := by
    simp [plate, rightPoint]
  have hli (i : Fin (2 * m)) : (plate δ (i, true)).im = -height δ i := by
    norm_num [plate, leftPoint, rightPoint, leftCenter, mul_im]
  refine ⟨fun i ↦ ?_, fun j i ↦ ?_⟩
  · rw [hl, hr]
    linarith [one_lt_span i]
  · have hs := cut_side hδ i j
    by_cases hij : i < j <;>
      simp only [hij, ite_true, ite_false, decide_true, decide_false, Bool.not_true, Bool.not_false,
        hl, hr, hli, hri] at hs ⊢ <;>
      constructor <;> linarith

/-- Above `4m - 2`, one seed supplies a bank of width `m`. -/
theorem bank (hm : 0 < m) (hr : 4 * (m : ℝ) - 2 < r) :
    ∃ p, Bank (orbit 2 2 r r p) m := by
  let B : ℝ := 4 * (m : ℝ) - 2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB : 0 < B := by dsimp [B]; linarith
  let δ : ℝ := r - B
  have hδ : 0 < δ := sub_pos.mpr hr
  have hb : B ^ 2 + δ ^ 2 ≤ r ^ 2 := by
    dsimp [δ]
    nlinarith [mul_pos hB hδ]
  refine ⟨rightPoint 0 δ, plate δ, ?_, fun e v ↦ (plate_sweep hδ).movable hm e v⟩
  rintro ⟨i, b⟩
  have hy : height δ i = δ ∨ height δ i = -δ := by
    unfold height
    split <;> simp
  obtain ⟨hl, hh⟩ := rectangle_mem (hB.le.trans hr.le) hb hy (linkIndex_lt i)
  cases b
  · exact hl
  · exact hh

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthHalf
