/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.AdaptiveRowGeometry
public import TDCSG.Walls.StarMeterCrop

/-! # A linear crop for half-length blocks of registered seeds -/

@[expose] public noncomputable section

open Set Metric TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.AdaptiveRow TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.Walls.LinearCrop

variable {m : ℕ} {r : ℝ}

/-- Physical tolerance for a packet, a registration offset, or a rounded test. -/
def tolerance (r : ℝ) (m : ℕ) : ℝ :=
  step (2 * m) / (48 * (r + 1))

/-- A physical packet and an offset of at most the same radius fit in the enlarged packet. -/
theorem add_mem_packet {i : Fin (2 * m)} {z t : ℂ}
    (hz : z ∈ closedBall (seed i) (tolerance r m)) (ht : ‖t‖ ≤ tolerance r m) :
    z + t ∈ closedBall (seed i) (2 * tolerance r m) := by
  have hd : dist (z + t) (seed i) ≤ dist z (seed i) + ‖t‖ := by
    simpa using (dist_add_add_le z t (seed i) 0)
  exact mem_closedBall.mpr (hd.trans (by linarith [mem_closedBall.mp hz]))

example : tolerance 4 196 = 1 / 188640 := by
  norm_num [tolerance, step]

private theorem scaled_step (n : ℕ) : 2 * (n + 1 : ℝ) * step n = 1 :=
  mul_one_div_cancel (by positivity)

private theorem step_le (hm : 0 < m) : step (2 * m) ≤ 1 / 6 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := scaled_step (2 * m)
  push_cast at h
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hm') (step_pos (2 * m)).le]

private theorem step_mul_ge (hm : 0 < m) : 1 / 6 ≤ (m : ℝ) * step (2 * m) := by
  have h := scaled_step (2 * m)
  push_cast at h
  nlinarith only [h, step_le hm]

theorem tolerance_pos (hr : necklaceRadius 5 ≤ r) (m : ℕ) : 0 < tolerance r m := by
  have := two_lt_necklaceRadius_five.trans_le hr
  unfold tolerance
  exact div_pos (step_pos _) (by positivity)

theorem width_le_tolerance (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) :
    AdaptiveRow.width r (2 * m) ≤ tolerance r m := by
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  unfold AdaptiveRow.width tolerance
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (sub_nonneg.mpr (step_le hm)) (step_pos (2 * m)).le
  linear_combination 48 * (r + 1) * h

theorem valid_seed (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) (i : Fin (2 * m)) {z : ℂ}
    (hz : z ∈ closedBall (seed i) (2 * tolerance r m)) : seedThreshold 5 z ≤ r := by
  change z ∈ closedSublevel r
  rw [(closedSublevel_eq_closedUnion_iff
    (criticalRadius_five_lt_necklaceRadius.le.trans hr)).mpr hr]
  left
  apply mem_closedBall.mpr
  refine (dist_triangle _ (seed i) _).trans ?_
  have h : dist (seed i) leftCenter ≤ 1 := by
    rw [dist_eq_norm, seed, leftCenter, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(offset_bounds i).1, (offset_bounds i).2, step_pos (2 * m)]
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  have hw : 2 * tolerance r m ≤ 1 := by
    unfold tolerance
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [step_le hm]
  linarith [mem_closedBall.mp hz]

private theorem product_margin {s x y : ℝ} (hs : 0 < s) (hx : s ≤ x) (hy : s ≤ y)
    (h : 2 * (m : ℝ) * s ≤ x + y) : (m : ℝ) * s ^ 2 ≤ x * y := by
  rcases le_total x y with hxy | hyx
  · have hy' : (m : ℝ) * s ≤ y := by linarith
    nlinarith only [mul_le_mul hx hy' (by positivity) (hs.le.trans hx)]
  · have hx' : (m : ℝ) * s ≤ x := by linarith
    nlinarith only [mul_le_mul hx' hy (by positivity) (hs.le.trans hx)]

private def cut (n k : ℕ) : ℝ := (2 * k - 1 : ℝ) * step n

private theorem cut_bounds {n : ℕ} (i : Fin n) (k : ℕ) :
    (k ≤ i.val → cut n k + step n ≤ 2 * i.val * step n) ∧
    (i.val < k → 2 * i.val * step n ≤ cut n k - step n) := by
  unfold cut
  constructor
  · intro h
    have : (k : ℝ) ≤ i.val := by exact_mod_cast h
    nlinarith [step_pos n]
  · intro h
    have : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith [step_pos n]

private theorem chord (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) (j : Fin m) :
    ∃ p : ℂ, ∀ i : Fin (2 * m),
      (dist (p + seed i) rightCenter + 3 * tolerance r m < r ∧
        j.val < i.val ∧ i.val ≤ j.val + m) ∨
      (r + 3 * tolerance r m < dist (p + seed i) rightCenter ∧
        r + 3 * tolerance r m < dist (p + seed i) leftCenter ∧
        ¬ (j.val < i.val ∧ i.val ≤ j.val + m)) := by
  let n := 2 * m
  let l := j.val + 1
  let u := j.val + m + 1
  have hu : u ≤ n := by dsimp [n, u]; omega
  let a := cut n l
  let b := cut n u
  let y := Real.sqrt (r ^ 2 - ((b - a) / 2) ^ 2)
  have hs := step_pos n
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  have ha : -step n ≤ a := by unfold a cut; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hb : b ≤ 1 - step n := by
    have : (u : ℝ) ≤ n := by exact_mod_cast hu
    unfold b cut
    nlinarith [scaled_step n]
  have hspan : b - a = 2 * m * step n := by
    dsimp [a, b, cut, l, u]
    push_cast
    ring
  have hab : a ≤ b := by linarith [show 0 ≤ 2 * (m : ℝ) * step n by positivity]
  have hy : y ^ 2 = r ^ 2 - ((b - a) / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  let p : ℂ := ⟨(a + b) / 2 + 1, y⟩
  refine ⟨p, fun i ↦ ?_⟩
  let x : ℝ := 2 * i.val * step n
  have hdist : dist (p + seed i) rightCenter ^ 2 = r ^ 2 + (x - a) * (x - b) := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, rightCenter, Complex.one_re,
      Complex.one_im, seed, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      p, x]
    linarith
  have hleft : dist (p + seed i) leftCenter ^ 2 = r ^ 2 + (a + 2 - x) * (b + 2 - x) := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, leftCenter, Complex.one_re,
      Complex.one_im, seed, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      p, x]
    linarith
  have hw := tolerance_pos hr m
  have hw' : 3 * tolerance r m < 1 := by
    unfold tolerance
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [step_le hm]
  have hgap : 6 * (r + 1) * tolerance r m < m * step n ^ 2 := by
    have he : tolerance r m * (48 * (r + 1)) = step n :=
      div_mul_cancel₀ _ (by positivity)
    have hms : (1 : ℝ) / 6 ≤ m * step n := step_mul_ge hm
    have hmargin := mul_le_mul_of_nonneg_right hms hs.le
    nlinarith only [he, hmargin, hs]
  have miss {D : ℝ} (hD : 0 ≤ D) (h : r ^ 2 + m * step n ^ 2 ≤ D ^ 2) :
      r + 3 * tolerance r m < D := by
    apply (sq_lt_sq₀ (by positivity) hD).mp
    nlinarith only [h, hgap, mul_pos hw (show 0 < 1 - 3 * tolerance r m by linarith)]
  by_cases hin : j.val < i.val ∧ i.val ≤ j.val + m
  · have h₁ : step n ≤ x - a := by linarith [(cut_bounds i l).1 (by dsimp [l]; omega)]
    have h₂ : step n ≤ b - x := by linarith [(cut_bounds i u).2 (by dsimp [u]; omega)]
    have hprod : m * step n ^ 2 ≤ (x - a) * (b - x) :=
      product_margin hs h₁ h₂ (by linarith)
    refine .inl ⟨?_, hin⟩
    rw [← lt_sub_iff_add_lt]
    apply (sq_lt_sq₀ dist_nonneg (by linarith)).mp
    nlinarith only [hdist, hprod, hgap, hw, sq_nonneg (tolerance r m)]
  refine .inr ⟨miss dist_nonneg ?_, miss dist_nonneg ?_, hin⟩
  · rw [hdist]
    rcases lt_or_ge i.val l with hi | hi
    · have h₁ : step n ≤ a - x := by linarith [(cut_bounds i l).2 hi]
      have h₂ : step n ≤ b - x := by linarith
      linarith [product_margin hs h₁ h₂ (by linarith : 2 * m * step n ≤ a - x + (b - x))]
    · have h₂ : step n ≤ x - b := by
        linarith [(cut_bounds i u).1 (by dsimp [l, u] at *; omega)]
      have h₁ : step n ≤ x - a := by linarith
      linarith [product_margin hs h₁ h₂ (by linarith : 2 * m * step n ≤ x - a + (x - b))]
  · rw [hleft]
    have h₁ : step n ≤ a + 2 - x := by linarith [(offset_bounds i).2]
    have h₂ : step n ≤ b + 2 - x := by linarith
    linarith [product_margin hs h₁ h₂
      (by linarith : 2 * m * step n ≤ a + 2 - x + (b + 2 - x))]

/-- Uniform crop radius for all the columns of the common table. -/
theorem exists_crop_factor (hr : necklaceRadius 5 ≤ r) :
    ∃ C > (0 : ℝ), ∀ m > 0, ∀ c : ℂ, ∀ j : Fin m,
      ∃ a : Label, weight a = 0 ∧ internal a ∈ closedBall c (C * m) ∧
        ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (2 * tolerance r m),
          internal a ∈ sample z 0 r ↔ j.val < i.val ∧ i.val ≤ j.val + m := by
  obtain ⟨A, hA, hround⟩ := StarMeter.rounding
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  let C := max 1 (288 * A * (r + 1))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m hm c j ↦ ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC : (1 : ℝ) ≤ C := le_max_left _ _
  have hn : 1 ≤ C * m := one_le_mul_of_one_le_of_one_le hC hm'
  obtain ⟨p, hp⟩ := chord hr hm j
  obtain ⟨a, ha, ha', hc⟩ := hround (C * m) hn p c
  have he : A / (C * m) ≤ tolerance r m := by
    have hCm : 288 * A * (r + 1) ≤ C := le_max_right _ _
    rw [tolerance, div_le_div_iff₀ (by linarith) (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hCm (mul_nonneg (Nat.cast_nonneg m) (step_pos (2 * m)).le)
    have h₂ := mul_le_mul_of_nonneg_left (step_mul_ge hm)
      (show 0 ≤ 288 * A * (r + 1) by positivity)
    nlinarith only [h₁, h₂]
  refine ⟨a, ha, mem_closedBall.mpr (by rw [dist_comm, dist_eq_norm]; exact hc),
    fun i z hz ↦ ?_⟩
  have ht := criticalRadius_five_lt_necklaceRadius.trans_le hr
  rw [sample_eq_row ht (valid_seed hr hm i hz), endpoint_zero_index, map_zero, mul_zero,
    add_zero, internal_mem_row_iff ha, sub_neg_eq_add,
    (closedSublevel_eq_closedUnion_iff ht.le).mpr hr]
  have hdist : dist (2 * proj a + z) (p + seed i) ≤ 3 * tolerance r m := by
    have hphys : dist (2 * proj a) p ≤ tolerance r m := by
      rw [dist_comm, dist_eq_norm]
      exact ha'.trans he
    exact (dist_add_add_le ..).trans (by linarith [mem_closedBall.mp hz])
  rcases hp i with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · exact iff_of_true
      (Or.inr (mem_closedBall.mpr (by
        linarith [dist_triangle (2 * proj a + z) (p + seed i) rightCenter]))) h₂
  · refine iff_of_false ?_ h₃
    rw [dist_comm] at hdist
    rintro (hm | hm)
    · linarith [dist_triangle (p + seed i) (2 * proj a + z) leftCenter,
        show dist (2 * proj a + z) leftCenter ≤ r from mem_closedBall.mp hm]
    · linarith [dist_triangle (p + seed i) (2 * proj a + z) rightCenter,
        show dist (2 * proj a + z) rightCenter ≤ r from mem_closedBall.mp hm]

end TDCSG.Walls.LinearCrop
