/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.AdaptiveReadoutBasic
public import TDCSG.Walls.OrbitRow

/-! # Single-site interval tests on disks of fivefold seeds -/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.Walls.AdaptiveRow

/-- Half the spacing between neighboring row offsets. -/
def step (n : ℕ) : ℝ := 1 / (2 * (n + 1 : ℝ))

/-- The seed of chart zero, with its sign chosen to order the row offsets. -/
def seed {n : ℕ} (i : Fin n) : ℂ := -((2 * i.val * step n : ℝ) : ℂ)

/-- A common radius for seed packets, independent of the erasure. -/
def width (r : ℝ) (n : ℕ) : ℝ := step n ^ 2 / (8 * (r + 1))

variable {n : ℕ} {r : ℝ} {E : Set ℂ}

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem scale (n : ℕ) : 2 * (n + 1 : ℝ) * step n = 1 :=
  mul_one_div_cancel (by positivity)

theorem offset_bounds (i : Fin n) :
    0 ≤ 2 * i.val * step n ∧ 2 * i.val * step n ≤ 1 - 2 * step n := by
  have hs := step_pos n
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  exact ⟨by positivity, by nlinarith [scale n]⟩

theorem width_pos (hr : necklaceRadius 5 ≤ r) (n : ℕ) : 0 < width r n := by
  have := two_lt_necklaceRadius_five.trans_le hr
  have := step_pos n
  unfold width
  positivity

private theorem widths (hr : necklaceRadius 5 ≤ r) (n : ℕ) :
    2 * width r n < 1 ∧ 4 * (r + 1) * width r n < step n ^ 2 := by
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  have hs := step_pos n
  have hs' : step n ≤ 1 / 2 := by nlinarith [scale n, Nat.cast_nonneg (α := ℝ) n]
  have he : width r n * (8 * (r + 1)) = step n ^ 2 := div_mul_cancel₀ _ (by linarith)
  constructor <;> nlinarith [width_pos hr n]

theorem valid_seed (hr : necklaceRadius 5 ≤ r) (i : Fin n) {z : ℂ}
    (hz : z ∈ closedBall (seed i) (width r n)) : seedThreshold 5 z ≤ r := by
  change z ∈ closedSublevel r
  have ht := criticalRadius_five_lt_necklaceRadius.le.trans hr
  rw [(closedSublevel_eq_closedUnion_iff ht).mpr hr]
  left
  apply mem_closedBall.mpr
  refine (dist_triangle _ (seed i) _).trans ?_
  have h : dist (seed i) leftCenter ≤ 1 := by
    rw [dist_eq_norm, seed, leftCenter, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(offset_bounds i).1, (offset_bounds i).2, step_pos n]
  linarith [mem_closedBall.mp hz, (widths hr n).1, two_lt_necklaceRadius_five]

private def cut (n k : ℕ) : ℝ := (2 * k - 1 : ℝ) * step n

private theorem cut_bounds (i : Fin n) (k : ℕ) :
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

private theorem chord (hr : necklaceRadius 5 ≤ r) {l u : ℕ} (h : l ≤ u) (hu : u ≤ n) :
    ∃ p : ℂ, ∀ i : Fin n,
      (dist (p + seed i) rightCenter + 2 * width r n < r ∧ l ≤ i.val ∧ i.val < u) ∨
      (r + 2 * width r n < dist (p + seed i) rightCenter ∧
        r + 2 * width r n < dist (p + seed i) leftCenter ∧ ¬ (l ≤ i.val ∧ i.val < u)) := by
  let a := cut n l
  let b := cut n u
  let y := Real.sqrt (r ^ 2 - ((b - a) / 2) ^ 2)
  have hs := step_pos n
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  have ha : -step n ≤ a := by unfold a cut; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hb : b ≤ 1 - step n := by
    have : (u : ℝ) ≤ n := by exact_mod_cast hu
    unfold b cut
    nlinarith [scale n]
  have hab : a ≤ b := by
    have : (l : ℝ) ≤ u := by exact_mod_cast h
    unfold a b cut
    nlinarith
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
  obtain ⟨hw, hgap⟩ := widths hr n
  have hw' := width_pos hr n
  have miss {D : ℝ} (hD : 0 ≤ D) (h : r ^ 2 + step n ^ 2 ≤ D ^ 2) :
      r + 2 * width r n < D := by
    apply (sq_lt_sq₀ (by positivity) hD).mp
    nlinarith
  by_cases hin : l ≤ i.val ∧ i.val < u
  · have h₁ : step n ≤ x - a := by linarith [(cut_bounds i l).1 hin.1]
    have h₂ : step n ≤ b - x := by linarith [(cut_bounds i u).2 hin.2]
    refine .inl ⟨?_, hin⟩
    rw [← lt_sub_iff_add_lt]
    apply (sq_lt_sq₀ dist_nonneg (by linarith)).mp
    nlinarith [mul_le_mul h₁ h₂ hs.le (hs.le.trans h₁)]
  refine .inr ⟨miss dist_nonneg ?_, miss dist_nonneg ?_, hin⟩
  · rw [hdist]
    rcases lt_or_ge i.val l with hi | hi
    · have h₁ : step n ≤ a - x := by linarith [(cut_bounds i l).2 hi]
      have h₂ : step n ≤ b - x := by linarith
      nlinarith [mul_le_mul h₁ h₂ hs.le (hs.le.trans h₁)]
    · have h₂ : step n ≤ x - b := by
        linarith [(cut_bounds i u).1 (le_of_not_gt fun h ↦ hin ⟨hi, h⟩)]
      have h₁ : step n ≤ x - a := by linarith
      nlinarith [mul_le_mul h₁ h₂ hs.le (hs.le.trans h₁)]
  · rw [hleft]
    have h₁ : step n ≤ a + 2 - x := by linarith [(offset_bounds i).2]
    have h₂ : step n ≤ b + 2 - x := by linarith
    exact add_le_add le_rfl (by rw [sq]; exact mul_le_mul h₁ h₂ hs.le (hs.le.trans h₁))

/-- Every interval of indices has a single weight-zero test outside the given erasure.
The same test works throughout each closed seed packet. -/
theorem interval_test (hr : necklaceRadius 5 ≤ r) (n : ℕ)
    (hE : ¬ RelativelyDense E) (l u : ℕ) (h : l ≤ u) :
    ∃ a : Label, weight a = 0 ∧ internal a ∉ E ∧
      ∀ i : Fin n, ∀ z ∈ closedBall (seed i) (width r n),
        internal a ∈ sample z 0 r ↔ l ≤ i.val ∧ i.val < u := by
  obtain ⟨p, hp⟩ := chord hr (min_le_min_right n h) (min_le_right u n)
  have hd := relativelyDense_internal (isOpen_ball (x := p) (ε := width r n))
    ⟨p, mem_ball_self (width_pos hr n)⟩
  obtain ⟨a, ha, he, hb⟩ : ∃ a : Label, weight a = 0 ∧ internal a ∉ E ∧
      2 * proj a ∈ ball p (width r n) := by
    by_contra hn
    apply hE
    apply hd.mono
    rintro _ ⟨a, ha, rfl, hb⟩
    exact by_contra fun he ↦ hn ⟨a, ha, he, hb⟩
  refine ⟨a, ha, he, fun i z hz ↦ ?_⟩
  have ht := criticalRadius_five_lt_necklaceRadius.trans_le hr
  rw [sample_eq_row ht (valid_seed hr i hz), endpoint_zero_index, map_zero, mul_zero,
    add_zero, internal_mem_row_iff ha, sub_neg_eq_add,
    (closedSublevel_eq_closedUnion_iff ht.le).mpr hr]
  have hdist : dist (2 * proj a + z) (p + seed i) ≤ 2 * width r n := by
    rw [two_mul (width r n)]
    exact (dist_add_add_le ..).trans (add_le_add (mem_ball.mp hb).le (mem_closedBall.mp hz))
  have hi := i.isLt
  rcases hp i with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · refine iff_of_true (Or.inr (mem_closedBall.mpr ?_)) (by omega)
    linarith [dist_triangle (2 * proj a + z) (p + seed i) rightCenter]
  · refine iff_of_false ?_ (by omega)
    rw [dist_comm] at hdist
    rintro (hm | hm)
    · linarith [dist_triangle (p + seed i) (2 * proj a + z) leftCenter,
        show dist (2 * proj a + z) leftCenter ≤ r from mem_closedBall.mp hm]
    · linarith [dist_triangle (p + seed i) (2 * proj a + z) rightCenter,
        show dist (2 * proj a + z) rightCenter ≤ r from mem_closedBall.mp hm]

end TDCSG.Walls.AdaptiveRow
