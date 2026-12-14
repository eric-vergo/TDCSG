/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # First angular moments of an unordered radial envelope

The radial bins and their observations are finite. A frame records exactly the moments of
equally spaced directions needed by the decoder. The center coordinates in these statements
are displacements multiplied by a reference radius.
-/

@[expose] public section

open scoped BigOperators

namespace TDCSG.Smoothing.EdgeRecovery

variable {ι : Type*} [Fintype ι]

/-- The weighted mean of a finite list of radial readings. -/
def mean (w f : ι → ℝ) : ℝ :=
  ∑ i, w i * f i

/-- The moments needed to recover the constant and linear angular terms of a radial reading. -/
structure Frame (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  x : ι → ℝ
  y : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  abs_x_le : ∀ i, |x i| ≤ 1
  abs_y_le : ∀ i, |y i| ≤ 1
  mass : mean weight (fun _ ↦ 1) = 1
  mean_x : mean weight x = 0
  mean_y : mean weight y = 0
  mean_xx : mean weight (fun i ↦ x i * x i) = 1 / 2
  mean_xy : mean weight (fun i ↦ x i * y i) = 0
  mean_yy : mean weight (fun i ↦ y i * y i) = 1 / 2

/-- The coordinate error of a center in the scaled coordinates. -/
def centerError (c z : ℝ × ℝ) : ℝ :=
  |c.1 - z.1| + |c.2 - z.2|

/-- The radial reading produced by an affine shift of the trial center. -/
def Frame.affine (F : Frame ι) (base : ℝ) (c z : ℝ × ℝ) (i : ι) : ℝ :=
  base - 2 * ((c.1 - z.1) * F.x i + (c.2 - z.2) * F.y i)

/-- Update a center using only its two first moments of observed squared radii. -/
def Frame.update (F : Frame ι) (reading : (ℝ × ℝ) → ι → ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 + mean F.weight (fun i ↦ reading c i * F.x i),
    c.2 + mean F.weight (fun i ↦ reading c i * F.y i))

/-- A finite blind fit can repeatedly recompute the radial envelope at the updated center. -/
def Frame.fit (F : Frame ι) (reading : (ℝ × ℝ) → ι → ℝ) (c : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => c
  | n + 1 => F.update reading (F.fit reading c n)

private theorem mean_add (w f g : ι → ℝ) :
    mean w (fun i ↦ f i + g i) = mean w f + mean w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_mul (w f : ι → ℝ) (a : ℝ) :
    mean w (fun i ↦ a * f i) = a * mean w f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

private theorem abs_mean_mul_le (F : Frame ι) (e g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    |mean F.weight (fun i ↦ e i * g i)| ≤ mean F.weight (fun i ↦ |e i|) := by
  unfold mean
  calc
    |∑ i, F.weight i * (e i * g i)| ≤ ∑ i, |F.weight i * (e i * g i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, F.weight i * |e i| := by
      gcongr with i
      rw [abs_mul, abs_of_nonneg (F.weight_nonneg i), abs_mul]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (F.weight_nonneg i) (abs_nonneg _)) (hg i)

private theorem Frame.mean_affine (F : Frame ι) (base : ℝ) (c z : ℝ × ℝ) :
    mean F.weight (F.affine base c z) = base := by
  calc
    _ = mean F.weight (fun i ↦ base * 1 + (-2 * (c.1 - z.1)) * F.x i +
        (-2 * (c.2 - z.2)) * F.y i) := by
          congr 1
          funext i
          unfold Frame.affine
          ring
    _ = _ := by rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul,
      F.mass, F.mean_x, F.mean_y]; ring

private theorem Frame.first_affine_x (F : Frame ι) (base : ℝ) (c z : ℝ × ℝ) :
    mean F.weight (fun i ↦ F.affine base c z i * F.x i) = z.1 - c.1 := by
  calc
    _ = mean F.weight (fun i ↦ base * F.x i + (-2 * (c.1 - z.1)) * (F.x i * F.x i) +
        (-2 * (c.2 - z.2)) * (F.x i * F.y i)) := by
          congr 1
          funext i
          unfold Frame.affine
          ring
    _ = _ := by rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul,
      F.mean_x, F.mean_xx, F.mean_xy]; ring

private theorem Frame.first_affine_y (F : Frame ι) (base : ℝ) (c z : ℝ × ℝ) :
    mean F.weight (fun i ↦ F.affine base c z i * F.y i) = z.2 - c.2 := by
  calc
    _ = mean F.weight (fun i ↦ base * F.y i + (-2 * (c.1 - z.1)) * (F.x i * F.y i) +
        (-2 * (c.2 - z.2)) * (F.y i * F.y i)) := by
          congr 1
          funext i
          unfold Frame.affine
          ring
    _ = _ := by rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul,
      F.mean_y, F.mean_xy, F.mean_yy]; ring

/-- The constant moment estimates the baseline within the mean absolute radial model error. -/
theorem Frame.baseline_error (F : Frame ι) (m : ι → ℝ) (c z : ℝ × ℝ) (base : ℝ) :
    |mean F.weight m - base| ≤ mean F.weight (fun i ↦ |m i - F.affine base c z i|) := by
  have hm : mean F.weight m = base + mean F.weight (fun i ↦ m i - F.affine base c z i) := by
    calc
      _ = mean F.weight (F.affine base c z) +
          mean F.weight (fun i ↦ m i - F.affine base c z i) := by
            rw [← mean_add]
            congr 1
            funext i
            ring
      _ = _ := by rw [F.mean_affine]
  rw [hm, add_sub_cancel_left]
  simpa using abs_mean_mul_le F (fun i ↦ m i - F.affine base c z i)
    (fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- One first-moment update removes the affine error, leaving at most twice the mean
absolute radial model error. -/
theorem Frame.update_error (F : Frame ι) (reading : (ℝ × ℝ) → ι → ℝ) (c z : ℝ × ℝ)
    (base : ℝ) :
    centerError (F.update reading c) z ≤
      2 * mean F.weight (fun i ↦ |reading c i - F.affine base c z i|) := by
  let e : ι → ℝ := fun i ↦ reading c i - F.affine base c z i
  have split (g : ι → ℝ) :
      mean F.weight (fun i ↦ reading c i * g i) =
        mean F.weight (fun i ↦ F.affine base c z i * g i) +
          mean F.weight (fun i ↦ e i * g i) := by
    rw [← mean_add]
    congr 1
    funext i
    dsimp [e]
    ring
  unfold centerError Frame.update
  dsimp only
  rw [split F.x, split F.y, F.first_affine_x, F.first_affine_y]
  have h (a b s : ℝ) : a + (b - a + s) - b = s := by ring
  rw [h, h]
  linarith [abs_mean_mul_le F e F.x F.abs_x_le, abs_mean_mul_le F e F.y F.abs_y_le]

/-- With an exact affine reading, one update recovers the center and the constant moment
recovers the baseline. -/
theorem Frame.exact_recovery (F : Frame ι) (reading : (ℝ × ℝ) → ι → ℝ)
    (c z : ℝ × ℝ) (base : ℝ) (h : reading c = F.affine base c z) :
    F.update reading c = z ∧ mean F.weight (reading c) = base := by
  have hcenter := F.update_error reading c z base
  rw [h] at hcenter
  simp only [sub_self, abs_zero, mean, mul_zero, Finset.sum_const_zero, centerError] at hcenter
  refine ⟨Prod.ext ?_ ?_, h ▸ F.mean_affine base c z⟩
  · have hz : |(F.update reading c).1 - z.1| = 0 := by
      linarith [abs_nonneg ((F.update reading c).2 - z.2),
        abs_nonneg ((F.update reading c).1 - z.1)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · have hz : |(F.update reading c).2 - z.2| = 0 := by
      linarith [abs_nonneg ((F.update reading c).1 - z.1),
        abs_nonneg ((F.update reading c).2 - z.2)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- A local error bound propagates through every iteration. The second term is the
accumulated bias, expressed without division even when the contraction factor vanishes. -/
theorem Frame.fit_error (F : Frame ι) (reading : (ℝ × ℝ) → ι → ℝ)
    (c z : ℝ × ℝ) {θ E H : ℝ} (hθ : 0 ≤ θ)
    (hc : centerError c z ≤ H) (hH : 2 * E + θ * H ≤ H)
    (hmodel : ∀ w, centerError w z ≤ H → ∃ base,
      mean F.weight (fun i ↦ |reading w i - F.affine base w z i|) ≤
        E + θ / 2 * centerError w z)
    (n : ℕ) :
    centerError (F.fit reading c n) z ≤ H ∧
      centerError (F.fit reading c n) z ≤
        θ ^ n * centerError c z + 2 * E * ∑ j ∈ Finset.range n, θ ^ j := by
  induction n with
  | zero => simpa [Frame.fit] using hc
  | succ n ih =>
    obtain ⟨base, hbase⟩ := hmodel (F.fit reading c n) ih.1
    have hstep : centerError (F.fit reading c (n + 1)) z ≤
        2 * E + θ * centerError (F.fit reading c n) z := by
      have h := F.update_error reading (F.fit reading c n) z base
      rw [Frame.fit]
      linarith
    constructor
    · linarith [mul_le_mul_of_nonneg_left ih.1 hθ]
    · have hgeom :
          (∑ j ∈ Finset.range (n + 1), θ ^ j) =
            1 + θ * ∑ j ∈ Finset.range n, θ ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, pow_succ', add_comm]
      have hiter := mul_le_mul_of_nonneg_left ih.2 hθ
      rw [hgeom, pow_succ']
      nlinarith

omit [Fintype ι] in
/-- The largest absolute residual of a signed bump identifies its sign and localizes its bin.
The bounds use the sampling deficit `δ` and error in the residual after subtracting the fitted
baseline. -/
theorem peak_estimate {a δ η σ : ℝ} (ha : 0 < a) (hσ : |σ| = 1)
    {b m : ι → ℝ} (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (herr : ∀ i, |m i - σ * a * b i| ≤ η)
    {i j : ι} (hnear : 1 - δ ≤ b i) (hmax : |m i| ≤ |m j|) :
    a * (1 - δ) - η ≤ |m j| ∧ |m j| ≤ a + η ∧
      1 - δ - 2 * η / a ≤ b j ∧
      (2 * η < a * (1 - δ) → 0 < σ * m j) := by
  have hmag (k : ι) : |σ * a * b k| = a * b k := by
    rw [abs_mul, abs_mul, hσ, abs_of_nonneg ha.le, abs_of_nonneg (hb k).1, one_mul]
  have hdiff (k : ι) : |(|m k| - a * b k)| ≤ η := by
    rw [← hmag k]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (herr k)
  have hi := (abs_le.mp (hdiff i)).1
  have hj := (abs_le.mp (hdiff j)).2
  have hlo : a * (1 - δ) - η ≤ |m j| := by
    linarith [mul_le_mul_of_nonneg_left hnear ha.le]
  refine ⟨hlo, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (hb j).2 ha.le]
  · have h : 1 - δ - 2 * η / a ≤ b j := by
      have hx : (1 - δ - 2 * η / a) * a ≤ b j * a := by
        rw [sub_mul, div_mul_cancel₀ _ ha.ne']
        nlinarith
      exact le_of_mul_le_mul_right hx ha
    exact h
  · intro hsign
    have hstrong : η < |m j| := by linarith
    rcases abs_eq (show 0 ≤ (1 : ℝ) by norm_num) |>.mp hσ with h | h
    · rw [h, one_mul]
      by_contra! hm
      have hbound := (abs_le.mp (herr j)).1
      rw [h, one_mul] at hbound
      rw [abs_of_nonpos hm] at hstrong
      nlinarith [(hb j).1]
    · rw [h, neg_one_mul]
      by_contra! hm
      have hbound := (abs_le.mp (herr j)).2
      rw [h, neg_one_mul] at hbound
      rw [abs_of_nonneg (by linarith : 0 ≤ m j)] at hstrong
      nlinarith [(hb j).1]

omit [Fintype ι] in
/-- Uniform error of size at least the amplitude already admits a common observation for
opposite signs, even when the baseline and bump shape are supplied. -/
theorem opposite_sign_overlap {a η : ℝ} (ha : 0 ≤ a) (hη : a ≤ η)
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    ∃ m : ι → ℝ, (∀ i, |m i - a * b i| ≤ η) ∧ (∀ i, |m i + a * b i| ≤ η) := by
  refine ⟨fun _ ↦ 0, ?_, ?_⟩
  · intro i
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg ha (hb i).1)]
    exact (mul_le_of_le_one_right ha (hb i).2).trans hη
  · intro i
    rw [zero_add, abs_of_nonneg (mul_nonneg ha (hb i).1)]
    exact (mul_le_of_le_one_right ha (hb i).2).trans hη

/-- A lower bound on a sampled exponential bump gives a quantitative bound on its cosine
distance from the fast direction. -/
theorem direction_estimate {k u b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (h : b ≤ Real.exp (-k * (1 - u))) :
    1 - u ≤ -Real.log b / k := by
  have hlog := Real.strictMonoOn_log.monotoneOn hb (Real.exp_pos _)
    h
  rw [Real.log_exp] at hlog
  apply (le_div_iff₀ hk).2
  linarith

/-- The predicted leading squared-radius amplitude in physical coordinates. -/
noncomputable def amplitude (ratio α β d r : ℝ) : ℝ :=
  ratio / β * Real.exp (-(β - α) * r ^ 2 + 2 * β * d * r - β * d ^ 2)

/-- Dividing lengths by the center separation changes both rates by its square. The
amplitude from the resulting chart is converted back by the same square. -/
theorem amplitude_rescale (ratio α β r : ℝ) {d : ℝ} (hd : d ≠ 0) (hβ : β ≠ 0) :
    d ^ 2 * amplitude ratio (α * d ^ 2) (β * d ^ 2) 1 (r / d) =
      amplitude ratio α β d r := by
  unfold amplitude
  have hexponent :
      -(β * d ^ 2 - α * d ^ 2) * (r / d) ^ 2 +
          2 * (β * d ^ 2) * 1 * (r / d) - β * d ^ 2 * 1 ^ 2 =
        -(β - α) * r ^ 2 + 2 * β * d * r - β * d ^ 2 := by
    field_simp
  rw [hexponent, ← mul_assoc]
  congr 1
  field_simp

end TDCSG.Smoothing.EdgeRecovery
