/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.BoxHeightCheck
public import TDCSG.Supercritical.HeightSector

/-! # Correctness of the four-switch path test -/

public section

namespace TDCSG.Supercritical.Height.Mixed.Boxes

open scoped ComplexConjugate

private theorem mul_dist {x y u v : ℂ} {s t a b : ℝ}
    (hx : ‖x - u‖ ≤ s) (hy : ‖y - v‖ ≤ t) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖x * y - u * v‖ ≤ s * (t + b) + a * t := by
  have hy' : ‖y‖ ≤ t + b := by linarith [norm_sub_norm_le y v]
  rw [show x * y - u * v = (x - u) * y + u * (y - v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hu hy (norm_nonneg _) ((norm_nonneg _).trans hu))

private theorem sub_dist {x y : Gauss} {u v : ℂ} {s t : ℝ}
    (hx : ‖x.val Q - u‖ ≤ s) (hy : ‖y.val Q - v‖ ≤ t) :
    ‖(x.sub y).val Q - (u - v)‖ ≤ s + t := by
  rw [Gauss.val_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

private theorem add_dist {x y : Gauss} {u v : ℂ} {s t : ℝ}
    (hx : ‖x.val Q - u‖ ≤ s) (hy : ‖y.val Q - v‖ ≤ t) :
    ‖(x.add y).val Q - (u + v)‖ ≤ s + t := by
  have h : (x.add y).val Q = x.val Q + y.val Q := by
    apply Complex.ext <;> simp [Gauss.add, Gauss.val, add_div]
  rw [h, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

private theorem twice_dist {x : Gauss} {u : ℂ} {s : ℝ} (hx : ‖x.val Q - u‖ ≤ s) :
    ‖x.twice.val Q - 2 * u‖ ≤ s + s := by
  rw [two_mul]
  exact add_dist hx hx

variable {F : Frame} {α β : ℂ} {c : Cell} {z : ℂ}

private theorem dir_dist (hα : Represents F.p F.a α) (hβ : Represents F.q F.b β)
    (i j : ℕ) : ‖(F.dir i j).val Q - α ^ i * β ^ j‖ ≤ 0.00001 := by
  rw [Frame.dir, Q, Gauss.val_mul]
  refine (mul_dist (hα.2.2 i) (hβ.2.2 j) (a := 1) (b := 1) ?_ ?_).trans ?_
  · rw [norm_pow, hα.2.1, one_pow]
  · rw [norm_pow, hβ.2.1, one_pow]
  · norm_num

private theorem gain_bound {e f g h : ℂ} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hg : ‖g‖ = 1) (hh : ‖h‖ = 1) (k : ℕ) :
    ‖f ^ k - e ^ k + (h ^ k - g ^ k)‖ ≤ 4 := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  norm_num [norm_pow, he, hf, hg, hh]

private theorem available (hα : Represents F.p F.a α) (hβ : Represents F.q F.b β)
    (hz : Contains c z) {P : Path} (hp : legal F c P) :
    ∃ u : ℂ, Gain F.a F.b F.k z u ∧ ‖u‖ ≤ 4 ∧ ‖(gain F P).val Q - u‖ ≤ 0.00004 := by
  let e := α ^ P.i
  let f := α ^ P.i * β ^ P.j
  let g := α ^ P.l * β ^ P.j
  let h := α ^ P.l * β ^ P.r
  have he : ‖e‖ = 1 := by simp [e, norm_pow, hα.2.1]
  have hf : ‖f‖ = 1 := by simp [f, norm_pow, hα.2.1, hβ.2.1]
  have hg : ‖g‖ = 1 := by simp [g, norm_pow, hα.2.1, hβ.2.1]
  have hh : ‖h‖ = 1 := by simp [h, norm_pow, hα.2.1, hβ.2.1]
  simp only [legal, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hp
  have de := twice_dist (dir_dist hα hβ P.i 0)
  rw [pow_zero, mul_one] at de
  have df := sub_dist de (twice_dist (dir_dist hα hβ P.i P.j))
  have dg := add_dist df (twice_dist (dir_dist hα hβ P.l P.j))
  have dh := sub_dist dg (twice_dist (dir_dist hα hβ P.l P.r))
  refine ⟨_, ⟨e, f, g, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩,
    gain_bound he hf hg hh F.k, ?_⟩
  · rw [show e = α ^ P.i from rfl, ← pow_mul, mul_comm, pow_mul, hα.1, one_pow]
  · exact safe_of_within hz h₁ (de.trans (by norm_num))
  · have e₀ := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
    rw [show f = e * β ^ P.j from rfl, mul_div_cancel_left₀ _ e₀,
      ← pow_mul, mul_comm, pow_mul, hβ.1, one_pow]
  · have hsafe := safe_of_within hz h₂ (df.trans (by norm_num))
    rw [show 2 * f - (2 * e - z) = -(2 * e - 2 * f - z) by ring]
    simpa only [Safe, norm_neg] using hsafe
  · have hβ₀ : β ^ P.j ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_pow, hβ.2.1])
    dsimp [g, f]
    rw [mul_div_mul_right _ _ hβ₀, div_pow, ← pow_mul, ← pow_mul, mul_comm P.l,
      mul_comm P.i, pow_mul, pow_mul, hα.1, one_pow, one_pow, div_one]
  · rw [show 2 * g - (2 * f - (2 * e - z)) = 2 * e - 2 * f + 2 * g - z by ring]
    exact safe_of_within hz h₃ (dg.trans (by norm_num))
  · have hα₀ : α ^ P.l ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_pow, hα.2.1])
    dsimp [h, g]
    rw [mul_div_mul_left _ _ hα₀, div_pow, ← pow_mul, ← pow_mul, mul_comm P.r,
      mul_comm P.j, pow_mul, pow_mul, hβ.1, one_pow, one_pow, div_one]
  · have hsafe := safe_of_within hz h₄ (dh.trans (by norm_num))
    rw [show 2 * h - (2 * g - (2 * f - (2 * e - z))) =
      -(2 * e - 2 * f + 2 * g - 2 * h - z) by ring]
    simpa only [Safe, norm_neg] using hsafe
  · have he' := dir_dist hα hβ (P.i * F.k) 0
    rw [pow_zero, mul_one] at he'
    simp only [f, e, h, g, mul_pow, ← pow_mul]
    exact (add_dist (sub_dist (dir_dist hα hβ _ _) he')
      (sub_dist (dir_dist hα hβ _ _) (dir_dist hα hβ _ _))).trans (by norm_num)

private theorem positive {x y : Gauss} {u v : ℂ} (hu : ‖u‖ ≤ 4) (hv : ‖v‖ ≤ 4)
    (hx : ‖x.val Q - u‖ ≤ 0.00004) (hy : ‖y.val Q - v‖ ≤ 0.00004)
    (h : left x y) : 0 < det u v := by
  have hx' : ‖conj (x.val Q) - conj u‖ ≤ 0.00004 := by
    rwa [← map_sub, Complex.norm_conj]
  have hu' : ‖conj u‖ ≤ 4 := by rwa [Complex.norm_conj]
  have ht := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (mul_dist hx' hy hu' hv))
  have hd : (500000000000000000000000000000 : ℝ) ≤
      (x.x : ℝ) * y.y - (x.y : ℝ) * y.x := by
    exact_mod_cast (show 500000000000000000000000000000 ≤ x.x * y.y - x.y * y.x from
      of_decide_eq_true h)
  simp only [det, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Gauss.val, Q, S] at ht ⊢
  norm_num at ht
  linarith only [hd, ht]

theorem triple_of_checked (hα : Represents F.p F.a α) (hβ : Represents F.q F.b β)
    (hz : Contains c z) {P R T : Path} (hc : checked F c P R T) : Triple F.a F.b F.k z := by
  simp only [checked, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, hp⟩, hr⟩, ht⟩ := hc
  obtain ⟨u, gu, hu, du⟩ := available hα hβ hz h₁
  obtain ⟨v, gv, hv, dv⟩ := available hα hβ hz h₂
  obtain ⟨w, gw, hw, dw⟩ := available hα hβ hz h₃
  exact ⟨u, v, w, gu, gv, gw, positive hu hv du dv hp,
    positive hv hw dv dw hr, positive hw hu dw du ht⟩

end TDCSG.Supercritical.Height.Mixed.Boxes
