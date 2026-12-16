/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric sums for strict triangles
-/

public section

namespace TDCSG.Walls.TriangleFilter

open scoped ComplexConjugate

variable {a b c : ℝ} {X Y q : ℂ}

/-- A strict triangle gives a nonreal unit phase with the prescribed cosine. -/
theorem unit_root (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hac : b < a + c) (hbc : a < b + c) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ q ≠ conj q ∧ a ^ 2 + b ^ 2 + 2 * a * b * q.re = c ^ 2 := by
  let u := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
  have hu : 2 * a * b * u = c ^ 2 - a ^ 2 - b ^ 2 :=
    mul_div_cancel₀ _ (by positivity)
  have hl : -1 < u := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * a * b)
    rw [hu]
    nlinarith [mul_pos (sub_pos.mpr hac) (sub_pos.mpr hbc)]
  have hr : u < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * a * b)
    rw [hu]
    nlinarith
  have hv : 0 < 1 - u ^ 2 := by nlinarith
  refine ⟨⟨u, √(1 - u ^ 2)⟩, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    change √(u * u + √(1 - u ^ 2) * √(1 - u ^ 2)) = 1
    rw [Real.mul_self_sqrt hv.le, ← sq, add_sub_cancel, Real.sqrt_one]
  · intro h
    have h' : √(1 - u ^ 2) = -√(1 - u ^ 2) := congrArg Complex.im h
    linarith [Real.sqrt_pos.mpr hv]
  · change a ^ 2 + b ^ 2 + 2 * a * b * u = c ^ 2
    linarith

private theorem real_part_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 1) (hq : a ^ 2 + b ^ 2 + 2 * a * b * q.re = c ^ 2)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    a * b * |2 * X.re - 2 * q.re| ≤ ‖(a : ℂ) + b * X + c * Y‖ := by
  let Z : ℂ := a + b * X
  have hZ : ‖Z‖ + c ≤ 1 := by
    have h := norm_add_le (a : ℂ) (b * X)
    rw [norm_mul, hX, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le] at h
    unfold Z
    linarith
  have hdiff : |‖Z‖ - c| ≤ ‖Z + c * Y‖ := by
    simpa [norm_mul, hY, Complex.norm_real, Real.norm_of_nonneg hc.le] using
      abs_norm_sub_norm_le Z (-(c * Y))
  have hsq : ‖Z‖ ^ 2 - c ^ 2 = a * b * (2 * X.re - 2 * q.re) := by
    have hx : X.re * X.re + X.im * X.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hX, one_pow]
    unfold Z
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im]
    linear_combination b ^ 2 * hx + hq
  rw [← abs_of_pos (mul_pos ha hb), ← abs_mul, ← hsq, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖Z‖ + c)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hZ).trans hdiff

private theorem distance_product (hq : ‖q‖ = 1) (hX : ‖X‖ = 1) :
    ‖1 - q * X‖ * ‖1 - conj q * X‖ = |2 * X.re - 2 * q.re| := by
  have hprod : (1 - q * X) * (1 - conj q * X) =
      X * ((X + conj X) - (q + conj q)) := by
    have h₁ : X * conj X = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hX, one_pow, Complex.ofReal_one]
    have h₂ : q * conj q = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hq, one_pow, Complex.ofReal_one]
    linear_combination X ^ 2 * h₂ - h₁
  rw [← norm_mul, hprod, norm_mul, hX, one_mul, Complex.add_conj, Complex.add_conj,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem near_root (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 1)
    (hq : ‖q‖ = 1) (hsep : q ≠ conj q) (heq : a ^ 2 + b ^ 2 + 2 * a * b * q.re = c ^ 2)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    min ‖1 - q * X‖ ‖1 - conj q * X‖ ≤
      2 / (a * b * ‖q - conj q‖) * ‖(a : ℂ) + b * X + c * Y‖ := by
  have hdist : ‖q - conj q‖ ≤ ‖1 - q * X‖ + ‖1 - conj q * X‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (q * X) 1 (conj q * X)
    rw [← sub_mul, norm_mul, hX, mul_one, norm_sub_rev _ 1] at h
    exact h
  have hmin (s u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : s ≤ u + v) :
      min u v * s ≤ 2 * (u * v) := by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv]
      nlinarith
    · rw [min_eq_right hvu]
      nlinarith
  have hp := hmin _ _ _ (norm_nonneg _) (norm_nonneg _) hdist
  rw [distance_product hq hX] at hp
  have hpos : 0 < ‖q - conj q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsep)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hp (mul_pos ha hb).le,
    real_part_bound ha hb hc hs heq hX hY]

private theorem damping {n : ℕ} (hn : 0 < n) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r ^ n ≤ 1 / 2 ∧ n * (1 - r) ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨n / ((n : ℝ) + 1), by positivity, ?_, ?_, ?_⟩
  · exact div_le_one_of_le₀ (by linarith) (by positivity)
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (n : ℝ) by
      exact le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) n
    rw [mul_one_div, div_self hn'.ne',
      show 1 + 1 / (n : ℝ) = (n + 1) / (n : ℝ) by field_simp, div_pow] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp at h
    linarith
  · field_simp
    linarith

private theorem scalar_bound {n t D K S δ : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (htD : n ^ 2 * D ^ 2 * t ≤ 1) (hδ : 0 ≤ δ) (hl : 1 / 2 ≤ S * δ)
    (hu : n * δ ≤ 1 + n * (K * D)) :
    n ^ 2 * t ≤ 8 * (1 + K ^ 2) * S ^ 2 := by
  have h₁ : 1 ≤ 4 * (S * δ) ^ 2 := by nlinarith
  have h₂ : (n * δ) ^ 2 * t ≤ 2 * (1 + K ^ 2) := by
    calc
      _ ≤ (1 + n * (K * D)) ^ 2 * t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hn hδ) hu 2) ht
      _ ≤ 2 * (t + K ^ 2 * (n ^ 2 * D ^ 2 * t)) := by
        linarith only [mul_nonneg (sq_nonneg (1 - n * (K * D))) ht]
      _ ≤ _ := by linarith only [ht', mul_le_mul_of_nonneg_left htD (sq_nonneg K)]
  calc
    _ ≤ 4 * (S * δ) ^ 2 * (n ^ 2 * t) := le_mul_of_one_le_left (by positivity) h₁
    _ = 4 * S ^ 2 * ((n * δ) ^ 2 * t) := by ring
    _ ≤ 4 * S ^ 2 * (2 * (1 + K ^ 2)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

private theorem sum_bound {n : ℕ} {r t K D : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hrn : r ^ n ≤ 1 / 2) (hgap : n * (1 - r) ≤ 1)
    (hq : ‖q‖ = 1) (hX : ‖X‖ = 1) (hnear : ‖1 - q * X‖ ≤ K * D)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htD : (n : ℝ) ^ 2 * D ^ 2 * t ≤ 1) :
    (n : ℝ) ^ 2 * t ≤ 8 * (1 + K ^ 2) * ‖∑ k ∈ Finset.range n, ((r : ℂ) * q * X) ^ k‖ ^ 2 := by
  let Z := (r : ℂ) * q * X
  refine scalar_bound (by positivity) ht ht' htD (norm_nonneg (1 - Z)) ?_ ?_
  · rw [← norm_mul, geom_sum_mul_neg]
    have h := norm_sub_norm_le (1 : ℂ) (Z ^ n)
    rw [norm_one, norm_pow, show ‖Z‖ = r by
      simp [Z, hX, hq, Complex.norm_real, Real.norm_of_nonneg hr]] at h
    exact le_trans (by linarith : 1 / 2 ≤ 1 - r ^ n) h
  · have hu : ‖1 - Z‖ ≤ K * D + (1 - r) := by
      apply (norm_sub_le_norm_sub_add_norm_sub 1 (q * X) Z).trans
      apply add_le_add hnear
      rw [show q * X - Z = ((1 - r : ℝ) : ℂ) * (q * X) by unfold Z; push_cast; ring,
        norm_mul, norm_mul, hq, hX, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr')]
      simp
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n), hgap]

/-- Two damped geometric sums dominate the weighted scale `n² t` of a normalized
strict triangle, with a constant independent of the scale and both unit phases. -/
theorem majorant (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hac : b < a + c) (hbc : a < b + c) (hs : a + b + c = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
      ∀ X Y : ℂ, ‖X‖ = 1 → ‖Y‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (n : ℝ) ^ 2 * ‖(a : ℂ) + b * X + c * Y‖ ^ 2 * t ≤ 1 →
        (n : ℝ) ^ 2 * t ≤ C * (‖∑ k ∈ Finset.range n, (z * X) ^ k‖ ^ 2 +
          ‖∑ k ∈ Finset.range n, (w * X) ^ k‖ ^ 2) := by
  obtain ⟨q, hq, hsep, heq⟩ := unit_root ha hb hc hab hac hbc
  let K := 2 / (a * b * ‖q - conj q‖)
  refine ⟨8 * (1 + K ^ 2), by positivity, ?_⟩
  intro n hn
  obtain ⟨r, hr, hr', hrn, hgap⟩ := damping hn
  have hq' : ‖conj q‖ = 1 := (Complex.norm_conj q).trans hq
  refine ⟨r * q, r * conj q, ?_, ?_, ?_⟩
  · simpa [norm_mul, hq, Complex.norm_real, Real.norm_of_nonneg hr] using hr'
  · simpa [norm_mul, hq', hq, Complex.norm_real, Real.norm_of_nonneg hr] using hr'
  intro X Y hX hY t ht ht' htD
  rcases min_le_iff.mp (near_root ha hb hc hs hq hsep heq hX hY) with h | h
  · exact (sum_bound hr hr' hrn hgap hq hX h ht ht' htD).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  · exact (sum_bound hr hr' hrn hgap hq' hX h ht ht' htD).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

end TDCSG.Walls.TriangleFilter
