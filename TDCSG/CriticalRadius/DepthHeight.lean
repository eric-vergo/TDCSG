/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.DepthHeightSupport
import TDCSG.Finiteness

/-!
# Height and separation of squared frame thresholds

The two or three supporting contacts yield an integral quotient in the rotation
field. Its physical denominator stays bounded, even for nearly collinear contacts.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

variable {n k : ℕ}

/-- Infinite orbits require at least three orientations. -/
theorem three_le_order_of_nonempty (hn : (infiniteRadii n).Nonempty) : 3 ≤ n := by
  by_contra! h
  have hn₀ := order_ne_zero_of_nonempty hn
  obtain ⟨r, hr⟩ := hn
  apply not_finite_iff_infinite.2 (mem_infiniteRadii.1 hr)
  apply finite_GG (n₁ := n) (n₂ := n) _ r r
  interval_cases n <;> first | contradiction | decide

private theorem center_identity {p a b c : ℂ} {r : ℝ}
    (ha : a ∈ sphere p r) (hb : b ∈ sphere p r) (hc : c ∈ sphere p r) :
    let u := b - a
    let v := c - a
    u * v * conj (b - c) = (p - a) * (conj u * v - conj v * u) := by
  have he (x : ℂ) (hx : x ∈ sphere p r) :
      (p - a) * conj (x - a) + conj (p - a) * (x - a) = (x - a) * conj (x - a) := by
    have h : (p - x) * conj (p - x) = (p - a) * conj (p - a) := by
      rw [mul_conj', mul_conj', ← dist_eq_norm, ← dist_eq_norm,
        dist_comm p x, dist_comm p a, mem_sphere.1 hx, mem_sphere.1 ha]
    simp only [map_sub] at h ⊢
    linear_combination -h
  intro u v
  rw [show b - c = u - v by dsimp [u, v]; ring, map_sub]
  linear_combination u * he c hc - v * he b hb

private theorem exists_frameThreshold_ratio (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    let H := 4 * (k + 2 : ℝ)
    ∃ z D : ℂ, ‖z‖ = frameThreshold n k ∧ CyclotomicSize n (H ^ 3) (z * D) ∧
      CyclotomicSize n (2 * H ^ 2) D ∧ D ≠ 0 ∧ ‖D‖ ≤ 2 * (2 * criticalRadius n) ^ 2 := by
  intro H
  let R := criticalRadius n
  have hH : 1 ≤ H := by dsimp [H]; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hR : 1 ≤ R := (one_lt_criticalRadius hn).le
  have hR' : 1 ≤ (2 * R) ^ 2 := one_le_pow₀ (by linarith)
  have hH' : 1 ≤ H ^ 2 := one_le_pow₀ hH
  rcases (frameThreshold_nonneg hn k).eq_or_lt with h | h
  · refine ⟨0, 1, norm_zero.trans h, ?_, (CyclotomicSize.one n).mono (by linarith), one_ne_zero,
      by rw [norm_one]; change 1 ≤ 2 * (2 * R) ^ 2; linarith⟩
    rw [zero_mul]
    exact (CyclotomicSize.zero n).mono (by positivity)
  obtain ⟨p, hp⟩ := frameThreshold_mem_frameThresholdRadii hn k
  obtain ⟨A, _, hsize, hsub, hleast⟩ :=
    exists_short_support_frameThreshold (order_ne_zero_of_nonempty hn) hp
  have hs {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : CyclotomicSize n H (x - y) :=
    ((hsize x hx).sub (hsize y hy)).mono (by dsimp only [H]; linarith)
  have hd {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : ‖x - y‖ ≤ 2 * R := by
    rw [← dist_eq_norm, two_mul]
    have hle := (frameThreshold_lt_criticalRadius hn k).le
    exact (dist_triangle_right _ _ p).trans
      (add_le_add ((mem_closedBall.1 (hsub hx)).trans hle) ((mem_closedBall.1 (hsub hy)).trans hle))
  have hz {a : ℂ} (ha : a ∈ sphere p (frameThreshold n k)) : ‖p - a‖ = frameThreshold n k := by
    rw [← dist_eq_norm, dist_comm, mem_sphere.1 ha]
  rcases exists_antipodal_pair_or_three_contacts_of_isLeast_enclosing_radius
    (Finset.finite_toSet A).isCompact h hsub hleast with
    ⟨a, ha, b, hb, hanti⟩ | ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  · refine ⟨p - a, 2, hz ha.2, ?_, ?_, by norm_num, ?_⟩
    · rw [show (p - a) * 2 = b - a by linear_combination -hanti]
      exact (hs hb.1 ha.1).mono (le_self_pow₀ hH (by decide))
    · have ht := (CyclotomicSize.one n).add (.one n)
      norm_num at ht
      exact ht.mono (by linarith)
    · rw [Complex.norm_ofNat]
      change 2 ≤ 2 * (2 * R) ^ 2
      linarith
  · let u := b - a
    let v := c - a
    have hu : CyclotomicSize n H u := hs hb.1 ha.1
    have hv : CyclotomicSize n H v := hs hc.1 ha.1
    refine ⟨p - a, conj u * v - conj v * u, hz ha.2, ?_, ?_, ?_, ?_⟩
    · rw [← center_identity ha.2 hb.2 hc.2]
      exact ((hu.mul hv).mul (hs hb.1 hc.1).conj).mono (le_of_eq (by ring))
    · exact ((hu.conj.mul hv).sub (hv.conj.mul hu)).mono (le_of_eq (by ring))
    · intro he
      have hne : u * v * conj (b - c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab.symm) (sub_ne_zero.2 hac.symm))
          ((map_ne_zero_iff _ (starRingEnd ℂ).injective).2 (sub_ne_zero.2 hbc))
      exact hne ((center_identity ha.2 hb.2 hc.2).trans (by rw [he, mul_zero]))
    · have hdu : ‖u‖ ≤ 2 * R := hd hb.1 ha.1
      have hdv : ‖v‖ ≤ 2 * R := hd hc.1 ha.1
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_conj]
      change _ ≤ 2 * (2 * R) ^ 2
      rw [two_mul ((2 * R) ^ 2), sq]
      gcongr

private theorem size_sq_norm {H : ℝ} {z : ℂ} (hz : CyclotomicSize n H z) :
    CyclotomicSize n (H ^ 2) (↑(‖z‖ ^ 2) : ℂ) := by
  rw [ofReal_pow, ← mul_conj', sq]
  exact hz.mul hz.conj

/-- The squared threshold is a quotient of real cyclotomic integers. The numerator
and denominator have conjugate bounds of degrees six and four, respectively.
In the physical embedding the denominator bound is independent of depth. -/
theorem exists_frameThreshold_sq_height (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    let H := 4 * (k + 2 : ℝ)
    ∃ A B : ℝ, CyclotomicSize n (H ^ 6) A ∧ CyclotomicSize n (4 * H ^ 4) B ∧
      0 < B ∧ B ≤ 4 * (2 * criticalRadius n) ^ 4 ∧ A = frameThreshold n k ^ 2 * B := by
  intro H
  obtain ⟨z, D, hz, hnum, hden, hD, hd⟩ := exists_frameThreshold_ratio hn k
  refine ⟨‖z * D‖ ^ 2, ‖D‖ ^ 2, (size_sq_norm hnum).mono ?_, (size_sq_norm hden).mono ?_,
    by positivity, (pow_le_pow_left₀ (norm_nonneg D) hd 2).trans ?_, ?_⟩
  · dsimp [H]; exact le_of_eq (by ring)
  · dsimp [H]; exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · rw [norm_mul, hz, mul_pow]

/-- Distinct frame thresholds have squared separation of order at least
`(max k l + 2) ^ (-10 * (φ(n) / 2 - 1))`. -/
theorem one_le_mul_frameThreshold_sq_sub (hn : (infiniteRadii n).Nonempty)
    {l : ℕ} (h : frameThreshold n k ≠ frameThreshold n l) :
    let H := 4 * ((max k l : ℕ) + 2 : ℝ)
    let B := 4 * (2 * criticalRadius n) ^ 4
    1 ≤ |frameThreshold n k ^ 2 - frameThreshold n l ^ 2| * B ^ 2 *
      (8 * H ^ 10) ^ (n.totient / 2 - 1) := by
  intro H B
  have hne : frameThreshold n k ^ 2 ≠ frameThreshold n l ^ 2 := by
    intro he
    apply h
    exact le_antisymm ((sq_le_sq₀ (frameThreshold_nonneg hn k)
      (frameThreshold_nonneg hn l)).1 he.le) ((sq_le_sq₀ (frameThreshold_nonneg hn l)
      (frameThreshold_nonneg hn k)).1 he.ge)
  have hbound (j : ℕ) (hj : j ≤ max k l) :
      ∃ a b : ℝ, CyclotomicSize n (H ^ 6) a ∧ CyclotomicSize n (4 * H ^ 4) b ∧
        0 < b ∧ b ≤ B ∧ a = frameThreshold n j ^ 2 * b := by
    obtain ⟨a, b, ha, hb, hpos, hle, he⟩ := exists_frameThreshold_sq_height hn j
    exact ⟨a, b, ha.mono (by dsimp [H]; gcongr), hb.mono (by dsimp [H]; gcongr), hpos, hle, he⟩
  obtain ⟨a, b, ha, hb, hb₀, hbB, rfl⟩ := hbound k (le_max_left _ _)
  obtain ⟨c, d, hc, hd, hd₀, hdB, rfl⟩ := hbound l (le_max_right _ _)
  let x := frameThreshold n k ^ 2 - frameThreshold n l ^ 2
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  have hsize : CyclotomicSize n (8 * H ^ 10) (↑(x * (b * d)) : ℂ) := by
    rw [show x * (b * d) = frameThreshold n k ^ 2 * b * d - frameThreshold n l ^ 2 * d * b by
      dsimp [x]; ring, ofReal_sub, ofReal_mul (_ * b), ofReal_mul (_ * d)]
    exact ((ha.mul hd).sub (hc.mul hb)).mono (le_of_eq (by ring))
  have hsep := hsize.one_le_mul_pow (three_le_order_of_nonempty hn) (by
    exact_mod_cast mul_ne_zero hx (mul_pos hb₀ hd₀).ne')
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hb₀ hd₀)] at hsep
  refine hsep.trans ?_
  rw [sq B]
  gcongr

/-- A depth-independent coefficient in the separation of distinct squared
thresholds. The exponent depends only on the rotation field. -/
theorem exists_frameThreshold_sq_sub_constant (hn : (infiniteRadii n).Nonempty) :
    ∃ C > (0 : ℝ), ∀ k l : ℕ, frameThreshold n k ≠ frameThreshold n l →
      1 ≤ C * |frameThreshold n k ^ 2 - frameThreshold n l ^ 2| *
        ((max k l : ℕ) + 2 : ℝ) ^ (10 * (n.totient / 2 - 1)) := by
  let m := n.totient / 2 - 1
  have hR := zero_lt_one.trans (one_lt_criticalRadius hn)
  refine ⟨(4 * (2 * criticalRadius n) ^ 4) ^ 2 * (8 * 4 ^ 10) ^ m, by positivity,
    fun k l hne ↦ (one_le_mul_frameThreshold_sq_sub hn hne).trans_eq ?_⟩
  dsimp only [m]
  rw [show 8 * (4 * ((max k l : ℕ) + 2 : ℝ)) ^ 10 =
    8 * 4 ^ 10 * ((max k l : ℕ) + 2 : ℝ) ^ 10 by ring, mul_pow (8 * 4 ^ 10 : ℝ), pow_mul]
  ring

end TDCSG.CriticalRadius

end
