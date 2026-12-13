/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticTranslation
import TDCSG.Supercritical.ContractionAngle

/-!
# Small translations above the inner necklace radius

Scale a single triangle about the left center by successive powers of a complex
contraction. The first two vertices lie on the inner necklace circle, and the third
lies on or inside that circle. Every scaled triangle therefore fits the open disk.
-/

@[expose] public section

open Complex Metric TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {P : ℂ → Prop}

private theorem small_from_triangle (h : Periods n r P) {d t v : ℂ}
    (ht : P t) (ht' : t ≠ 0) (hv : ∀ s, P s → P (v * s))
    (h₀ : ‖d‖ < r) (h₁ : ‖d + t‖ < r) (h₂ : ‖d + t + v * t‖ < r)
    (hμ : 0 < ‖1 + v‖) (hμ' : ‖1 + v‖ < 1) :
    ∀ ε > 0, ∃ s, P s ∧ s ≠ 0 ∧ ‖s‖ < ε := by
  let μ := 1 + v
  have hall (k : ℕ) : P (μ ^ k * t) := by
    induction k with
    | zero => simpa using ht
    | succ k ih =>
      have hfit (z : ℂ) (hz : ‖z‖ < r) : leftCenter + μ ^ k * z ∈ ball leftCenter r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg μ) hμ'.le)) hz
      have hstep := h.add (leftCenter + μ ^ k * d) (μ ^ k * t) (v * (μ ^ k * t))
        (hfit d h₀) (by rw [add_assoc, ← mul_add]; exact hfit _ h₁)
        (by convert hfit _ h₂ using 1; ring) ih (hv _ ih)
      rw [pow_succ']
      convert hstep using 1
      unfold μ
      ring
  intro ε hε
  have hp := norm_pos_iff.mpr ht'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hp) hμ'
  refine ⟨_, hall k, mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hμ)) ht', ?_⟩
  rw [norm_mul, norm_pow]
  exact (lt_div_iff₀ hp).mp hk

private theorem third_norm {u : ℂ} (hu : ‖u‖ = 1) (h : ‖1 - u⁻¹‖ < 1) :
    ‖u ^ 2 - u + u⁻¹‖ ≤ 1 := by
  rw [Complex.inv_eq_conj hu] at h ⊢
  have h₁ : 1 < 2 * u.re := by
    have hs := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    have he : ‖1 - conj u‖ ^ 2 = 1 + ‖u‖ ^ 2 - 2 * u.re := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, one_re, conj_re, sub_im, one_im, conj_im]
      ring
    rw [he, hu] at hs
    linarith
  have he : ‖u ^ 2 - u + conj u‖ ^ 2 =
      ‖u ^ 2‖ ^ 2 + 4 * u.im ^ 2 * (1 - 2 * u.re) := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, sub_re, add_re, conj_re, sub_im, add_im, conj_im,
      pow_two, mul_im, mul_re]
    ring
  rw [norm_pow, hu] at he
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u.im) (sub_nonpos.mpr h₁.le)]

/-- Arbitrarily small nonzero translations for every period predicate at order
five or at least seven. -/
theorem Periods.small (h : Periods n r P) (hn : n = 5 ∨ 7 ≤ n)
    (hr : (Real.cos (π / n))⁻¹ < r) : ∀ ε > 0, ∃ s, P s ∧ s ≠ 0 ∧ ‖s‖ < ε := by
  let u := (Letter.factor n .a)⁻¹
  let d := -necklacePoint n - leftCenter
  let t := 2 * (u - 1)
  have hn' : 5 ≤ n := by omega
  have hp : IsPrimitiveRoot u n := by
    simp only [u, Letter.factor, exp_neg, inv_inv]
    exact Complex.isPrimitiveRoot_exp n (by omega)
  have hu := hp.norm'_eq_one (by omega)
  have ht : t ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hp.ne_one (by omega)))
  obtain ⟨h₀, _, _, ha⟩ := necklace_lower hn'
  rw [dist_eq_norm] at h₀
  have hd : ‖d‖ < r := h₀.trans_lt hr
  have had : u * d = necklacePoint n - leftCenter := by
    change (Letter.factor n .a)⁻¹ * (-necklacePoint n - leftCenter) = _
    rw [← ha]
    change (Letter.factor n .a)⁻¹ * (leftCenter + Letter.factor n .a *
      (necklacePoint n - leftCenter) - leftCenter) = _
    rw [add_sub_cancel_left,
      inv_mul_cancel_left₀ (show Letter.factor n .a ≠ 0 from Complex.exp_ne_zero _)]
  have he : d + t = u ^ 2 * d := by
    have h₁ : (u + 1) * d = 2 := by
      rw [add_mul, had, one_mul]
      unfold d leftCenter
      ring
    unfold t
    linear_combination (1 - u) * h₁
  have h₁ : ‖d + t‖ < r := by simpa only [he, norm_mul, norm_pow, hu, one_pow, one_mul] using hd
  obtain ⟨_, hpos, hlt⟩ := contraction_spec hn
  rcases hn with h5 | h7
  · have hc : ‖1 - contraction n‖ = ‖1 + u ^ 2‖ := by
      have he' : contraction n = -(u⁻¹ ^ 2) := by simp [contraction, h5, u, Letter.factor]
      rw [he', sub_neg_eq_add, ← one_mul ‖1 + _‖, ← one_pow 2, ← hu, ← norm_pow, ← norm_mul]
      congr 1
      have hnz := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
      field_simp
      ring
    rw [hc] at hpos hlt
    refine small_from_triangle h (v := u ^ 2) (t := t) h.seed ht ?_ hd h₁ ?_ hpos hlt
    · intro s hs
      rw [pow_two, mul_assoc]
      exact h.rotate _ (h.rotate _ hs)
    · rw [he, ← mul_add, norm_mul, norm_pow, hu, one_pow, one_mul]
      exact h₁
  · have hc : contraction n = u⁻¹ := by
      simp [contraction, show n ≠ 5 by omega, u, Letter.factor]
    rw [hc] at hpos hlt
    refine small_from_triangle h (v := -u⁻¹) (t := t) h.seed ht ?_ hd h₁ ?_
      (by rwa [← sub_eq_add_neg]) (by rwa [← sub_eq_add_neg])
    · intro s hs
      rw [neg_mul]
      apply h.neg
      have hpow (k : ℕ) : P (u ^ k * s) := by
        induction k with
        | zero => simpa
        | succ k ih => rw [pow_succ', mul_assoc]; exact h.rotate _ ih
      have hi : u ^ (n - 1) = u⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hp.pow_eq_one])
      rw [← hi]
      exact hpow _
    · have hnz : u ≠ 0 := hp.ne_zero (by omega)
      have he' : d + t + -u⁻¹ * t = (u ^ 2 - u + u⁻¹) * d := by
        rw [show t = u ^ 2 * d - d by linear_combination he]
        field_simp
        ring
      rw [he', norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (third_norm hu hlt)) hd

theorem Periods.five_small (h : Periods 5 r P) (hr : √5 - 1 < r) :
    ∀ ε > 0, ∃ s, P s ∧ s ≠ 0 ∧ ‖s‖ < ε :=
  h.small (.inl rfl) (by rwa [necklace_inner_five])

end TDCSG.Continuation
