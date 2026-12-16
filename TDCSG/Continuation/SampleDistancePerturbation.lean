/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleDistanceApproximants

/-!
# Transfer of a sample certificate under rounding
-/

@[expose] public section

open Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

private theorem norm_mul_sub_mul (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a‖ * ‖b - d‖ + ‖a - c‖ * ‖d‖ := by
  have h : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [h, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

private theorem norm_pow_sub_pow {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {e : ℝ} (he : ‖a - b‖ ≤ e) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * e := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hb' : ‖b ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
      rw [pow_succ', pow_succ']
      calc
        _ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ := norm_mul_sub_mul _ _ _ _
        _ ≤ 1 * (n * e) + e * 1 := add_le_add
          (mul_le_mul ha ih (norm_nonneg _) (by norm_num))
          (mul_le_mul he hb' (norm_nonneg _) ((norm_nonneg _).trans he))
        _ = (n + 1 : ℕ) * e := by push_cast; ring

private theorem product_perturbation {ι : Type*} (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 2) (hg : ∀ i, ‖g i‖ ≤ 2)
    {e : ℝ} (he : 0 ≤ e) (hfg : ∀ i, ‖f i - g i‖ ≤ e) (s : Finset ι) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * 2 ^ s.card * e / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hprod : ‖∏ j ∈ s, g j‖ ≤ 2 ^ s.card := by
        rw [Complex.norm_prod, ← prod_const]
        exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hg j)
      rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
      calc
        _ ≤ ‖f i‖ * ‖(∏ j ∈ s, f j) - ∏ j ∈ s, g j‖ +
            ‖f i - g i‖ * ‖∏ j ∈ s, g j‖ := norm_mul_sub_mul _ _ _ _
        _ ≤ 2 * (s.card * 2 ^ s.card * e / 2) + e * 2 ^ s.card :=
          add_le_add (mul_le_mul (hf _) ih (norm_nonneg _) (by norm_num))
            (mul_le_mul (hfg _) hprod (norm_nonneg _) he)
        _ = (s.card + 1 : ℕ) * 2 ^ (s.card + 1) * e / 2 := by
          rw [pow_succ]
          push_cast
          ring

private theorem det_perturbation
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 2)
    (hB : ∀ i j, ‖B i j‖ ≤ 2) {e : ℝ} (he : 0 ≤ e)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ e) :
    ‖A.det - B.det‖ ≤ 768 * e := by
  rw [Matrix.det_apply, Matrix.det_apply, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 4), 32 * e := by
      apply sum_le_sum
      intro σ _
      rw [← smul_sub, norm_units_zsmul]
      have h := product_perturbation (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i)
        (fun i ↦ hA _ _) (fun i ↦ hB _ _) he (fun i ↦ hAB _ _) univ
      simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
      linarith
    _ = 768 * e := by
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Nat.factorial]
      ring

private theorem norm_oddNodes (j : Fin 4) : ‖oddNodes j‖ = 1 := by
  have h (n : ℕ) : ‖node 512 n‖ = 1 := by
    simp only [node, term, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mode_re, neg_zero, zero_mul, mul_zero, sub_zero,
      Real.exp_zero]
  simp [oddNodes, norm_pow, h]

/-- Rounding each node by at most (10^{-4}) preserves the determinant certificate
when the rounded entries give determinants of norm greater than two. -/
theorem certificate_of_rounded_bounds
    (hn : ∀ j, ‖roundedNode j‖ ≤ 1)
    (he : ∀ j, ‖oddNodes j - roundedNode j‖ ≤ 1 / 10000)
    (hd : ∀ S, SevenPattern S →
      ∀ h : (differences S).card = 4, 2 < ‖(roundedMatrix S h).det‖) :
    DifferenceCertificate := by
  intro S hS h
  let A := differenceMatrix S h
  let B := roundedMatrix S h
  have hbound {a : ℂ} (ha : ‖a‖ ≤ 1) (t v : ℕ) : ‖a ^ t - a ^ v‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    simp only [norm_pow, ← one_add_one_eq_two]
    exact add_le_add (pow_le_one₀ (norm_nonneg _) ha) (pow_le_one₀ (norm_nonneg _) ha)
  have hA (i j) : ‖A i j‖ ≤ 2 := hbound (norm_oddNodes j).le _ _
  have hB (i j) : ‖B i j‖ ≤ 2 := hbound (hn j) _ _
  have hAB (i j) : ‖A i j - B i j‖ ≤ 22 / 10000 := by
    let t := (differences S).orderEmbOfFin h i
    let v := anchor S t
    let a := oddNodes j
    let b := roundedNode j
    change ‖(a ^ (t : ℕ) - a ^ (v : ℕ)) - (b ^ (t : ℕ) - b ^ (v : ℕ))‖ ≤ _
    rw [show (a ^ (t : ℕ) - a ^ (v : ℕ)) - (b ^ (t : ℕ) - b ^ (v : ℕ)) =
      (a ^ (t : ℕ) - b ^ (t : ℕ)) - (a ^ (v : ℕ) - b ^ (v : ℕ)) by ring]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_pow_sub_pow (norm_oddNodes j).le (hn j) (he j) _)
      (norm_pow_sub_pow (norm_oddNodes j).le (hn j) (he j) _)).trans
    have ht : (t : ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    have hv : (v : ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ v.isLt
    linarith
  have hp := det_perturbation A B hA hB (by positivity) hAB
  have hm := hd S hS h
  change A.det ≠ 0
  intro hz
  rw [hz, zero_sub, norm_neg] at hp
  linarith

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
