/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.PhaseDistanceCertificate

/-!
# Perturbation bounds for the exact within-row differences
-/

@[expose] public section

open Complex Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

/-- The matrix of four within-row subtractions at the exact frequencies. -/
noncomputable def exactMatrix (edges : Fin 4 → Fin 36) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ frequency j ^ (pairTimes (edges i)).2.val - frequency j ^ (pairTimes (edges i)).1.val

private noncomputable def roundedMatrix (edges : Fin 4 → Fin 36) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ roundedPower j (pairTimes (edges i)).2 - roundedPower j (pairTimes (edges i)).1

private theorem norm_mul_sub_mul (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a‖ * ‖b - d‖ + ‖a - c‖ * ‖d‖ := by
  have h : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [h, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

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

private theorem roundedMatrix_eq (edges : Fin 4 → Fin 36) :
    roundedMatrix edges = (1000000000 : ℂ)⁻¹ • (integerMatrix edges).map GaussianInt.toComplex := by
  ext i j
  simp [roundedMatrix, roundedPower, integerMatrix, div_eq_inv_mul, mul_sub]

private theorem rounded_determinant_bound {a b c d : Fin 36} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h : GoodEdges a b c d) :
    1 / 1000 < ‖(roundedMatrix ![a, b, c, d]).det‖ := by
  let n := (integerMatrix ![a, b, c, d]).det
  rw [roundedMatrix_eq, Matrix.det_smul]
  change 1 / 1000 < ‖(1000000000 : ℂ)⁻¹ ^ Fintype.card (Fin 4) *
    (GaussianInt.toComplex.mapMatrix (integerMatrix ![a, b, c, d])).det‖
  rw [← RingHom.map_det, Fintype.card_fin, norm_mul, norm_pow, norm_inv, inv_pow,
    ← div_eq_inv_mul, lt_div_iff₀ (by norm_num)]
  change (1 / 1000 : ℝ) * ‖(1000000000 : ℂ)‖ ^ 4 < ‖(n : ℂ)‖
  norm_num
  rcases determinant_coordinate_bound hab hbc hcd h with hr | hi
  · have hnr := Complex.abs_re_le_norm (n : ℂ)
    have hr' : (1000000000000000000000000000000000 : ℝ) < |(n.re : ℝ)| := by
      exact_mod_cast hr
    rw [GaussianInt.toComplex_def₂ n] at hnr ⊢
    exact hr'.trans_le (show |(n.re : ℝ)| ≤ _ from hnr)
  · have hni := Complex.abs_im_le_norm (n : ℂ)
    have hi' : (1000000000000000000000000000000000 : ℝ) < |(n.im : ℝ)| := by
      exact_mod_cast hi
    rw [GaussianInt.toComplex_def₂ n] at hni ⊢
    exact hi'.trans_le (show |(n.im : ℝ)| ≤ _ from hni)

/-- The exact determinant is separated from zero uniformly over the certified patterns. -/
theorem exact_determinant_bound {a b c d : Fin 36} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h : GoodEdges a b c d) :
    1 / 2000 < ‖(exactMatrix ![a, b, c, d]).det‖ := by
  let e : Fin 4 → Fin 36 := ![a, b, c, d]
  have hA (i j) : ‖exactMatrix e i j‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, norm_frequency]
    norm_num
  have hB (i j) : ‖roundedMatrix e i j‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (norm_roundedPower_le_one _ _) (norm_roundedPower_le_one _ _)).trans
      (by norm_num)
  have hAB (i j) : ‖exactMatrix e i j - roundedMatrix e i j‖ ≤ 210 / 1000000000 := by
    let x := (pairTimes (e i)).1
    let y := (pairTimes (e i)).2
    change ‖(frequency j ^ y.val - frequency j ^ x.val) -
      (roundedPower j y - roundedPower j x)‖ ≤ _
    rw [show (frequency j ^ y.val - frequency j ^ x.val) -
      (roundedPower j y - roundedPower j x) =
        (frequency j ^ y.val - roundedPower j y) - (frequency j ^ x.val - roundedPower j x)
      by ring]
    refine (norm_sub_le _ _).trans
      ((add_le_add (roundedPower_error j y) (roundedPower_error j x)).trans ?_)
    have hx : ((x : ℕ) : ℝ) ≤ 35 := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    have hy : ((y : ℕ) : ℝ) ≤ 35 := by exact_mod_cast Nat.le_of_lt_succ y.isLt
    linarith
  have hp := det_perturbation (exactMatrix e) (roundedMatrix e) hA hB (by norm_num) hAB
  have hq := rounded_determinant_bound hab hbc hcd h
  have ht := dist_triangle (roundedMatrix e).det (exactMatrix e).det 0
  simp only [dist_eq_norm, sub_zero, norm_sub_rev] at ht
  change 1 / 1000 < ‖(roundedMatrix e).det‖ at hq
  change 1 / 2000 < ‖(exactMatrix e).det‖
  linarith

private theorem det_updateCol_bound (A : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4)
    (w : Fin 4 → ℂ) {e : ℝ} (he : 0 ≤ e)
    (hA : ∀ i k, ‖A i k‖ ≤ 2) (hw : ∀ i, ‖w i‖ ≤ e) :
    ‖(A.updateCol j w).det‖ ≤ 192 * e := by
  classical
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 4), 8 * e := by
      apply sum_le_sum
      intro σ _
      rw [norm_units_zsmul, Complex.norm_prod,
        ← mul_prod_erase univ _ (mem_univ j), Matrix.updateCol_self]
      have hprod : ∏ i ∈ (univ : Finset (Fin 4)).erase j,
          ‖A.updateCol j w (σ i) i‖ ≤ 8 := by
        calc
          _ ≤ ∏ _ ∈ (univ : Finset (Fin 4)).erase j, (2 : ℝ) := by
            apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            intro i hi
            rw [Matrix.updateCol_ne (mem_erase.mp hi).1]
            exact hA _ _
          _ = 8 := by
            simp [card_erase_of_mem (mem_univ j)]
            norm_num
      calc
        _ ≤ e * 8 := mul_le_mul (hw _) hprod
          (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) he
        _ = 8 * e := mul_comm _ _
    _ = 192 * e := by
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Nat.factorial]
      ring

/-- If four certified within-row differences are small, all four nonperiodic
coefficients are small, uniformly over the pattern. -/
theorem exactMatrix_coeff_bound {a b c d : Fin 36} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h : GoodEdges a b c d) (v : Fin 4 → ℂ) {e : ℝ} (he : 0 ≤ e)
    (hv : ∀ i, ‖(exactMatrix ![a, b, c, d]).mulVec v i‖ ≤ e) (j : Fin 4) :
    ‖v j‖ ≤ 384000 * e := by
  let A := exactMatrix ![a, b, c, d]
  have hA (i k) : ‖A i k‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, norm_frequency]
    norm_num
  have hform : (A.updateCol j (A.mulVec v)).det = A.det * v j := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hdet := det_updateCol_bound A j (A.mulVec v) he hA hv
  rw [hform, norm_mul] at hdet
  have hb : 1 / 2000 ≤ ‖A.det‖ := (exact_determinant_bound hab hbc hcd h).le
  have hv' := mul_le_mul_of_nonneg_right hb (norm_nonneg (v j))
  linarith

end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
