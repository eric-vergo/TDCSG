/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PhaseDistanceInstability
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Separation and Vandermonde bounds for the base-512 mask
-/

@[expose] public section

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseStability

open PhaseDistance

noncomputable section

theorem unit_node (n k : ℕ) : ‖node 512 n ^ k‖ = 1 := by
  rw [norm_pow, node, norm_term_mode, one_pow]

theorem unit_phase (s : ℕ) : ‖root 2 9 s‖ = 1 := norm_term_mode _ _ _

private theorem cube_gap {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : x ≠ y) (he : x ^ 3 = y ^ 3) : 1 ≤ ‖x - y‖ := by
  have h : x ^ 2 + x * y + y ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show (x ^ 2 + x * y + y ^ 2) * (x - y) = 0 from by
      linear_combination he)).resolve_right (sub_ne_zero.mpr hne)
  have h' : (x + (y + y)) * (x - y) = -(3 * y ^ 2) := by linear_combination h
  have ht := mul_le_mul_of_nonneg_right
    ((norm_add_le x (y + y)).trans (add_le_add le_rfl (norm_add_le y y))) (norm_nonneg (x - y))
  rw [← norm_mul, h', norm_neg, norm_mul, norm_pow, hx, hy] at ht
  norm_num at ht
  linarith

/-- Distinct ninth roots have distance at least one third. -/
theorem phase_gap {s t : ℕ} (hs : s < 9) (ht : t < 9) (hne : s ≠ t) :
    1 / 3 ≤ ‖root 2 9 s - root 2 9 t‖ := by
  let x := root 2 9 s
  let y := root 2 9 t
  have hx : ‖x‖ = 1 := unit_phase _
  have hy : ‖y‖ = 1 := unit_phase _
  have hn : x ≠ y := fun h ↦ hne (root_injOn (by decide : 2 ≤ 2) (by decide : 0 < 9) hs ht h)
  change 1 / 3 ≤ ‖x - y‖
  by_cases he : x ^ 3 = y ^ 3
  · exact le_trans (by norm_num) (cube_gap hx hy hn he)
  have hp : (x ^ 3) ^ 3 = (y ^ 3) ^ 3 := by
    rw [← pow_mul, ← pow_mul]
    exact (root_pow (by decide) (by decide) s).trans (root_pow (by decide) (by decide) t).symm
  have hg := cube_gap (by simp [norm_pow, hx]) (by simp [norm_pow, hy]) he hp
  have hu := mul_le_mul_of_nonneg_right
    ((norm_add_le (x ^ 2 + x * y) (y ^ 2)).trans
      (add_le_add (norm_add_le _ _) le_rfl)) (norm_nonneg (x - y))
  rw [← norm_mul, show (x ^ 2 + x * y + y ^ 2) * (x - y) = x ^ 3 - y ^ 3 by ring,
    norm_pow, norm_pow, norm_mul, hx, hy] at hu
  linarith

private theorem power_gap {i j : Fin 4} {a b : Fin 36}
    (h : 510000000 ≤ |(powerNumerator i a).re - (powerNumerator j b).re| ∨
      510000000 ≤ |(powerNumerator i a).im - (powerNumerator j b).im|) :
    1 / 2 ≤ ‖frequency i ^ a.val - frequency j ^ b.val‖ := by
  let x := powerNumerator i a
  let y := powerNumerator j b
  have hg : 510000000 ≤ ‖(x : ℂ) - (y : ℂ)‖ := by
    rcases h with hr | hi
    · apply le_trans _ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, GaussianInt.toComplex_def₂, GaussianInt.toComplex_def₂]
      change 510000000 ≤ |(x.re : ℝ) - y.re|
      exact_mod_cast hr
    · apply le_trans _ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im, GaussianInt.toComplex_def₂, GaussianInt.toComplex_def₂]
      change 510000000 ≤ |(x.im : ℝ) - y.im|
      exact_mod_cast hi
  have hr : 51 / 100 ≤ ‖roundedPower i a - roundedPower j b‖ := by
    rw [roundedPower, roundedPower, ← sub_div, norm_div]
    norm_num
    change 51 / 100 ≤ ‖(x : ℂ) - (y : ℂ)‖ / 1000000000
    linarith
  have h₁ := dist_triangle (roundedPower i a) (frequency i ^ a.val) (roundedPower j b)
  have h₂ := dist_triangle (frequency i ^ a.val) (frequency j ^ b.val) (roundedPower j b)
  rw [dist_comm (roundedPower i a) (frequency i ^ a.val)] at h₁
  simp only [dist_eq_norm] at h₁ h₂
  have ha : (a.val : ℝ) ≤ 35 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have hb : (b.val : ℝ) ≤ 35 := by exact_mod_cast Nat.le_of_lt_succ b.isLt
  linarith only [ha, hb, hr, h₁, h₂, roundedPower_error i a, roundedPower_error j b]

/-- The stride-nine frequencies for the four odd chains. -/
def nodes : Fin 4 → ℂ := ![1, node 512 3 ^ 9, node 512 5 ^ 9, node 512 7 ^ 9]

theorem unit_nodes (i : Fin 4) : ‖nodes i‖ = 1 := by
  fin_cases i
  · exact norm_one
  · exact unit_node 3 9
  · exact unit_node 5 9
  · exact unit_node 7 9

theorem nodes_gap (i j : Fin 4) (h : i < j) : 1 / 2 ≤ ‖nodes j - nodes i‖ := by
  let a : Fin 4 → Fin 36 := ![0, 9, 9, 9]
  let f : Fin 4 → Fin 4 := ![0, 0, 1, 3]
  have hn (k : Fin 4) : nodes k = frequency (f k) ^ (a k).val := by
    fin_cases k
    · exact (pow_zero _).symm
    all_goals rfl
  rw [hn, hn]
  apply power_gap
  fin_cases i <;> fin_cases j <;> first | exact (False.elim (by revert h; decide)) | decide +kernel

theorem pair_gap {u v : ℕ} (hv : v < 36) (huv : u < v) (hm : u % 9 = v % 9) :
    1 / 2 ≤ ‖node 512 3 ^ v - node 512 3 ^ u‖ := by
  rw [← Nat.add_sub_of_le huv.le, pow_add, ← mul_sub_one, norm_mul, unit_node, one_mul]
  have hg (k : Fin 36) (hk : k.val = 9 ∨ k.val = 18 ∨ k.val = 27) :
      1 / 2 ≤ ‖node 512 3 ^ k.val - 1‖ := by
    rw [← pow_zero (frequency 0)]
    apply power_gap (i := 0) (j := 0) (a := k) (b := 0)
    rcases hk with hk | hk | hk
    · obtain rfl : k = 9 := Fin.ext hk
      decide +kernel
    · obtain rfl : k = 18 := Fin.ext hk
      decide +kernel
    · obtain rfl : k = 27 := Fin.ext hk
      decide +kernel
  apply hg ⟨v - u, by omega⟩
  dsimp
  omega

/-- Lower determinant bound for four separated nodes. -/
theorem vandermonde_bound {r : ℝ} (hr : 0 ≤ r) {v : Fin 4 → ℂ}
    (hg : ∀ i j, i < j → r ≤ ‖v j - v i‖) :
    r ^ 6 ≤ ‖(Matrix.vandermonde v).det‖ := by
  rw [Matrix.det_vandermonde, Complex.norm_prod]
  calc
    _ = ∏ i : Fin 4, ∏ _ ∈ Ioi i, r := by
      simp only [prod_const, prod_pow_eq_pow_sum]
      congr 1
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ hr)
      intro i _
      rw [Complex.norm_prod]
      exact prod_le_prod₀ (fun _ _ ↦ hr) fun j hj ↦ hg i j (mem_Ioi.mp hj)

/-- Cramer estimate for matrices with entries in the closed unit disk. -/
theorem cramer_bound (A : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ)
    (hu : ∀ i j, ‖A i j‖ ≤ 1) {δ : ℝ} (hb : ∀ i, ‖A.mulVec v i‖ ≤ δ) (k : Fin 4) :
    ‖A.det‖ * ‖v k‖ ≤ 24 * δ := by
  have he : (A.updateCol k (A.mulVec v)).det = A.det * v k := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [← norm_mul, ← he, Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 4), δ := by
      apply sum_le_sum
      intro σ _
      rw [norm_units_zsmul, Complex.norm_prod,
        ← mul_prod_erase univ _ (mem_univ k), Matrix.updateCol_self]
      apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (hb _)
      apply prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      intro i hi
      rw [Matrix.updateCol_ne (mem_erase.mp hi).1]
      exact hu _ _
    _ = _ := by simp [Fintype.card_perm, Nat.factorial]


end
end PhaseStability
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
