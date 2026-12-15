/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ReflectionCostCell
import Mathlib.Tactic

/-!
# A trace norm test in the route sum and difference basis
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

namespace TDCSG.Physics.ReflectionCost

open SurplusMemory SurplusMemory.MemoryTail

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Measuring in a unitary basis cannot increase the unhalved trace norm. -/
theorem sum_abs_diag_le {D : Matrix N N ℂ} (hD : D.IsHermitian) (U : unitaryGroup N ℂ) :
    ∑ i, |(((U : Matrix N N ℂ)ᴴ * D * U) i i).re| ≤ traceNorm hD := by
  let W := (U : Matrix N N ℂ)ᴴ * hD.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h : (U : Matrix N N ℂ) * (U : Matrix N N ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [← Matrix.mul_assoc (U : Matrix N N ℂ), h, one_mul]
    exact Unitary.coe_star_mul_self _
  have hw (j : N) : ∑ i, Complex.normSq (W i j) = 1 := by
    simpa [Matrix.mul_apply, Complex.re_sum, Complex.normSq_apply] using
      congrArg (fun M : Matrix N N ℂ ↦ (M j j).re) hW
  have hd : (U : Matrix N N ℂ)ᴴ * D * U =
      W * diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) * Wᴴ := by
    conv_lhs => arg 1; arg 2; rw [hD.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [hd]
  calc
    _ ≤ ∑ i, ∑ j, Complex.normSq (W i j) * |hD.eigenvalues j| := by
      apply sum_le_sum
      intro i _
      rw [Matrix.mul_apply, Complex.re_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j _ ↦ le_of_eq ?_
      rw [Matrix.mul_diagonal, conjTranspose_apply, mul_right_comm, Complex.star_def,
        Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
    _ = _ := by
      rw [sum_comm]
      simp [← sum_mul, hw, traceNorm]

/-- Amplitude of each member of a normalized pair. -/
def pairWeight : ℂ := Real.sqrt (1 / 2 : ℝ)

theorem pairWeight_square : conj pairWeight * pairWeight = (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
  simpa [pairWeight] using h

private def H : Matrix Bool Bool ℂ :=
  of fun r t ↦ if r && t then -pairWeight else pairWeight

private theorem H_unitary : H ∈ unitaryGroup Bool ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, H,
      pairWeight_square]

private def sign (r : Bool) : ℝ := if r then -1 else 1

private theorem H_flip : Hᴴ * flipRoute * H = diagonal (fun r ↦ (sign r : ℂ)) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, diagonal_apply, H, flipRoute, sign, pairWeight_square]

private def test (U : unitaryGroup N ℂ) : unitaryGroup (Bool × N) ℂ :=
  ⟨H ⊗ₖ (U : Matrix N N ℂ), kronecker_mem_unitary H_unitary U.property⟩

private theorem measured (U : unitaryGroup N ℂ) (C : Matrix N N ℂ) (a : N → ℝ)
    (h : (U : Matrix N N ℂ)ᴴ * C * U = diagonal fun i ↦ (a i : ℂ))
    (A : Matrix Bool Bool ℂ) (q : ℝ) :
    (test U : Matrix (Bool × N) (Bool × N) ℂ)ᴴ *
      ((A ⊗ₖ (1 : Matrix N _ ℂ)) + (q : ℂ) • (flipRoute ⊗ₖ (C - 1))) *
      (test U : Matrix (Bool × N) (Bool × N) ℂ) =
    ((Hᴴ * A * H) ⊗ₖ (1 : Matrix N _ ℂ)) +
      diagonal fun x ↦ ((sign x.1 * q * (a x.2 - 1) : ℝ) : ℂ) := by
  have h₁ : (U : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) = 1 := Unitary.coe_star_mul_self U
  have h₂ : (U : Matrix N N ℂ)ᴴ * (C - 1) * U =
      diagonal (fun i ↦ (a i : ℂ) - 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_one, h₁, ← diagonal_one, diagonal_sub]
  change (H ⊗ₖ (U : Matrix N N ℂ))ᴴ * _ * (H ⊗ₖ (U : Matrix N N ℂ)) = _
  rw [conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, h₁, h₂, H_flip,
    diagonal_kronecker_diagonal, ← diagonal_smul]
  congr 2
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

variable {K : ℕ}

private theorem sign_count {C : Matrix (Fin K) (Fin K) ℂ}
    (U : unitaryGroup (Fin K) ℂ) (a : Fin K → ℝ)
    (h : (U : Matrix (Fin K) (Fin K) ℂ)ᴴ * C * U = diagonal fun i ↦ (a i : ℂ))
    (s : ℝ) (hs : s * s = 1) (hr : (1 + (-s : ℂ) • C).rank ≤ 5) :
    K - 5 ≤ (univ.filter fun i ↦ a i = s).card := by
  classical
  let W : Matrix (Fin K) (Fin K) ℂ := U
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self U
  have hd : Wᴴ * (1 + (-s : ℂ) • C) * W =
      diagonal fun i ↦ 1 + (-s : ℂ) * a i := by
    change Wᴴ * C * W = _ at h
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW, Matrix.mul_smul,
      Matrix.smul_mul, h, ← diagonal_smul, ← diagonal_one, diagonal_add]
    rfl
  have hc : (univ.filter fun i ↦ a i ≠ s).card ≤ 5 := by
    have hh := (rank_mul_le_left _ W).trans ((rank_mul_le_right Wᴴ _).trans hr)
    rw [hd, rank_diagonal, Fintype.card_subtype] at hh
    refine le_trans (card_le_card ?_) hh
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro he
    have he' : 1 + -s * a i = 0 := by exact_mod_cast he
    apply hi
    linear_combination -(s * he') - a i * hs
  have hc' := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
    (p := fun i ↦ a i = s)
  rw [card_univ, Fintype.card_fin] at hc'
  exact Nat.sub_le_iff_le_add.mpr (hc'.symm.le.trans (Nat.add_le_add_left hc _))

private theorem pair_bound (a : Fin K → ℝ) (r b : ℝ)
    (hp : K - 5 ≤ (univ.filter fun i ↦ a i = 1).card)
    (hn : K - 5 ≤ (univ.filter fun i ↦ a i = -1).card) :
    2 * |b| * (↑(K - 5 : ℕ) : ℝ) ≤ ∑ i, |r + b * (a i - 1)| := by
  let P := univ.filter fun i ↦ a i = 1
  let M := univ.filter fun i ↦ a i = -1
  let f (i : Fin K) := |r + b * (a i - 1)|
  have hd : Disjoint P M := by
    refine disjoint_left.mpr fun i hi hi' ↦ ?_
    linarith [(mem_filter.mp hi).2, (mem_filter.mp hi').2]
  have hP : ∑ i ∈ P, f i = P.card * |r| := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi ↦ by simp [f, (mem_filter.mp hi).2]
  have hM : ∑ i ∈ M, f i = M.card * |r - 2 * b| := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi ↦ by
      simp only [f, (mem_filter.mp hi).2]
      congr 1
      ring
  calc
    _ ≤ (↑(K - 5 : ℕ) : ℝ) * (|r| + |r - 2 * b|) := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [abs_mul] using abs_sub r (r - 2 * b)
    _ ≤ ∑ i ∈ P ∪ M, f i := by
      rw [sum_union hd, hP, hM, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- The two forced signs survive every common route shift, with no
restriction on the shift beyond Hermiticity of the tested difference. -/
theorem test_bound {C : Matrix (Fin K) (Fin K) ℂ} (hC : C.IsHermitian)
    (hr : ∀ s : ℂ, s * s = 1 → (1 + s • C).rank ≤ 5)
    (A : Matrix Bool Bool ℂ) {q : ℝ} (hq : 0 ≤ q)
    {D : Matrix (Bool × Fin K) (Bool × Fin K) ℂ} (hD : D.IsHermitian)
    (he : D = (A ⊗ₖ (1 : Matrix (Fin K) _ ℂ)) + (q : ℂ) • (flipRoute ⊗ₖ (C - 1))) :
    4 * q * (↑(K - 5 : ℕ) : ℝ) ≤ traceNorm hD := by
  let U := hC.eigenvectorUnitary
  let a := hC.eigenvalues
  have hd : (U : Matrix (Fin K) (Fin K) ℂ)ᴴ * C * U = diagonal fun i ↦ (a i : ℂ) := by
    simpa only [U, a, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star,
      Function.comp_def] using! hC.conjStarAlgAut_star_eigenvectorUnitary
  have hp := sign_count U a hd 1 (by norm_num) (hr _ (by norm_num))
  have hn := sign_count U a hd (-1) (by norm_num) (hr _ (by norm_num))
  refine le_trans ?_ (sum_abs_diag_le hD (test U))
  rw [he, measured U C a hd A q, Fintype.sum_prod_type]
  calc
    _ = ∑ _r : Bool, 2 * q * (↑(K - 5 : ℕ) : ℝ) := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      have hs : |sign r * q| = q := by cases r <;> simp [sign, abs_of_nonneg hq]
      simpa only [Matrix.add_apply, kronecker_apply, Matrix.one_apply_eq, mul_one,
        diagonal_apply_eq, Complex.add_re, Complex.ofReal_re, hs] using
        pair_bound a ((Hᴴ * A * H) r r).re (sign r * q) hp hn

/-- When the reference basis already diagonalizes the compression and
the pure symmetric route is used, the same measurement is exact. -/
theorem test_exact (a : Fin K → ℝ) (q : ℝ)
    {D : Matrix (Bool × Fin K) (Bool × Fin K) ℂ} (hD : D.IsHermitian)
    (he : D = (q : ℂ) • (flipRoute ⊗ₖ (diagonal (fun i ↦ (a i : ℂ)) - 1))) :
    traceNorm hD = ∑ i, 2 * |q * (a i - 1)| := by
  let U : unitaryGroup (Fin K) ℂ := 1
  let W := test U
  let b (x : Bool × Fin K) := sign x.1 * q * (a x.2 - 1)
  have hm : (W : Matrix (Bool × Fin K) (Bool × Fin K) ℂ)ᴴ * D * W =
      diagonal fun x ↦ (b x : ℂ) := by
    rw [he]
    have ha := measured U (diagonal (fun i ↦ (a i : ℂ))) a (by simp [U]) 0 q
    simpa only [W, b, Matrix.mul_zero, Matrix.zero_mul, zero_kronecker, zero_add] using ha
  have hc := charpoly_unitary_conjugate (star W) D
  rw [Unitary.coe_star, star_star] at hc
  rw [traceNorm_of_charpoly_diagonal hD b (by rw [← hm]; exact hc.symm),
    Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [b, sign, two_mul]

end TDCSG.Physics.ReflectionCost
