/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritPerfectBlocks
public import TDCSG.Physics.QutritPerfectTest
import Mathlib.Tactic

/-!
# The unique target of the two-block trace test

At the optimal diagonal weight the product of the test and difference is
positive. A diagonal congruence and a nonnegative remainder give a certificate
which also works for a zero Schmidt coefficient.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail.Perfect

open MemoryTail

open QutritBlocks

variable {s t h L : ℝ}

/-- Optimal erased density in Schmidt coordinates. -/
def target (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(QutritBlocks.weight t s : ℂ), (QutritBlocks.weight s t : ℂ)]

theorem target_state (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1) :
    (target s t).PosSemidef ∧ (target s t).trace = 1 := by
  obtain ⟨hu, hsum, _⟩ := envelope t s ht hs ((add_comm _ _).trans hn)
  have hv := (envelope s t hs ht hn).1
  constructor
  · unfold target
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [hu, hv]
  · simpa [target, Fin.sum_univ_two, ← Complex.ofReal_add] using
      congrArg Complex.ofReal hsum

theorem witness_hermitian (h L : ℝ) : (witness h L).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witness]

set_option maxHeartbeats 800000 in
-- Check all 36 entries of the six-dimensional square.
theorem witness_square (h : ℝ) :
    witness h (scale h) * witness h (scale h) =
      (scale h : ℂ) ^ 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have he : (scale h : ℂ) ^ 2 = 1 + 4 * (h : ℂ) ^ 2 := by
    exact_mod_cast show scale h ^ 2 = 1 + 4 * h ^ 2 from Real.sq_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, witness, Matrix.one_apply] <;>
    first | ring1 | linear_combination -he

private def residual (z h L : ℝ) : ℝ := z / h + 4 * h * z - L * z ^ 2

private lemma residual_nonneg {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hh : 0 < h) :
    0 ≤ residual z h (scale h) := by
  have hL : scale h ^ 2 = 1 + 4 * h ^ 2 := Real.sq_sqrt (by positivity)
  have hp : h ≤ scale h := by
    unfold scale
    rw [Real.le_sqrt hh.le (by positivity)]
    nlinarith
  have he : residual z h (scale h) = z * scale h * (scale h - h * z) / h := by
    unfold residual
    field_simp
    linear_combination -z * hL
  rw [he]
  have hn := sub_nonneg.mpr ((mul_le_of_le_one_right hh.le hz').trans hp)
  have hl := hh.trans_le hp
  positivity

private def factors (s t : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  diagonal ![(s : ℂ), 0, t, 0, t, s]

private def remainder (s t h L : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  diagonal ![(residual s h L : ℂ), 2 * L * QutritBlocks.weight t s, residual t h L,
    2 * L * QutritBlocks.weight s t, residual t h L, residual s h L]

set_option maxHeartbeats 2400000 in
-- Expand the six-dimensional product and verify its diagonal congruence entrywise.
private lemma certificate (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1) (L : ℝ) :
    (2 : ℂ) • (witness (s + t) L * diff s t (target s t)) =
      factors s t * ((L : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) + witness (s + t) L) *
        (factors s t)ᴴ + remainder s t (s + t) L := by
  have hh : 0 < s + t := by nlinarith
  have hc : (s : ℂ) + t ≠ 0 := by exact_mod_cast hh.ne'
  have hu : 1 - (QutritBlocks.weight t s : ℂ) = QutritBlocks.weight s t := by
    exact_mod_cast show 1 - QutritBlocks.weight t s = QutritBlocks.weight s t by
      linarith [(envelope s t hs ht hn).2.1]
  have hv : 1 - (QutritBlocks.weight s t : ℂ) = QutritBlocks.weight t s := by
    exact_mod_cast show 1 - QutritBlocks.weight s t = QutritBlocks.weight t s by
      linarith [(envelope s t hs ht hn).2.1]
  ext i j
  rw [Matrix.add_apply, factors, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      diff, conjTranspose_apply, Matrix.submatrix_apply] <;>
    norm_num [amp, witness, target, QutritBlocks.index, remainder, Matrix.one_apply, hu, hv] <;>
    simp only [QutritBlocks.weight, residual, add_comm t s, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_pow] <;>
    field_simp <;> ring

/-- The proposed diagonal target saturates the trace test. -/
theorem product_posSemidef (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1) :
    (witness (s + t) (scale (s + t)) * diff s t (target s t)).PosSemidef := by
  have hh : 0 < s + t := by nlinarith
  have hL : 0 < scale (s + t) := by unfold scale; positivity
  have hu := (envelope t s ht hs ((add_comm _ _).trans hn)).1
  have hv := (envelope s t hs ht hn).1
  have hr := residual_nonneg hs (by nlinarith) hh
  have hr' := residual_nonneg ht (by nlinarith) hh
  have hd : (remainder s t (s + t) (scale (s + t))).PosSemidef := by
    unfold remainder
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num <;> positivity
  have hx := ((shifted (witness_hermitian _ _) (witness_square _) hL).mul_mul_conjTranspose_same
    (factors s t)).add hd
  rw [← certificate hs ht hn] at hx
  have hz := hx.smul (show 0 ≤ (2 : ℂ)⁻¹ by positivity)
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hz

/-- Among arbitrary density matrices, the positive-product condition characterizes
the optimizer, including both product endpoints. -/
theorem product_iff (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1)
    {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    (witness (s + t) (scale (s + t)) * diff s t σ).PosSemidef ↔ σ = target s t := by
  refine ⟨fun he ↦ ?_, fun e ↦ e.symm ▸ product_posSemidef hs ht hn⟩
  have hD : (diff s t σ).IsHermitian :=
    (isHermitian_mul_conjTranspose_self _).sub
      ((hσ.kronecker (PosSemidef.one (n := Fin 3))).isHermitian.submatrix _)
  have hh : 0 < s + t := by nlinarith
  have hc := he.isHermitian.eq
  rw [conjTranspose_mul, hD.eq, (witness_hermitian _ _).eq] at hc
  obtain ⟨hz, hw⟩ := commuting_target _ _ _ _ _ htr hh.ne' hc.symm
  have h₀ : σ 0 0 = QutritBlocks.weight t s := by
    simp only [QutritBlocks.weight, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add,
      Complex.ofReal_pow]
    rw [Complex.ofReal_add] at hw
    linear_combination hw / 2
  have hz' : σ 1 0 = 0 := by
    rw [← hσ.isHermitian.eq, conjTranspose_apply, hz, star_zero]
  have h₁ : σ 1 1 = QutritBlocks.weight s t := by
    have hsum := (target_state hs ht hn).2
    simp [trace, target, Fin.sum_univ_two, h₀] at hsum htr
    exact add_left_cancel (htr.trans hsum.symm)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [target, hz, hz', h₀, h₁]

end TDCSG.Physics.SurplusMemory.JointTail.Perfect
