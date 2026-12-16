/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.HiddenSpinBranches
import all TDCSG.Tiling.SpinReferenceChannel

/-! # The fixed original code in cyclic order -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip
open TDCSG.Tiling.SpinReference

namespace TDCSG.Walls.HiddenSpin

variable {B : Type} [Fintype B]

/-- The original two columns carry distinct cyclic characters. -/
theorem cyclic_original (t : Fin 3) (i : Fin 2) (w : Word 3) :
    cyclic sixWordCode t i w = (if i = 0 then 1 else χ t) * sixWordCode i w := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := wordEquiv.symm.surjective w
  have h (j : Fin 3) :
      TDCSG.Tiling.SpinFlip.q * χ (t + j) =
        χ t * (TDCSG.Tiling.SpinFlip.q * χ j) := by rw [χ_add, mul_left_comm]
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    first | (fin_cases t <;> exact (one_mul _).symm) |
      (fin_cases t <;> exact (mul_zero _).symm) |
      (have h' := h 0; fin_cases t <;> exact h') |
      (have h' := h 1; fin_cases t <;> exact h') |
      (have h' := h 2; fin_cases t <;> exact h')

theorem cut_original (t : Fin 3) (i : Fin 2) (a : Bool) :
    cut (cyclic sixWordCode t) i a =
      (if i = 0 then 1 else χ t) • cut sixWordCode i a := by
  ext w
  exact cyclic_original t i _

private theorem cancellation (x y : Vec B) :
    ∑ t, ‖x + χ t • y‖ ^ 2 = 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := congrArg (fun z : ℂ ↦ (⟪x, z • y⟫_ℂ).re) χ_sum
  simp only [add_smul, inner_add_right, Complex.add_re, zero_smul, inner_zero_right,
    Complex.zero_re] at h
  simp only [Fin.sum_univ_three, norm_add_sq (𝕜 := ℂ), norm_smul, χ_norm, one_mul,
    RCLike.re_to_complex]
  linarith

private theorem contrast (x y : Vec B) :
    2 * Real.sqrt 3 * (‖x‖ ^ 2 - ‖y‖ ^ 2) ≤
      3 * ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have h := sq_nonneg ‖Real.sqrt 3 • (x + y) - (x - y)‖
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num), real_inner_smul_left, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm y x] at h
  linarith

private theorem discrimination (D : Receiver B) (x y : Vec (Kept 0))
    (hx : ‖x‖ ^ 2 = 2 / 3) (hy : ‖y‖ ^ 2 = 2 / 3) (hs : ‖x + y‖ ^ 2 = 2 / 3) :
    ‖read D 0 x‖ ^ 2 + ‖read D 1 y‖ ^ 2 ≤ (2 + Real.sqrt 3) / 3 := by
  have ha := read_le D (x + y)
  have hb := read_le D (x - y)
  rw [map_add, map_add] at ha
  rw [map_sub, map_sub] at hb
  have h := contrast (read D 1 y) (read D 1 x)
  rw [add_comm (read D 1 y), norm_sub_rev] at h
  have hs' : ‖x - y‖ ^ 2 = 2 := by linarith [parallelogram_law_with_norm ℂ x y]
  have hg : Real.sqrt 3 * (‖read D 0 x‖ ^ 2 - ‖read D 0 y‖ ^ 2 +
      (‖read D 1 y‖ ^ 2 - ‖read D 1 x‖ ^ 2)) ≤ 2 := by
    linarith [contrast (read D 0 x) (read D 0 y)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 3)).mp
  have hh := mul_le_mul_of_nonneg_left (add_le_add (read_le D x) (read_le D y))
    (Real.sqrt_nonneg 3)
  rw [hx, hy] at hh
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem original_bound (D : Receiver B) (d : ℝ)
    (h : ∀ t, d ≤ bell (cyclic sixWordCode t) 0 D) :
    d ≤ (4 + Real.sqrt 3) / 12 := by
  have hb := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
    (mul_le_mul_of_nonneg_left (h t) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
      (bell_cut _ D)
  simp only [cut_original, ↓reduceIte, one_smul, Fin.isValue,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_smul, Nat.cast_ofNat, show (1 : Fin 2) ≠ 0 by decide, cancellation] at hb
  have hz := read_le D (cut sixWordCode 1 false)
  have hw := read_le D (cut sixWordCode 0 true)
  rw [six_shape.z] at hz
  rw [six_shape.w] at hw
  linarith [discrimination D _ _ six_shape.x six_shape.y six_shape.sum,
    sq_nonneg ‖read D 0 (cut sixWordCode 1 false)‖, sq_nonneg ‖read D 1 (cut sixWordCode 0 true)‖]

private def record (z : Fin 2 × Bool) : Vec (Fin 2 × Fin 2 × Bool) :=
  WithLp.toLp 2 fun b ↦ if b.1 = b.2.1 then image 0 z b.2 else 0

private theorem gram_record (z w : Fin 2 × Bool) :
    ⟪input 0 z, input 0 w⟫_ℂ = ⟪record z, record w⟫_ℂ := by
  rw [same_gram]
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, record]

set_option linter.flexible false in
theorem original_attain : ∃ D : Receiver (Fin 2 × Bool), ∀ t,
    bell (cyclic sixWordCode t) 0 D = (4 + Real.sqrt 3) / 12 := by
  obtain ⟨D, hD⟩ := (TDCSG.Physics.SiteDecoder.gram_iff_isometry (input 0) record).mp gram_record
  refine ⟨D, fun t ↦ ?_⟩
  have he (i : Fin 2) (a : Bool) (b : Fin 2 × Bool) :
      read D i (cut sixWordCode i a) b = if i = b.1 then output 0 i a b else 0 :=
    congrArg (fun z ↦ z.snd (i, b)) (hD (i, a))
  have hb := bell_cut (cyclic sixWordCode t) D
  simp [cut_original, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_two, he, output, χ_norm] at hb
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp_rw [Complex.sq_norm] at hb
  norm_num [u, TDCSG.Tiling.SpinReference.q, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.div_re, Complex.div_im] at hb
  nlinarith

/-- The fixed original encoder with the cyclic convention and no site label. -/
theorem original_optimal :
    IsGreatest (Scores (cyclic sixWordCode)) ((4 + Real.sqrt 3) / 12) := by
  obtain ⟨D, h⟩ := original_attain
  refine ⟨⟨Fin 2 × Bool, inferInstance, D, fun t ↦ (h t).ge⟩, ?_⟩
  rintro d ⟨B, _, E, hE⟩
  exact original_bound E d hE

end TDCSG.Walls.HiddenSpin
