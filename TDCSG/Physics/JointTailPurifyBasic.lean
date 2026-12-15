/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailBasic
import Mathlib.Tactic

/-!
# Polar contractions and the Powers–Størmer inequality for finite matrices
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {N S : Type*} [Fintype N] [Fintype S] [DecidableEq N] [DecidableEq S]

omit [DecidableEq N] in
open scoped Classical in
/-- Positive square roots, including singular matrices. -/
theorem root_exists {D : Matrix N N ℂ} (hD : D.PosSemidef) :
    ∃ R : Matrix N N ℂ, R.PosSemidef ∧ R * R = D :=
  ⟨CFC.sqrt D, nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hD)⟩

omit [DecidableEq N] in
open scoped Classical in
private lemma inverse_exists {R : Matrix N N ℂ} (hR : R.IsHermitian) :
    ∃ G : Matrix N N ℂ, G.IsHermitian ∧ R * R * G = R ∧ G * R * R * G * G = G := by
  let U := hR.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) U
  let a (i : N) := (hR.eigenvalues i : ℂ)
  let b (i : N) := (a i)⁻¹
  have hr : R = g (diagonal a) := hR.spectral_theorem
  refine ⟨g (diagonal b), ?_, ?_, ?_⟩
  · change star (g (diagonal b)) = _
    rw [← map_star]
    congr 1
    ext i j
    by_cases hi : i = j
    · subst j
      simp [b, a]
    · simp [hi, Ne.symm hi]
  · rw [hr, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases ha : a i = 0 <;> simp [b, ha]
  · rw [hr, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    simp only [diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases ha : a i = 0 <;> simp [b, ha]

private lemma projection_complement {P : Matrix N N ℂ} (hp : P.IsHermitian)
    (he : P * P = P) : (1 - P).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (1 - P)
  simpa [conjTranspose_sub, hp.eq, Matrix.sub_mul, Matrix.mul_sub, he] using h

/-- A polar contraction suffices to obtain the square root of the row Gram matrix.
The rectangular factors need no extra rows or columns. -/
theorem polar (X : Matrix N S ℂ) :
    ∃ U : Matrix N S ℂ, (X * Uᴴ).PosSemidef ∧ X * Uᴴ * (X * Uᴴ) = X * Xᴴ ∧
      (1 - Uᴴ * U).PosSemidef ∧ (1 - U * Uᴴ).PosSemidef := by
  obtain ⟨R, hR, hr⟩ := root_exists (posSemidef_self_mul_conjTranspose X)
  obtain ⟨G, hG, hrG, hgr⟩ := inverse_exists hR.isHermitian
  let U := G * X
  have he : X * Uᴴ = R := by
    rw [show U = G * X from rfl, conjTranspose_mul, hG.eq, ← Matrix.mul_assoc, ← hr, hrG]
  have hu : U * Uᴴ * U = U := by
    unfold U
    simp only [conjTranspose_mul, hG.eq, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc G X Xᴴ, ← hr, ← Matrix.mul_assoc G R R, hgr]
  refine ⟨U, by rw [he]; exact hR, by rw [he, hr], ?_, ?_⟩
  · apply projection_complement (isHermitian_conjTranspose_mul_self U)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hu]
  · apply projection_complement (isHermitian_mul_conjTranspose_self U)
    rw [← Matrix.mul_assoc, hu]

private lemma rotated_square (U : unitaryGroup N ℂ) (R : Matrix N N ℂ) :
    let W : Matrix N N ℂ := U
    Wᴴ * (R * R) * W = (Wᴴ * R * W) * (Wᴴ * R * W) := by
  have h : (U : Matrix N N ℂ) * (U : Matrix N N ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  dsimp only
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix N N ℂ), h, Matrix.one_mul]

private lemma square_diag {A B : Matrix N N ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (x : N → ℝ) (h : A - B = diagonal (fun i ↦ (x i : ℂ))) (i : N) :
    (((A - B) * (A - B)) i i).re ≤ |((A * A - B * B) i i).re| := by
  have h₁ : 0 ≤ (A i i).re := hA.diag_nonneg.1
  have h₂ : 0 ≤ (B i i).re := hB.diag_nonneg.1
  have hx : x i = (A i i).re - (B i i).re := by
    simpa using congrArg (fun M : Matrix N N ℂ ↦ (M i i).re) h.symm
  have he : A * A - B * B = A * (A - B) + (A - B) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [he, h, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.add_apply, mul_diagonal,
    diagonal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero]
  rw [hx]
  rcases le_total (A i i).re (B i i).re with hle | hle
  · apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr hle)]
  · apply le_trans _ (le_abs_self _)
    nlinarith only [mul_nonneg h₂ (sub_nonneg.mpr hle)]

/-- Finite Powers–Størmer inequality in overlap form, for any choices of positive
square roots of the two Gram matrices. -/
theorem powers_stormer {R T D H : Matrix N N ℂ} (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hD : D.IsHermitian) (hH : H.IsHermitian) (hr : R * R = D) (ht : T * T = H) :
    D.trace.re + H.trace.re - traceNorm (hD.sub hH) ≤ 2 * (R * T).trace.re := by
  let h := hR.isHermitian.sub hT.isHermitian
  let U := h.eigenvectorUnitary
  let W : Matrix N N ℂ := U
  have hdiag : Wᴴ * R * W - Wᴴ * T * W = diagonal (fun i ↦ (h.eigenvalues i : ℂ)) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact diagonalize h
  have hb : (Wᴴ * ((R - T) * (R - T)) * W).trace.re ≤ traceNorm (hD.sub hH) := by
    apply le_trans _ (ReflectionCost.sum_abs_diag_le (hD.sub hH) U)
    rw [trace, Complex.re_sum]
    apply sum_le_sum
    intro i _
    have hi := square_diag (hR.conjTranspose_mul_mul_same W) (hT.conjTranspose_mul_mul_same W)
      h.eigenvalues hdiag i
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← rotated_square U (R - T),
      ← rotated_square U R, ← rotated_square U T, hr, ht, ← Matrix.sub_mul,
      ← Matrix.mul_sub] at hi
    exact hi
  have hw : W * Wᴴ = 1 := Unitary.coe_mul_star_self U
  rw [trace_mul_cycle, hw, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hr, ht, trace_sub, trace_sub, trace_sub, trace_mul_comm T R] at hb
  simp only [Complex.sub_re] at hb
  linarith

end TDCSG.Physics.SurplusMemory.JointTail
