/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StrideMellinTransform
public import TDCSG.Continuation.StableStride
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Matrix transform and determinant on the measured stride register

The input is the representation on observables. The transform holds before
diagonalization. Its determinant can then be computed on the joint basis.
-/

@[expose] public section

noncomputable section

open Complex Module Finset
open scoped Real

namespace TDCSG.Continuation.StrideMellin

open StableStride

variable {N : ℕ} [NeZero N] {s : ℂ} {B : ZMod N →* End ℂ (Space (ZMod N))}

/-- Sum of the periodic matrix series by residue classes. -/
def matrixSeries (B : ZMod N →* End ℂ (Space (ZMod N))) (s : ℂ) : End ℂ (Space (ZMod N)) :=
  ∑ j, series (fun i ↦ if i = j then 1 else 0) s • B j

/-- Test the matrix series at any input and output coordinate. -/
theorem matrix_hasSum (B : ZMod N →* End ℂ (Space (ZMod N))) (hs : 1 < s.re)
    (v : Space (ZMod N)) (x : (ZMod N)ˣ) :
    HasSum (fun n : ℕ ↦ B (↑(n + 1) : ZMod N) v x / ((n : ℂ) + 1) ^ s)
      (matrixSeries B s v x) := by
  simp only [matrixSeries, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine (hasSum_sum (s := univ) fun j _ ↦
    ((hasSum_series (fun i ↦ if i = j then 1 else 0) hs).mul_right (B j v x))).congr_fun fun n ↦ ?_
  simp [ite_mul, div_eq_mul_inv, mul_comm]

/-- Matrix Mellin identity on observables, in the parity coordinates of the output. -/
theorem matrix_mellin (B : ZMod N →* End ℂ (Space (ZMod N))) (hs : 1 < s.re) (ht : s.re < 2)
    (v : Space (ZMod N)) (x : (ZMod N)ˣ) :
    let w := matrixSeries B s v
    HasMellin (corrected (fun j ↦ B j v x)) (1 - s)
      (I * π / sin (π * (s / 2)) * ((w x + B (-1) w x) / 2) +
       π / cos (π * (s / 2)) * ((w x - B (-1) w x) / 2)) := by
  have he := (hasSum_series (fun j ↦ B j v x) hs).unique (matrix_hasSum B hs v x)
  have ho : series (fun j ↦ B (-j) v x) s = B (-1) (matrixSeries B s v) x := by
    have h := (hasSum_series (fun j ↦ B (-j) v x) hs).unique
      ((matrix_hasSum B hs (B (-1) v) x).congr_fun fun n ↦ by
        rw [← mul_apply_eq_comp, ← map_mul, mul_neg_one])
    rw [h]
    simp only [matrixSeries, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    simp only [← mul_apply_eq_comp, ← map_mul, mul_neg_one, neg_one_mul]
  simpa only [he, ho] using corrected_mellin (fun j ↦ B j v x) hs ht

/-- Every extension is diagonal on the common character basis. -/
theorem matrix_wave (h : Extends B) (hs : 1 < s.re) (χ : DirichletCharacter ℂ N) :
    matrixSeries B s (wave χ) = series (h.eigen χ) s • wave χ := by
  funext x
  refine (matrix_hasSum B hs _ x).unique (((hasSum_series (h.eigen χ) hs).mul_right
    (wave χ x)).congr_fun fun n ↦ ?_)
  rw [h.diagonal, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  rfl

/-- Determinant of an operator diagonal on the measured unit waves. -/
theorem det_wave (T : End ℂ (Space (ZMod N))) (c : DirichletCharacter ℂ N → ℂ)
    (hc : ∀ χ, T (wave χ) = c χ • wave χ) : LinearMap.det T = ∏ χ, c χ := by
  classical
  let b : Basis (DirichletCharacter ℂ N) ℂ (Space (ZMod N)) :=
    Basis.mk (wave_independent _) (span_wave _).ge
  have hb (χ : DirichletCharacter ℂ N) : b χ = wave χ := by simp [b]
  have hm : LinearMap.toMatrix b b T = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, hc, ← hb, map_smul, b.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp_all
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]

/-- Determinant for arbitrary information loss on the joint lines. -/
theorem det_series (h : Extends B) (hs : 1 < s.re) :
    LinearMap.det (matrixSeries B s) = ∏ χ, series (h.eigen χ) s :=
  det_wave _ _ (matrix_wave h hs)

/-- At maximal rank the line is evaluated at its primitive conductor. -/
theorem primitive_series (χ : DirichletCharacter ℂ N) (hs : 1 < s.re) :
    series ((action_extends (ZMod N)).eigen χ) s = series χ.primitiveCharacter s := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine (hasSum_series _ hs).unique ((hasSum_series χ.primitiveCharacter hs).congr_fun ?_)
  intro n
  rw [action_eigen]

/-- The maximal determinant includes the principal primitive row, of conductor one. -/
theorem det_maximal (N : ℕ) [NeZero N] (hs : 1 < s.re) :
    LinearMap.det (matrixSeries (action (ZMod N)) s) =
      ∏ χ : DirichletCharacter ℂ N, series χ.primitiveCharacter s := by
  rw [det_series (action_extends _) hs]
  exact prod_congr rfl fun χ _ ↦ primitive_series χ hs

open scoped Classical in
/-- The extension by zero, losing every line at each nonunit. -/
def zeroExtension (N : ℕ) [NeZero N] : ZMod N →* End ℂ (Space (ZMod N)) where
  toFun n := if IsUnit n then action (ZMod N) n else 0
  map_one' := by simp
  map_mul' a b := by
    simp only [IsUnit.mul_iff, map_mul]
    split_ifs <;> simp_all

/-- The unit data alone also admit zero extension. -/
theorem zero_extends (N : ℕ) [NeZero N] : Extends (zeroExtension N) := by
  intro u
  simpa [zeroExtension] using action_extends (ZMod N) u

/-- The zero extension gives the original, possibly imprimitive, rows. -/
theorem zero_eigen (χ : DirichletCharacter ℂ N) :
    ⇑((zero_extends N).eigen χ) = ⇑χ := by
  funext n
  by_cases hn : IsUnit n
  · exact (zero_extends N).eigen_unit χ hn.unit
  change zeroExtension N n (wave χ) 1 = _
  simp [zeroExtension, hn, MulChar.map_nonunit χ hn]

/-- The imprimitive product retains no local factor at any prime dividing the level. -/
theorem det_zero (N : ℕ) [NeZero N] (hs : 1 < s.re) :
    LinearMap.det (matrixSeries (zeroExtension N) s) =
      ∏ χ : DirichletCharacter ℂ N, series χ s := by
  rw [det_series (zero_extends _) hs]
  exact prod_congr rfl fun χ _ ↦ by rw [zero_eigen]

end TDCSG.Continuation.StrideMellin
