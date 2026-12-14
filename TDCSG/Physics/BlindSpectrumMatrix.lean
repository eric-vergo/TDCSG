/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Principal minors of constant-triangle matrices

Diagonal conjugation and reordering preserve the principal minors by size
when the two triangles and diagonal are constant. Common diagonal weights
then give identical characteristic polynomials.
-/

@[expose] public section

namespace TDCSG.Physics.BlindSpectrum

open Matrix

/-- A matrix with one constant on the diagonal and one on each strict triangle. -/
def triangle {α : Type*} [LinearOrder α] {R : Type*} (d l u : R) : Matrix α α R :=
  fun i j => if i = j then d else if j < i then l else u

/-- Weight rows by `a` and columns by `b`. -/
def weight {α R : Type*} [Mul R] (a b : α → R) (H : Matrix α α R) : Matrix α α R :=
  fun i j => a i * H i j * b j

private theorem weight_eq {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (a b : α → R) (H : Matrix α α R) :
    weight a b H = diagonal a * H * diagonal b := by
  ext i j
  simp [weight, diagonal_mul, mul_diagonal]

private theorem det_weight {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (a b : α → R) (H : Matrix α α R) :
    (weight a b H).det = H.det * ∏ i, a i * b i := by
  rw [weight_eq, det_mul, det_mul, det_diagonal, det_diagonal, Finset.prod_mul_distrib]
  ring

private theorem det_triangle_submatrix {α β R : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] [CommRing R] (d l u : R) (f : α → β) (hf : Function.Injective f) :
    ((triangle d l u).submatrix f f).det =
      (triangle d l u : Matrix (Fin (Fintype.card α)) _ R).det := by
  let : LinearOrder α := LinearOrder.lift' f hf
  let e := Fintype.orderIsoFinOfCardEq α rfl
  rw [← det_submatrix_equiv_self e.toEquiv]
  congr 1
  ext i j
  have heq : f (e i) = f (e j) ↔ i = j := (hf.eq_iff).trans e.injective.eq_iff
  have hlt : f (e j) < f (e i) ↔ j < i := e.lt_iff_lt
  simp [submatrix_apply, triangle, heq, hlt]

/-- Equal corresponding principal minors give equal characteristic polynomials. -/
theorem charpoly_eq_of_principalMinors {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [Nontrivial R] {H K : Matrix α α R}
    (h : ∀ s : Finset α, (H.submatrix (Subtype.val : s → α) Subtype.val).det =
      (K.submatrix (Subtype.val : s → α) Subtype.val).det) : H.charpoly = K.charpoly := by
  ext k
  by_cases hk : k ≤ Fintype.card α
  · have hh := H.charpoly_coeff_eq_sum_minors (Fintype.card α - k) (Nat.sub_le ..)
    have hK := K.charpoly_coeff_eq_sum_minors (Fintype.card α - k) (Nat.sub_le ..)
    rw [Nat.sub_sub_self hk] at hh hK
    rw [hh, hK]
    simp_rw [h]
  · have hlt := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt]
    all_goals simpa only [Matrix.charpoly_natDegree_eq_dim] using hlt

/-- Arbitrary reordering and nonzero diagonal conjugation of a constant-triangle
matrix preserve its characteristic polynomial after any common row and column weights. -/
theorem weighted_charpoly_eq {α β R : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] [Field R] (d l u : R) (f g : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (v w a b : α → R) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    (weight a b (weight v (fun i => (v i)⁻¹) ((triangle d l u).submatrix f f))).charpoly =
      (weight a b (weight w (fun i => (w i)⁻¹) ((triangle d l u).submatrix g g))).charpoly := by
  apply charpoly_eq_of_principalMinors
  intro s
  have hdet (a b v : α → R) (f : α → β) (hf : Function.Injective f) (hv : ∀ i, v i ≠ 0) :
      ((weight a b (weight v (fun i => (v i)⁻¹) ((triangle d l u).submatrix f f))).submatrix
        (Subtype.val : s → α) Subtype.val).det =
        (triangle d l u : Matrix (Fin (Fintype.card s)) _ R).det * ∏ i : s, a i * b i := by
    change (weight (fun i : s => a i) (fun i : s => b i)
      (weight (fun i : s => v i) (fun i : s => (v i)⁻¹)
        ((triangle d l u).submatrix (fun i : s => f i) (fun i : s => f i)))).det = _
    rw [det_weight, det_weight,
      det_triangle_submatrix d l u (fun i : s => f i) (hf.comp Subtype.val_injective)]
    simp [hv]
  rw [hdet a b v f hf hv, hdet a b w g hg hw]

end TDCSG.Physics.BlindSpectrum
