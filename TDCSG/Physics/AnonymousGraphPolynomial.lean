/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.AnonymousGraphPartition
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial observables of a matrix with hidden labels

The orbit sum of an entry monomial is an injective sum on the entire
address set. Conversely every ordinary graph sum is an invariant polynomial.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.AnonymousGraph

open Fintype

universe u

variable {X : Type u} {V E : Type*} {n : ℕ}

/-- Evaluate a rational polynomial on the ordered entries. -/
def value (p : MvPolynomial (X × X) ℚ) (Q : Matrix X X ℚ) : ℚ :=
  MvPolynomial.eval (fun i => Q i.1 i.2) p

/-- Invariance concerns simultaneous permutations of rows and columns. -/
def Invariant (p : MvPolynomial (X × X) ℚ) : Prop :=
  ∀ (Q : Matrix X X ℚ) (σ : Equiv.Perm X), value p (Q.submatrix σ σ) = value p Q

/-- A separating invariant polynomial at a given degree budget. -/
def Separates (n : ℕ) (Q P : Matrix X X ℚ) : Prop :=
  ∃ p : MvPolynomial (X × X) ℚ, p.totalDegree ≤ n ∧ Invariant p ∧ value p Q ≠ value p P

variable [Fintype X] [Fintype E] [Fintype V] [DecidableEq V]

/-- Sum one monomial per assignment. -/
def graphPoly (X : Type*) [Fintype X] (d : E → V × V) : MvPolynomial (X × X) ℚ :=
  ∑ q : V → X, ∏ e, MvPolynomial.X (q (d e).1, q (d e).2)

theorem graphPoly_degree (d : E → V × V) :
    (graphPoly X d).totalDegree ≤ card E := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro q _
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp

theorem graphPoly_value (d : E → V × V) (Q : Matrix X X ℚ) :
    value (graphPoly X d) Q = ordinary d (fun _ => Q) := by
  simp [value, graphPoly, ordinary]

theorem graphPoly_invariant (d : E → V × V) : Invariant (graphPoly X d) := by
  intro Q σ
  rw [graphPoly_value, graphPoly_value]
  exact ordinary_submatrix d (fun _ => Q) σ

/-- Edges indexing the individual factors of a monomial, with multiplicity. -/
abbrev Factors (s : (X × X) →₀ ℕ) := Σ i : s.support, Fin (s i)

omit [Fintype X] in
private theorem factors_card (s : (X × X) →₀ ℕ) :
    card (Factors s) = s.sum (fun _ k => k) := by
  rw [card_sigma]
  simp only [card_fin, Finsupp.sum]
  exact Finset.sum_coe_sort _ _

omit [Fintype X] in
private theorem factors_prod (s : (X × X) →₀ ℕ) (f : X × X → ℚ) :
    ∏ k : Factors s, f k.1.val = ∏ i ∈ s.support, f i ^ s i := by
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, card_fin]
  exact Finset.prod_coe_sort _ (fun i => f i ^ s i)

variable {Q P : Matrix X X ℚ}

/-- The sums over the hidden permutation agree for every degree-bounded
polynomial, without requiring that the polynomial itself be invariant. -/
theorem orbit_sum [DecidableEq X]
    (h : ∀ (K : Type u) [Fintype K], card K ≤ n → ∀ d : K → X × X,
      distinct d (fun _ => Q) = distinct d (fun _ => P))
    (p : MvPolynomial (X × X) ℚ) (hp : p.totalDegree ≤ n) :
    ∑ σ : Equiv.Perm X, value p (Q.submatrix σ σ) =
      ∑ σ : Equiv.Perm X, value p (P.submatrix σ σ) := by
  simp only [value, MvPolynomial.eval_eq]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hd := h (Factors s) ((factors_card s).trans_le ((MvPolynomial.le_totalDegree hs).trans hp))
    (fun i => i.1.val)
  rw [← permutation_sum, ← permutation_sum] at hd
  simp_rw [← factors_prod]
  exact hd

/-- Agreement on ordinary sums excludes every invariant polynomial up
to the same degree, including inhomogeneous polynomials with cancellations. -/
theorem no_polynomial
    (h : ∀ (K W : Type u) [Fintype K] [Fintype W] [DecidableEq W], card K ≤ n →
      ∀ d : K → W × W, ordinary d (fun _ => Q) = ordinary d (fun _ => P)) :
    ¬ Separates n Q P := by
  classical
  rintro ⟨p, hp, hi, hd⟩
  have he := orbit_sum (Q := Q) (P := P) (fun K _ hk =>
    (ordinary_iff (fun _ : K => Q) (fun _ => P) (card X)).mp
      (fun W _ _ _ => h K W hk) X le_rfl) p hp
  simp only [hi _ _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact hd (mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) he)

/-- Exact equivalence at every degree budget for arbitrary rational matrices. -/
theorem separates_iff :
    Separates n Q P ↔
      ∃ (K W : Type u) (_ : Fintype K) (_ : Fintype W) (_ : DecidableEq W),
        card K ≤ n ∧ ∃ d : K → W × W, ordinary d (fun _ => Q) ≠ ordinary d (fun _ => P) := by
  constructor
  · contrapose!
    exact no_polynomial
  · rintro ⟨K, W, _, _, _, hk, d, hd⟩
    refine ⟨graphPoly X d, (graphPoly_degree d).trans hk, graphPoly_invariant d, ?_⟩
    simpa only [graphPoly_value] using hd

end TDCSG.Physics.AnonymousGraph
