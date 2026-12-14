/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CollectivePhaseBasic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Weight projections for a known erasure with arbitrary collective phases

A relative phase on the second site makes the overlap a polynomial.
Every coefficient must therefore be scalar on the logical columns.
One nonzero slice gives the dimension bound.
-/

@[expose] public section

open Finset Polynomial
open scoped ComplexConjugate

namespace TDCSG.Five.CollectivePhase

/-- Ordered survivor strings of a single Hamming weight. -/
abbrev Layer (n w : ℕ) := {x : Fin n → Bool // binaryWeight x = w}

theorem card_layer (n w : ℕ) : Fintype.card (Layer n w) = n.choose w := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x ↦ univ.filter (fun j ↦ x j)
      invFun := fun s j ↦ decide (j ∈ s)
      left_inv := by intro x; funext j; simp
      right_inv := by intro s; ext j; simp }
  have hw (x : Fin n → Bool) : binaryWeight x = w ↔ (e x).card = w := by
    change _ ↔ (univ.filter (fun j ↦ x j)).card = _
    rw [card_filter, binaryWeight]
    have h (a : Bool) : a.toNat = if a then 1 else 0 := by cases a <;> rfl
    simp only [h]
  rw [Fintype.card_congr (e.subtypeEquiv (q := fun s ↦ s.card = w) hw),
    Fintype.card_finset_len, Fintype.card_fin]

variable {n K : ℕ} {A B : ℂ} {V : Fin K → (Fin (n + 1) → Bool) → ℂ}

/-- A column restricted to the erased bit and the weight of the survivors. -/
noncomputable def restricted (V : Fin K → (Fin (n + 1) → Bool) → ℂ)
    (i : Fin (n + 1)) (b : Bool) (w : ℕ) (k : Fin K) (x : Layer n w) : ℂ :=
  erasureSlice V i b k x.val

private noncomputable def gram (V : Fin K → (Fin (n + 1) → Bool) → ℂ)
    (i : Fin (n + 1)) (b d : Bool) (k l : Fin K) : ℂ[X] :=
  ∑ x, C (conj (erasureSlice V i b k x) * erasureSlice V i d l x) * X ^ binaryWeight x

private theorem gram_coeff (i : Fin (n + 1)) (b d : Bool) (k l : Fin K) (w : ℕ) :
    (gram V i b d k l).coeff w =
      star (restricted V i b w k) ⬝ᵥ restricted V i d w l := by
  simp only [gram, finsetSum_coeff, coeff_C_mul_X_pow, eq_comm (a := w), ← sum_filter]
  exact sum_subtype _ (fun x ↦ by simp) _

private theorem gram_eval (hAB : A ≠ B) (i : Fin (n + 1)) (b d : Bool) (k l : Fin K)
    (z : Circle) : (gram V i b d k l).eval (z : ℂ) =
      pairing V i b d A B ⟨1, 1, 1⟩ ⟨1, 1, z⟩ k l collision := by
  classical
  have he (x y : Fin n → Bool) :
      (Error.mk 1 1 1).output A B x = (Error.mk 1 1 z).output A B y ↔ x = y := by
    refine ⟨fun h ↦ funext fun j ↦ ?_, by rintro rfl; rfl⟩
    have hj := congrFun h j
    cases hx : x j <;> cases hy : y j <;> simp [Error.output, hx, hy, hAB, hAB.symm] at hj ⊢
  simp [gram, eval_finsetSum, pairing, collision, he, Error.phase]

private theorem eq_of_circle {p q : ℂ[X]} (h : ∀ z : Circle, p.eval (z : ℂ) = q.eval (z : ℂ)) :
    p = q := by
  have hinj := Circle.coe_injective.comp (AddCircle.injective_toCircle (T := 1) one_ne_zero)
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨z, rfl⟩
  exact h _

/-- Each survivor weight separately has a scalar cross Gram matrix, even
when the erased bits on the two sides differ. -/
theorem KL.layer_gram (h : KL A B V) (hAB : A ≠ B) (i : Fin (n + 1)) (b d : Bool)
    (w : ℕ) : ∃ c : ℂ, ∀ k l,
      star (restricted V i b w k) ⬝ᵥ restricted V i d w l = if k = l then c else 0 := by
  by_cases hK : K = 0
  · subst K; exact ⟨0, fun k ↦ k.elim0⟩
  let a : Fin K := ⟨0, by omega⟩
  refine ⟨(gram V i b d a a).coeff w, fun k l ↦ ?_⟩
  have he : gram V i b d k l = if k = l then gram V i b d a a else 0 := by
    apply eq_of_circle
    intro z
    obtain ⟨c, hc⟩ := h i b d ⟨1, 1, 1⟩ ⟨1, 1, z⟩
    split <;> rename_i hkl <;> simp [gram_eval hAB, hc, hkl]
  rw [← gram_coeff, he]
  split <;> simp

/-- A populated layer bounds the logical dimension by its own size. -/
theorem KL.le_choose (h : KL A B V) (hAB : A ≠ B) {i : Fin (n + 1)} {b : Bool}
    {w : ℕ} {a : Fin K} (ha : restricted V i b w a ≠ 0) : K ≤ n.choose w := by
  obtain ⟨c, hc⟩ := h.layer_gram hAB i b b w
  have hne : c ≠ 0 := by
    intro he
    apply ha
    open scoped ComplexOrder in
      apply dotProduct_star_self_eq_zero.mp
    simp [hc, he]
  have hi : LinearIndependent ℂ (restricted V i b w) := by
    refine Fintype.linearIndependent_iff.mpr fun u hu k ↦ ?_
    have he := congrArg (fun f ↦ star (restricted V i b w k) ⬝ᵥ f) hu
    simpa [dotProduct_sum, dotProduct_smul, hc, mul_ite, hne] using he
  simpa [Module.finrank_pi, card_layer] using hi.fintype_card_le_finrank

/-- The dimension cap needs only identity permutations and relative phases. -/
theorem KL.le_middle (h : KL A B V) (hAB : A ≠ B) (hv : ErasureIsometry V) :
    K ≤ n.choose (n / 2) := by
  by_cases hK : K = 0
  · simp [hK]
  let k : Fin K := ⟨0, by omega⟩
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ x, conj (V k x) * V k x ≠ 0 by simp [hv k k])
  let i : Fin (n + 1) := 0
  let y := i.removeNth x
  refine le_trans (h.le_choose hAB (i := i) (b := x i) (a := k) ?_)
    (Nat.choose_le_middle (binaryWeight y) n)
  intro hz
  have he := congrFun hz ⟨y, rfl⟩
  simp only [restricted, erasureSlice, y, Fin.insertNth_removeNth,
    Function.update_eq_self, Pi.zero_apply] at he
  simp [he] at hx

end TDCSG.Five.CollectivePhase
