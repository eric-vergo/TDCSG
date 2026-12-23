/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.OrbitAttainment
import TDCSG.Physics.SingleSwapExamples

/-!
# The route flag on the closed 27-row table

Run with `lake env lean scripts/reviews/OrbitFlagsReview.lean`. Basis flags let the
receiver undo the last transposition on the true route. The two rounds of
peeling use only the erased labels and hence apply to that receiver too.
-/

set_option autoImplicit false

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.OrbitFlagsReview

open PairedLoss PairedLoss.Examples
open LossCirculation (lossBranch)
open RouteOverlap (write)

/-- Only the number of orbits in the last diagonal changes. -/
theorem counts :
    (diagonalOrbits lost reflect false).card = 5 ∧
    (diagonalOrbits lost reflect true).card = 1 ∧
    (diagonalOrbits lost SingleSwap.unswap false).card = 5 ∧
    (diagonalOrbits lost SingleSwap.unswap true).card = 2 ∧
    (oneSide lost false).card = 8 ∧
    orbitBound lost reflect = 9 ∧ orbitBound lost SingleSwap.unswap = 10 := by decide

private theorem invol : Function.Involutive reflect := (by decide : ∀ x, reflect (reflect x) = x)

variable (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0)

include ha hn in
/-- Any two nonorthogonal pure flags retain the dimension gap. -/
theorem nonorthogonal {Z : Type*} [Fintype Z] [DecidableEq Z]
    (v : Bool → Z → ℂ) (unit : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (overlap : ∑ z, conj (v false z) * v true z ≠ 0) {k : ℕ} (hk : 0 < k) :
    (flagAttainable lost kept a v k ↔ k ≤ 9) ∧
    (flagAttainable lost SingleSwap.kept a v k ↔ k ≤ 10) := by
  obtain ⟨_, _, _, _, _, h₉, h₁₀⟩ := counts
  rw [flagAttainable_iff_le_orbitBound lost kept reflect invol (by decide) invol
    Function.injective_id a ha hn v unit overlap hk, h₉,
    flagAttainable_iff_le_orbitBound lost SingleSwap.kept SingleSwap.unswap
      SingleSwap.unswap_involutive (by decide) SingleSwap.unswap_involutive
      Function.injective_id a ha hn v unit overlap hk, h₁₀]
  exact ⟨Iff.rfl, Iff.rfl⟩

include ha hn in
/-- A jointly injective split can have strict inequality in the orbit bound. -/
theorem split_obstruction :
    (∀ r, Function.Injective fun x ↦ (Split.lose r x, Split.keep r x)) ∧
      ¬Function.Injective (Split.keep false) ∧ orbitBound Split.lose Prod.swap = 2 ∧
      IsGreatest {k | attainable Split.lose Split.keep a k} 1 := by
  obtain ⟨_, _, _, hs, hi, hc⟩ := Split.table
  exact ⟨hs, hi, hc, Split.sharp a ha hn⟩

/-- The two orthogonal basis flags. -/
def basis (r z : Bool) : ℂ := if z = r then 1 else 0

private def correct (p : Bool × Fin 27) : Bool × Fin 27 :=
  (p.1, if p.1 then Equiv.swap 25 26 p.2 else p.2)

private theorem correct_injective : Function.Injective correct := by
  have hinv : Function.Involutive correct := by
    rintro ⟨b, y⟩
    cases b <;> simp [correct]
  exact hinv.injective

private theorem correct_branch (r b : Bool) :
    write correct * lossBranch (lost r) (fun x ↦ (r, kept r x)) b =
      lossBranch (lost r) (fun x ↦ (r, SingleSwap.kept r x)) b := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (r, kept r x)]
  · by_cases h : lost r x = b <;>
      simp [RouteOverlap.write_apply, lossBranch, correct, SingleSwap.kept_eq_swap, h]
  · intro t _ ht
    simp [lossBranch, Ne.symm ht]
  · simp

include ha in
/-- Undo the swap before running the dimension-ten decoder on the control. -/
theorem basis_ten : flagAttainable lost kept a basis 10 := by
  obtain ⟨A, hA, D, hD, he⟩ := SingleSwap.exact_ten a ha
  have h : attainable lost SingleSwap.kept a 10 := ⟨A, hA, Bool, inferInstance, D, hD, he⟩
  have hv (r : Bool) : ∑ z, conj (basis r z) * basis r z = 1 := by
    cases r <;> simp [basis]
  obtain ⟨U, hU, S, fS, d, hc, hx⟩ := flagAttainable_of_attainable _ _ _ basis hv h
  have htag := (flagExact_basis_iff _ _ _ _ _).mp hx
  refine ⟨U, hU, S, fS, fun i ↦ d i * write correct, ?_, ?_⟩
  · calc
      _ = (write correct)ᴴ * (∑ i, (d i)ᴴ * d i) * write correct := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hc, Matrix.mul_one, RouteOverlap.write_gram correct correct_injective]
  · apply (flagExact_basis_iff _ _ _ _ _).mpr
    have hp (i : Bool × (S ⊕ Fin 27)) (r b : Bool) :
        d i * write correct * (a r • lossBranch (lost r) (fun x ↦ (r, kept r x)) b) =
        d i * (a r • lossBranch (lost r) (fun x ↦ (r, SingleSwap.kept r x)) b) := by
      rw [Matrix.mul_assoc, Matrix.mul_smul, correct_branch]
    simpa only [CrossCell.Exact, hp] using htag

include hn in
/-- Even arbitrary encoder branches cannot beat ten when both routes occur. -/
theorem basis_bound {I P D : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype D]
    (encode : P → Matrix (Fin 27) I ℂ) (decode : D → Matrix I (Bool × Fin 27) ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (exact : FlagExact lost kept a basis encode decode) : Fintype.card I ≤ 10 := by
  have htag := (flagExact_basis_iff _ _ _ _ _).mp exact
  by_contra! hk
  have hinj (r : Bool) : Function.Injective fun x ↦ (lost r x, r, kept r x) := by
    intro x y h
    have hh := congrArg (fun p : Bool × Bool × Fin 27 ↦ p.2.2) h
    cases r
    · exact hh
    · exact invol.injective hh
  have hs := supported_core _ _ _ hn hinj _ _ complete htag hk 2
  have hk' := card_le_of_supported _ _ _ _ _ htag _ hs
  rw [show core lost 10 2 = ∅ by decide, Finset.card_empty] at hk'
  omega

include ha hn in
/-- The basis flag restores dimension ten even with the final swap. -/
theorem orthogonal : IsGreatest {k | flagAttainable lost kept a basis k} 10 := by
  refine ⟨basis_ten a ha, ?_⟩
  rintro k ⟨U, _, S, _, d, complete, exact⟩
  simpa using basis_bound a hn (fun _ : Unit ↦ U) d complete exact

#print axioms counts
#print axioms nonorthogonal
#print axioms split_obstruction
#print axioms basis_ten
#print axioms basis_bound
#print axioms orthogonal

end TDCSG.Physics.OrbitFlagsReview
