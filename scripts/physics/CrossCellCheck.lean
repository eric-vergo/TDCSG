/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.CrossCellRecovery

/-!
# Normalization and every decoded entry in the reflected two-cell control
-/

open TDCSG.Physics CrossCell
open scoped Matrix ComplexConjugate

namespace CrossCellCheck

/-- An injective split on each route and normalized route amplitudes make
the packed noise trace preserving on the whole input space. -/
theorem complete {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq E] (lost : Bool → X → E) (kept : Bool → X → Y)
    (hk : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∑ r, ∑ e, (a r • LossCirculation.lossBranch (lost r) (kept r) e)ᴴ *
        (a r • LossCirculation.lossBranch (lost r) (kept r) e) = 1 := by
  simp_rw [LossCirculation.scaled_lossBranch_gram _ _ (hk _)]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.sum_apply, mul_comm] using ha
  · simp [Matrix.sum_apply, hij]

private def reflected (r : Bool) (x : Bool × Bool) : Bool × Bool :=
  (!r == !x.1, x.2)

/-- Encode each logical basis ket with equal amplitudes on the two cells.
Tracing out the first packed bit gives the full logical matrix unit. -/
theorem decoded_entry (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (i j u v : Bool) :
    let ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      (1 / 2 : ℂ) • Matrix.of (fun x y ↦ if x.2 = i ∧ y.2 = j then 1 else 0)
    (∑ c : Bool, HiddenLocation.packed a (fun _ ↦ Prod.fst) reflected ρ
      (reflected false (c, u)) (reflected false (c, v))) =
      if u = i ∧ v = j then 1 else 0 := by
  have h (x : Bool × Bool) : reflected false x = reflected true (!x.1, x.2) :=
    (by decide : ∀ x, reflected false x = reflected true (!x.1, x.2)) x
  have hi (r : Bool) : Function.Injective (reflected r) := by cases r <;> decide
  dsimp only
  simp only [packed_of_reflection _ _ (fun x ↦ (!x.1, x.2)) h hi, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, eq_self, ite_true, Fintype.sum_bool]
  rw [Fintype.sum_bool] at ha
  split_ifs <;> first | ring1 | linear_combination ha

#print axioms complete
#print axioms decoded_entry

end CrossCellCheck
