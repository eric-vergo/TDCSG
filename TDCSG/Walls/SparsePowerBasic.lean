/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskProgression
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomials of a translation on the discrete plane
-/

open Polynomial Finset

namespace TDCSG.Walls.SparsePower

noncomputable section

/-- Translation by a single step. -/
@[expose] public def shift (d : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := f (x - d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Substitute the translation by `d` into a polynomial. -/
@[expose] public def act (d : ℂ) : ℂ[X] →ₐ[ℂ] Module.End ℂ (ℂ → ℂ) := aeval (shift d)

variable (d : ℂ) (p q : ℂ[X]) (f : ℂ → ℂ) (x : ℂ)

public theorem act_mul : act d (p * q) f = act d p (act d q f) := by
  rw [map_mul]
  rfl

public theorem act_sum {ι : Type} (s : Finset ι) (g : ι → ℂ[X]) :
    act d (∑ i ∈ s, g i) f x = ∑ i ∈ s, act d (g i) f x := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]

public theorem act_C (a : ℂ) : act d (C a) f x = a * f x := by
  rw [act, aeval_C, Module.algebraMap_end_apply]
  rfl

public theorem act_X : act d X f x = f (x - d) := by
  rw [act, aeval_X]
  rfl

private theorem shift_pow (n : ℕ) : ((shift d) ^ n) f x = f (x - n * d) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ((shift d) ^ n) f (x - d) = _
    rw [ih]
    push_cast
    ring_nf

public theorem act_monomial (n : ℕ) (a : ℂ) :
    act d (monomial n a) f x = a * f (x - n * d) := by
  rw [act, aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
  simp [shift_pow]

public theorem act_eq_sum : act d p f x =
    ∑ n ∈ p.support, p.coeff n * f (x - n * d) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [act_sum]
  exact sum_congr rfl fun n _ ↦ by rw [C_mul_X_pow_eq_monomial, act_monomial]

public theorem act_bound {ε : ℝ} (he : ∀ z, ‖f z‖ ≤ ε) :
    ‖act d p f x‖ ≤ (∑ n ∈ p.support, ‖p.coeff n‖) * ε := by
  rw [act_eq_sum, sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  gcongr
  exact he _

end

end TDCSG.Walls.SparsePower
