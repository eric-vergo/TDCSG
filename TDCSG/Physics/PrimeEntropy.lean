/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimeModes
public import TDCSG.Physics.Entropy

/-!
# A Bell pair on an index-p quotient

Take equal amplitudes on equal cosets of a normalized reading. The trace-normalized
reduced state has purity 1/p and Rényi-2 entropy log p in natural units.
The Bell amplitude is invariant under each simultaneous physical translation.
-/

@[expose] public section

noncomputable section

open Matrix TDCSG.PermutationWires
open scoped Classical

namespace TDCSG.Five.PrimeModes

variable {p : ℕ} [hp : Fact p.Prime] (f : Reading p)

/-- The two ends of the pair use the same physical quotient. -/
abbrev Register := Order ⧸ f.val.ker

scoped instance : Fintype (Register f) := Fintype.ofEquiv _ (quotientEquiv f).symm.toEquiv

theorem card_register : Fintype.card (Register f) = p :=
  (Fintype.card_congr (quotientEquiv f).toEquiv).trans (ZMod.card p)

/-- Unnormalized amplitude. The project convention normalizes in `reduced`. -/
def bell : Matrix (Register f) (Register f) ℂ := 1

theorem bell_translate (x : Order) (i j : Register f) :
    bell f (i + x) (j + x) = bell f i j := by
  simp [bell, Matrix.one_apply]

theorem reduced_bell : reduced (bell f) = (p : ℂ)⁻¹ • bell f := by
  simp [bell, reduced, card_register]

theorem trace_reduced_bell : (reduced (bell f)).trace = 1 := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [reduced_bell, trace_smul, bell, trace_one, card_register, smul_eq_mul,
    inv_mul_cancel₀ hn]

theorem purity_bell : (reduced (bell f) * reduced (bell f)).trace = (p : ℂ)⁻¹ := by
  conv => lhs; arg 1; lhs; rw [reduced_bell]
  rw [Matrix.smul_mul, bell, one_mul, trace_smul, ← bell, trace_reduced_bell, smul_eq_mul,
    mul_one]

/-- Conversion from the project's bit convention to natural units. -/
theorem entropy_bell : renyiTwo (bell f) * Real.log 2 = Real.log p := by
  rw [renyiTwo, purity_bell,
    show (p : ℂ)⁻¹ = ((↑((p : ℝ)⁻¹)) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, Real.logb_inv, neg_neg, Real.logb, div_mul_cancel₀ _ (by positivity)]

end TDCSG.Five.PrimeModes

end

end
