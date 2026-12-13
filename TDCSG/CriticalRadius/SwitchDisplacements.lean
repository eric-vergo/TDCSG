/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Switch displacements

The change in the pulled-back centre at a switch is a difference of physical disk centres
divided by a root of unity. At fixed order these changes belong to one finite set.
-/

@[expose] public section

open Complex Polynomial Set
open scoped Real

namespace TDCSG.CriticalRadius

open scoped Classical in
/-- The finite set of displacements available to a switch of order `n`. -/
noncomputable def switchDisplacements (n : ℕ) : Finset ℂ :=
  let C : Finset ℂ := {leftCenter, rightCenter}
  insert 0 (((C ×ˢ C) ×ˢ nthRootsFinset n (1 : ℂ)).image fun x ↦ (x.1.2 - x.1.1) / x.2)

/-- A switch may leave the pulled-back centre fixed. -/
theorem zero_mem_switchDisplacements (n : ℕ) : 0 ∈ switchDisplacements n := by
  classical
  exact Finset.mem_insert_self _ _

/-- Every switch displacement at nonzero order belongs to `switchDisplacements n`. -/
theorem sub_mem_switchDisplacements_of_switch {n : ℕ} (hn : n ≠ 0) {a b c d : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) {k : ℕ}
    (hk : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    b - a ∈ switchDisplacements n := by
  classical
  let q := exp (-(2 * π * I / n)) ^ k
  have hq : q ∈ nthRootsFinset n (1 : ℂ) :=
    (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (by
      rw [show q = _ ^ k from rfl, pow_right_comm, exp_rotationAngle_pow_self hn, one_pow])
  have hc' : c ∈ ({leftCenter, rightCenter} : Finset ℂ) := by simpa using hc
  have hd' : d ∈ ({leftCenter, rightCenter} : Finset ℂ) := by simpa using hd
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨((c, d), q), ?_, ?_⟩)
  · exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hc', hd'⟩, hq⟩
  · change (d - c) / q = b - a
    rw [← hk, mul_div_cancel_left₀ _ (ne_zero_of_mem_nthRootsFinset one_ne_zero hq)]

end TDCSG.CriticalRadius
