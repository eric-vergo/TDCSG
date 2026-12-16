/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerBasic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Nonzero roots of sparse polynomials

The operator `X ∂ - k` removes one occupied exponent and costs at most
one order of vanishing.
-/

open Polynomial Finset Filter Topology

namespace TDCSG.Walls.SparsePower

noncomputable section

/-- The multiplicity at any nonzero point is smaller than the number of slots. -/
public theorem no_power {s : Finset ℕ} {p : ℂ[X]} {z : ℂ}
    (hp : p ≠ 0) (hs : p.support ⊆ s) (hz : z ≠ 0) : ¬ (X - C z) ^ s.card ∣ p := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    intro hd
    obtain ⟨b, hb⟩ := support_nonempty.mpr hp
    have hpos := card_pos.mpr (show s.Nonempty from ⟨b, hs hb⟩)
    by_cases h : ∀ k ∈ p.support, k = b
    · have hr := dvd_iff_isRoot.mp ((dvd_pow_self _ hpos.ne').trans hd)
      rw [IsRoot.def, eval_eq_sum, Polynomial.sum_def, sum_eq_single_of_mem b hb
        (fun i hi hne ↦ (hne (h i hi)).elim)] at hr
      exact mul_ne_zero (mem_support_iff.mp hb) (pow_ne_zero _ hz) hr
    push Not at h
    obtain ⟨k, hk, hkb⟩ := h
    let q := X * derivative p - C (k : ℂ) * p
    have hc (j : ℕ) : q.coeff j = p.coeff j * (j - (k : ℂ)) := by
      cases j with
      | zero => simp [q, mul_comm]
      | succ j =>
        unfold q
        rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
        push_cast
        ring
    have hq : q ≠ 0 := by
      apply support_nonempty.mp
      refine ⟨b, mem_support_iff.mpr ?_⟩
      rw [hc]
      exact mul_ne_zero (mem_support_iff.mp hb) (sub_ne_zero.mpr (by exact_mod_cast hkb.symm))
    have ht : q.support ⊆ s.erase k := by
      intro i hi
      rw [mem_support_iff, hc, mul_ne_zero_iff] at hi
      exact mem_erase.mpr ⟨fun e ↦ hi.2 (by rw [e, sub_self]), hs (mem_support_iff.mpr hi.1)⟩
    apply ih (s.erase k) (erase_ssubset (hs hk)) hq ht
    rw [card_erase_of_mem (hs hk)]
    have hle : (X - C z) ^ (s.card - 1) ∣ p :=
      (pow_dvd_pow _ (Nat.sub_le _ _)).trans hd
    refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right hle _)
    obtain ⟨u, rfl⟩ := hd
    rw [derivative_mul, derivative_pow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _)

end

end TDCSG.Walls.SparsePower
