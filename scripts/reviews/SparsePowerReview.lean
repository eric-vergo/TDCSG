/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Downstream checks for sharp stability powers

A four-slot pattern with gaps tests the uniform estimate and its finite witnesses
on a nonreal affine copy. A polynomial with both unit and off-circle roots tests
the fixed-weight classification.
-/

open Polynomial
open TDCSG.Walls

namespace SparsePowerReview

private def slots : Finset ℕ := {1, 5, 12, 21}

private theorem slots_card : slots.card = 4 := by decide

local notation "offset" => (2 + Complex.I)
local notation "stride" => Complex.I

private theorem select_mem : 12 ∈ slots := by decide

/-- The same positive constant works at every node and along every nonzero step. -/
theorem uniform_four :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ slots, ∀ a d : ℂ, d ≠ 0 →
      MaskPower.Control (slots.image fun j : ℕ ↦ a + j * d) (a + b * d) 4 K := by
  simpa only [slots_card] using SparsePower.bound slots

/-- Power four is least even with the offset, stride and interior tap fixed. -/
theorem affine_four :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ MaskPower.Control
      (slots.image fun j : ℕ ↦ offset + j * stride) (offset + 12 * stride) p K} 4 := by
  simpa only [slots_card, Nat.cast_ofNat] using
    SparsePower.isLeast (a := offset) select_mem Complex.I_ne_zero

/-- One full set of coefficients supplies a finite cubic counterexample for each
positive constant, at the chosen interior tap. -/
theorem affine_cubic_witness :
    ∃ w : ℂ → ℂ, (∀ j ∈ slots, w (offset + j * stride) ≠ 0) ∧
      ∀ K : ℝ, 0 < K → ∃ (c : ℂ → ℂ) (ε : ℝ),
        (Function.support c).Finite ∧ Summable c ∧ (∑' z, ‖c z‖) ≤ 1 ∧
        (∀ z, ‖MaskPower.mask (slots.image fun j : ℕ ↦ offset + j * stride) w c z‖ ≤ ε) ∧
        K * ε < ‖w (offset + 12 * stride)‖ * ‖c 0‖ ^ 3 := by
  obtain ⟨w, hw, h⟩ := SparsePower.witnesses slots offset Complex.I_ne_zero
  refine ⟨w, fun j hj ↦ (hw j hj).trans_ne (SparsePower.weights_ne_zero hj), ?_⟩
  intro K hK
  simpa only [Nat.cast_ofNat] using h 12 select_mem 3 (by rw [slots_card]; decide) K hK

private noncomputable def mixedRoots : ℂ[X] := (X - C Complex.I) ^ 2 * (X - C (2 : ℂ)) ^ 4

private theorem mixedRoots_ne : mixedRoots ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))

private theorem offCircle {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 2 := by
  rintro rfl
  norm_num at hz

private theorem unitMultiplicity {z : ℂ} (hz : ‖z‖ = 1) :
    mixedRoots.rootMultiplicity z = if z = Complex.I then 2 else 0 := by
  have offRoot : ¬ IsRoot ((X - C (2 : ℂ)) ^ 4) z := by
    simpa [IsRoot.def] using sub_ne_zero.mpr (offCircle hz)
  change rootMultiplicity z ((X - C Complex.I) ^ 2 * (X - C (2 : ℂ)) ^ 4) = _
  rw [rootMultiplicity_mul mixedRoots_ne, rootMultiplicity_eq_zero offRoot, add_zero]
  split_ifs with h
  · subst z
    exact rootMultiplicity_X_sub_C_pow _ _
  · apply rootMultiplicity_eq_zero
    simpa [IsRoot.def] using sub_ne_zero.mpr h

/-- The double root at `I` determines the least power despite a quadruple root at `2`. -/
theorem mixed_roots_least :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ SparsePower.Estimate p K mixedRoots} 3 := by
  let mult (z : {z : ℂ // ‖z‖ = 1}) := mixedRoots.rootMultiplicity z.val
  have hle (z : {z : ℂ // ‖z‖ = 1}) : mult z ≤ 2 := by
    change mixedRoots.rootMultiplicity z.val ≤ 2
    rw [unitMultiplicity z.property]
    split_ifs <;> omega
  have hb : BddAbove (Set.range mult) := ⟨2, by rintro _ ⟨z, rfl⟩; exact hle z⟩
  have : Nonempty {z : ℂ // ‖z‖ = 1} := ⟨⟨Complex.I, Complex.norm_I⟩⟩
  have hI : mult ⟨Complex.I, Complex.norm_I⟩ = 2 := by
    change mixedRoots.rootMultiplicity Complex.I = 2
    rw [unitMultiplicity Complex.norm_I, ite_eq_left rfl]
  have he : iSup mult = 2 :=
    le_antisymm (ciSup_le hle) (hI ▸ le_ciSup hb ⟨Complex.I, Complex.norm_I⟩)
  have h := SparsePower.fixed_isLeast mixedRoots_ne
  change IsLeast _ (iSup mult + 1) at h
  simpa only [he] using h

/-- The obstruction at the genuinely nonreal root gives a finite signal even when
the prescribed translation step is also nonreal. -/
theorem mixed_roots_finite_failure (K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖SparsePower.act stride mixedRoots c z‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ 2 :=
  SparsePower.unit_counterexample Complex.norm_I Complex.I_ne_zero
    (dvd_mul_right _ _) le_rfl hK

/-- Even a nonzero constant polynomial fails to give a power-zero estimate. -/
theorem constant_power_zero_fails :
    ¬ ∃ K : ℝ, 0 < K ∧ SparsePower.Estimate 0 K (1 : ℂ[X]) := by
  intro h
  exact SparsePower.fixed_iff.mp h 1 norm_one (by simp)

/-- The uniform statement for an empty pattern has least power zero. -/
theorem empty_pattern_least :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ ∀ b ∈ (∅ : Finset ℕ), ∀ a d : ℂ, d ≠ 0 →
      MaskPower.Control ((∅ : Finset ℕ).image fun j : ℕ ↦ a + j * d) (a + b * d) p K} 0 := by
  simpa only [Finset.card_empty] using SparsePower.uniform_isLeast ∅

#print axioms SparsePower.bound
#print axioms SparsePower.witnesses
#print axioms SparsePower.unit_counterexample
#print axioms SparsePower.fixed_iff
#print axioms SparsePower.fixed_isLeast
#print axioms SparsePower.isLeast
#print axioms SparsePower.uniform_isLeast
#print axioms uniform_four
#print axioms affine_four
#print axioms affine_cubic_witness
#print axioms mixed_roots_least
#print axioms mixed_roots_finite_failure
#print axioms constant_power_zero_fails
#print axioms empty_pattern_least

end SparsePowerReview
