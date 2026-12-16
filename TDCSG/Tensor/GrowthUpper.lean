/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GrowthUpperLattice
public import TDCSG.Tensor.CapacitySynthesisBasic

/-! # Explicit quadratic bounds for arbitrary seeds at crystallographic orders -/

public section

open Complex
open scoped Real ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthUpper

variable {m n k w : ℕ} {r s : ℝ} {z : ℂ}

private theorem orbit_bound {η : ℂ} {p : ℤ} (hp : p = 0 ∨ p = 1)
    (hi : 6 / 7 ≤ |η.im|) (hu : ‖η‖ = 1)
    (hη : η ^ 2 = p * η + (-1 : ℤ)) (hc : conj η = p - η)
    (h₁ : exp (-(2 * π * I / m)) ∈ intLattice η)
    (h₂ : exp (-(2 * π * I / n)) ∈ intLattice η) (r s : ℝ) (z : ℂ) :
    (orbit m n r s z).encard ≤ ↑(6 * (⌊7 / 3 * (1 + max r s)⌋₊ + 1) ^ 2 : ℕ) := by
  by_cases hz : z ∈ diskUnion r s
  · apply encard_of_affine (z := z) hp hi hu hc
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨norm_le_of_mem_diskUnion (apply_mem_diskUnion hg hz),
      exists_affine hη hc h₁ h₂ hg z⟩
  · have h : orbit m n r s z ⊆ {z} := by
      rintro _ ⟨g, hg, rfl⟩
      exact apply_eq_of_notMem_diskUnion hg hz
    refine (Set.encard_le_encard h).trans ?_
    rw [Set.encard_singleton, ← Nat.cast_one (R := ℕ∞), ENat.natCast_le_natCast]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- An arbitrary starting point and either radius are allowed. The translations for
each linear part are counted in a window centered at the negative rotated seed. -/
theorem orbit_le_max (hl : m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) (r s : ℝ) (z : ℂ) :
    (orbit m n r s z).encard ≤ ↑(6 * (⌊7 / 3 * (1 + max r s)⌋₊ + 1) ^ 2 : ℕ) := by
  rcases (lcm_mem_iff m n).mp hl with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · have hmem {l : ℕ} (h : l ∣ 4) : exp (-(2 * π * I / l)) ∈ intLattice I := by
      rw [exp_rotationAngle_eq_pow (by decide) h, exp_neg_two_pi_I_div_four]
      exact intLattice.pow_mem I_sq_eq_int_mul_add (intLattice.neg_mem intLattice.self_mem) _
    exact orbit_bound (.inl rfl) (by norm_num) norm_I I_sq_eq_int_mul_add
      conj_I_eq_int_sub (hmem hm) (hmem hn) r s z
  · have hmem {l : ℕ} (h : l ∣ 6) :
        exp (-(2 * π * I / l)) ∈ intLattice (exp (-(2 * π * I / (6 : ℕ)))) := by
      rw [exp_rotationAngle_eq_pow (by decide) h]
      exact intLattice.pow_mem exp_neg_two_pi_I_div_six_sq intLattice.self_mem _
    have hi : 6 / 7 ≤ |(exp (-(2 * π * I / (6 : ℕ)))).im| := by
      rw [exp_neg_two_pi_I_div_six]
      suffices 6 / 7 ≤ |Real.sqrt 3 / 2| by simpa
      refine le_trans ?_ (le_abs_self _)
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    exact orbit_bound (.inr rfl) hi (norm_exp_rotationAngle _) exp_neg_two_pi_I_div_six_sq
      conj_exp_neg_two_pi_I_div_six (hmem hm) (hmem hn) r s z

/-- The common-radius count, retaining the integer part of the projected width. -/
theorem orbit_le (hl : m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) (r : ℝ) (z : ℂ) :
    (orbit m n r r z).encard ≤ ↑(6 * (⌊7 / 3 * (1 + r)⌋₊ + 1) ^ 2 : ℕ) := by
  simpa using orbit_le_max hl r r z

/-- Every nontrivial logical dimension uses at least eight distinct sites per unit. -/
theorem fits_le_max (hl : m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) (hr : 0 ≤ max r s)
    (hk : 2 ≤ k) (hf : Fits (orbit m n r s z) w k) :
    (k : ℝ) ≤ 25 / 3 * (1 + max r s) ^ 2 := by
  have h := ENat.natCast_le_natCast.mp ((hf.sites hk).trans (orbit_le_max hl r s z))
  have h' : 8 * (k : ℝ) ≤ 6 * ((⌊7 / 3 * (1 + max r s)⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast h
  have hb : (⌊7 / 3 * (1 + max r s)⌋₊ : ℝ) + 1 ≤ 10 / 3 * (1 + max r s) := by
    linarith [Nat.floor_le (show 0 ≤ 7 / 3 * (1 + max r s) by linarith)]
  have ht : 8 * (k : ℝ) ≤ 6 * (10 / 3 * (1 + max r s)) ^ 2 := h'.trans (by gcongr)
  linarith

/-- A uniform quadratic dimension bound at a common nonnegative radius. -/
theorem fits_le (hl : m.lcm n ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) (hr : 0 ≤ r)
    (hk : 2 ≤ k) (hf : Fits (orbit m n r r z) w k) :
    (k : ℝ) ≤ 25 / 3 * (1 + r) ^ 2 := by
  simpa using fits_le_max hl (le_max_of_le_left hr) hk hf

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthUpper
