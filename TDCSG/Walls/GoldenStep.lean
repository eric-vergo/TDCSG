/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Lattice

/-!
# Golden scaling on fivefold labels

The sum of the two adjacent shifts multiplies the physical projection by φ − 1 and
the internal projection by −φ. Its k-th iterate on an adjacent root therefore has
norms ‖1 − ζ‖ (φ − 1)^k and ‖1 − ζ²‖ φ^k respectively.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

/-- Side length of the unit circumradius pentagon. -/
noncomputable def shortChord : ℝ := ‖1 - zeta‖

/-- Diagonal length of the unit circumradius pentagon. -/
noncomputable def longChord : ℝ := ‖1 - zeta ^ 2‖

/-- Sum of the two adjacent shifts. -/
def goldenStep : Label →+ Label where
  toFun a j := a (j + 1) + a (j + 4)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp; abel

/-- The positive choice of root at scale k in direction i. -/
def goldenRoot (k : ℕ) (i : Fin 5) : Label := goldenStep^[k] (basis i - basis (i + 1))

/-- The five adjacent roots and their negatives after k steps. -/
def IsGoldenRoot (k : ℕ) (a : Label) : Prop :=
  ∃ i, a = goldenRoot k i ∨ a = -goldenRoot k i

theorem shortChord_sq : shortChord ^ 2 = 3 - φ := by
  rw [shortChord, Complex.sq_norm, normSq_sub, normSq_one, ← Complex.sq_norm, norm_zeta,
    one_mul, conj_re, re_zeta]
  ring

theorem longChord_sq : longChord ^ 2 = 2 + φ := by
  rw [longChord, Complex.sq_norm, normSq_sub, normSq_one, ← Complex.sq_norm, norm_pow, norm_zeta,
    one_mul, conj_re, re_zeta_sq]
  ring

theorem shortChord_pos : 0 < shortChord := by
  have h : 0 ≤ shortChord := norm_nonneg _
  nlinarith [shortChord_sq, Real.goldenRatio_lt_two]

theorem longChord_pos : 0 < longChord := by
  have h : 0 ≤ longChord := norm_nonneg _
  nlinarith [longChord_sq, Real.goldenRatio_pos]

theorem longChord_eq : longChord = φ * shortChord := by
  apply (sq_eq_sq₀ longChord_pos.le (mul_pos Real.goldenRatio_pos shortChord_pos).le).mp
  rw [mul_pow, longChord_sq, shortChord_sq, Real.goldenRatio_sq]
  nlinarith [Real.goldenRatio_sq]

theorem internal_add (a b : Label) : internal (a + b) = internal a + internal b := by
  simp [internal, Lattice.mode, add_mul, Finset.sum_add_distrib]

theorem internal_neg (a : Label) : internal (-a) = -internal a := by
  simp [internal, Lattice.mode, Finset.sum_neg_distrib]

theorem internal_sub (a b : Label) : internal (a - b) = internal a - internal b := by
  rw [sub_eq_add_neg, internal_add, internal_neg, sub_eq_add_neg]

theorem internal_basis (i : Fin 5) : internal (basis i) = dir i ^ 2 := by
  simp [internal, Lattice.mode, basis_apply, dir]

theorem internal_mul_conj_dir (a : Label) (j : Fin 5) :
    internal a * conj (dir j) ^ 2 = internal (fun k ↦ a (k + j)) := by
  change (∑ i, (a i : ℂ) * dir i ^ 2) * _ = ∑ i, (a (i + j) : ℂ) * dir i ^ 2
  simp only [Finset.sum_mul, mul_assoc, ← mul_pow, dir_mul_conj_dir]
  exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun k ↦ by simp

theorem goldenStep_apply (a : Label) (j : Fin 5) :
    goldenStep a j = a (j + 1) + a (j + 4) := rfl

theorem weight_goldenStep (a : Label) : weight (goldenStep a) = weight a + weight a := by
  change weight ((fun j ↦ a (j + 1)) + (fun j ↦ a (j + 4)) : Label) = _
  rw [map_add, weight_shift, weight_shift]

private theorem conj_dir_one : conj (dir 1) = zeta ^ 4 := by
  simpa [dir] using conj_zeta

private theorem conj_dir_four : conj (dir 4) = zeta := by
  change conj (zeta ^ 4) = zeta
  rw [← conj_zeta, starRingEnd_self_apply]

theorem proj_goldenStep (a : Label) : proj (goldenStep a) = ((φ : ℂ) - 1) * proj a := by
  change proj ((fun j ↦ a (j + 1)) + (fun j ↦ a (j + 4)) : Label) = _
  rw [map_add, ← proj_mul_conj_dir, ← proj_mul_conj_dir, conj_dir_one, conj_dir_four,
    ← zeta_add_zeta_pow_four]
  ring

theorem internal_goldenStep (a : Label) : internal (goldenStep a) = -(φ : ℂ) * internal a := by
  change internal ((fun j ↦ a (j + 1)) + (fun j ↦ a (j + 4)) : Label) = _
  rw [internal_add, ← internal_mul_conj_dir, ← internal_mul_conj_dir, conj_dir_four,
    ← map_pow, show dir 1 = zeta by simp [dir], conj_zeta_sq, ← zeta_sq_add_zeta_cube]
  ring

theorem norm_proj_goldenStep (a : Label) :
    ‖proj (goldenStep a)‖ = (φ - 1) * ‖proj a‖ := by
  rw [proj_goldenStep, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]

theorem norm_internal_goldenStep (a : Label) :
    ‖internal (goldenStep a)‖ = φ * ‖internal a‖ := by
  rw [internal_goldenStep, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.goldenRatio_pos]

theorem goldenRoot_succ (k : ℕ) (i : Fin 5) :
    goldenRoot (k + 1) i = goldenStep (goldenRoot k i) :=
  Function.iterate_succ_apply' _ _ _

theorem weight_goldenRoot (k : ℕ) (i : Fin 5) : weight (goldenRoot k i) = 0 := by
  induction k with
  | zero => simp [goldenRoot]
  | succ k ih => rw [goldenRoot_succ, weight_goldenStep, ih, add_zero]

/-- Positive real scaling keeps all five oriented directions fixed. -/
theorem proj_goldenRoot (k : ℕ) (i : Fin 5) :
    proj (goldenRoot k i) = ((φ : ℂ) - 1) ^ k * (dir i * (1 - zeta)) := by
  induction k with
  | zero =>
    change proj (basis i - basis (i + 1)) = _
    rw [map_sub, proj_basis, proj_basis, dir_add_one]
    ring
  | succ k ih => rw [goldenRoot_succ, proj_goldenStep, ih, pow_succ']; ring

theorem norm_proj_goldenRoot (k : ℕ) (i : Fin 5) :
    ‖proj (goldenRoot k i)‖ = shortChord * (φ - 1) ^ k := by
  rw [proj_goldenRoot, norm_mul, norm_pow, norm_mul, norm_dir, one_mul,
    ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio), mul_comm]
  rfl

theorem norm_internal_goldenRoot (k : ℕ) (i : Fin 5) :
    ‖internal (goldenRoot k i)‖ = longChord * φ ^ k := by
  induction k with
  | zero =>
    change ‖internal (basis i - basis (i + 1))‖ = _
    rw [internal_sub, internal_basis, internal_basis, dir_add_one,
      show dir i ^ 2 - (zeta * dir i) ^ 2 = dir i ^ 2 * (1 - zeta ^ 2) by ring,
      norm_mul, norm_pow, norm_dir, one_pow, one_mul, pow_zero, mul_one]
    rfl
  | succ k ih => rw [goldenRoot_succ, norm_internal_goldenStep, ih, pow_succ]; ring

theorem goldenRoot_ne_zero (k : ℕ) (i : Fin 5) : goldenRoot k i ≠ 0 := by
  intro he
  have hp := norm_proj_goldenRoot k i
  rw [he, map_zero, norm_zero] at hp
  exact (mul_pos shortChord_pos (pow_pos (sub_pos.mpr Real.one_lt_goldenRatio) k)).ne hp

end TDCSG.Five.Label

end
