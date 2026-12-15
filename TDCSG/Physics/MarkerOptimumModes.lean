/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerTilt
import Mathlib.Tactic

/-! # Orthogonal projections and sign correction on the two adjustable modes -/

@[expose] public noncomputable section

open Matrix hiding neg trace_neg
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate MarkerTilt RouteOverlap

/-- Projection onto the eight logical modes untouched by either tilt. -/
def bulk : Matrix (Fin 10) (Fin 10) ℂ := 1 - neg - sym

private theorem neg_adj : negᴴ = neg := by
  have h : (shift true)ᴴ = shift true := by
    rw [← Matrix.mul_one (shift true)ᴴ, ← shift_self true, ← Matrix.mul_assoc, shift_gram,
      Matrix.one_mul]
  simp [neg, h]

private theorem sym_adj : symᴴ = sym := by
  ext i j
  simp [sym, and_comm, apply_ite]

private theorem shift_sym : shift true * sym = sym := by
  have he (j k : Fin 10) : exchange true k = j ↔ k = exchange true j :=
    (by decide : ∀ x y, exchange true y = x ↔ y = exchange true x) j k
  have ht (j : Fin 10) : 8 ≤ (exchange true j).val ↔ 8 ≤ j.val :=
    (by decide : ∀ i, 8 ≤ (exchange true i).val ↔ 8 ≤ i.val) j
  ext i j
  simp only [shift, write_apply, Matrix.mul_apply, he, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq', sym, Matrix.of_apply, ht]

private theorem neg_sym : neg * sym = 0 := by
  simp [neg, Matrix.sub_mul, shift_sym]

private theorem sym_neg : sym * neg = 0 := by
  simpa only [conjTranspose_mul, neg_adj, sym_adj, conjTranspose_zero]
    using congrArg conjTranspose neg_sym

theorem neg_gram : negᴴ * neg = neg := by
  rw [neg_adj]
  simp only [neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, shift_self, smul_sub]
  module

theorem sym_gram : symᴴ * sym = sym := by
  rw [sym_adj]
  have hc : (Finset.univ.filter fun k : Fin 10 ↦ 8 ≤ k.val).card = 2 := by decide
  ext i j
  have h (k : Fin 10) : sym i k * sym k j =
      if 8 ≤ k.val then sym i j / 2 else 0 := by
    by_cases hi : 8 ≤ i.val <;> by_cases hj : 8 ≤ j.val <;> by_cases hk : 8 ≤ k.val <;>
      norm_num [sym, hi, hj, hk]
  rw [Matrix.mul_apply]
  simp only [h, ← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
  norm_num
  ring

/-- Operator with three eigenvalues on the eight unaffected modes and the two tail modes. -/
def modes (d b u : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  d • 1 + (u - d) • neg + (b - d) • sym

private theorem modes_mul (d b u e c v : ℂ) :
    modes d b u * modes e c v = modes (d * e) (b * c) (u * v) := by
  have hn := neg_gram
  have hs := sym_gram
  rw [neg_adj] at hn
  rw [sym_adj] at hs
  simp only [modes, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hn, hs, neg_sym, sym_neg, smul_zero]
  module

private theorem modes_adj (d b u : ℂ) :
    (modes d b u)ᴴ = modes (conj d) (conj b) (conj u) := by
  simp [modes, neg_adj, sym_adj]

private theorem modes_shift (t : Bool) : shift t = modes 1 1 (if t then -1 else 1) := by
  cases t
  · simp [modes, shift_false]
  · simp only [modes, ite_true, neg, smul_sub]
    module

theorem bulk_gram : bulkᴴ * bulk = bulk := by
  have h : bulk = modes 1 0 0 := by simp [bulk, modes, sub_eq_add_neg]
  rw [h, modes_adj, modes_mul]
  norm_num

theorem trace_bulk : bulk.trace = 8 := by
  norm_num [bulk, trace_sub, trace_one, trace_neg, trace_sym]

/-- The route acts by a sign on just the antisymmetric mode. -/
theorem shift_weights (r : Bool) (u b : ℝ) :
    shift r * weights u b = amplitude • bulk + (b : ℂ) • sym +
      (if r then -(u : ℂ) else (u : ℂ)) • neg := by
  change shift r * modes amplitude b u = _
  rw [modes_shift, modes_mul]
  cases r <;> simp only [modes, bulk, smul_sub, ite_true, ite_false, Bool.false_eq_true] <;>
    module

/-- A unit real phase, choosing the positive sign at zero. -/
def modeSign (r : ℝ) : ℂ := if r < 0 then -1 else 1

/-- A unitary on the logical space restoring the signs of both real amplitudes. -/
def rephase (u b : ℝ) : Matrix (Fin 10) (Fin 10) ℂ := modes 1 (modeSign b) (modeSign u)

theorem rephase_gram (u b : ℝ) : (rephase u b)ᴴ * rephase u b = 1 := by
  have h (r : ℝ) : conj (modeSign r) * modeSign r = 1 := by unfold modeSign; split <;> simp
  rw [rephase, modes_adj, modes_mul, h, h]
  simp [modes]

theorem rephase_weights (r : Bool) (u b : ℝ) :
    rephase u b * (shift r * weights u b) = shift r * weights |u| |b| := by
  have h (s : ℝ) : modeSign s * (s : ℂ) = ↑|s| := by
    by_cases hs : s < 0
    · simp [modeSign, hs, abs_of_neg hs]
    · simp [modeSign, hs, abs_of_nonneg (le_of_not_gt hs)]
  change rephase u b * (shift r * modes amplitude b u) = shift r * modes amplitude ↑|b| ↑|u|
  rw [rephase, modes_shift, modes_mul, modes_mul, modes_mul]
  cases r <;> simp [h]

end TDCSG.Physics.MarkerOptimum
