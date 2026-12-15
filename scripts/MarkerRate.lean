/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.MarkerRate
import Mathlib.Tactic

/-! # Checks on the reflected 27 rows and a complex two-marker experiment -/

set_option autoImplicit false

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRateCheck

open MarkerRate PairedLoss.Examples

/-- A single representative suffices for the reflected last pair.
The unswapped control fails this test. -/
theorem last_pair :
    (PairedLoss.oneSide lost true).card = 8 ∧ (PairedLoss.otherRows lost true).card = 9 ∧
    (∀ x, lost false x = true → lost true x = true → x = 25 ∨ reflect x = 25) ∧
    ¬ (∀ x, lost false x = true → lost true x = true → x = 25 ∨ SingleSwap.unswap x = 25) := by
  decide

def fair (_ : Bool) : ℂ := amplitude

theorem fair_normalized : ∑ r, fair r * conj (fair r) = 1 := by
  rw [Fintype.sum_bool, fair, fair, mul_comm, amplitude_gram]
  norm_num

/-- The upper construction works on arbitrary orthogonal rays, including
unused flag coordinates. For coincident flags the infimum is positive. -/
theorem endpoints {Z : Type*} [Fintype Z] [DecidableEq Z]
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    (overlap v = 0 → 0 ∈ errors fair v) ∧
    (v false = v true → 1 / 28800 ≤ sInf (errors fair v)) := by
  constructor
  · intro h
    simpa [h] using upper_mem fair fair_normalized v hv
  · intro h
    have hh : overlap v = 1 := by rw [overlap, h, hv, norm_one]
    have lo := (bounds fair fair_normalized v hv).1
    norm_num [hh, pMin, fair, amplitude_sq] at lo ⊢
    exact lo

/-- If one route is absent, even a common flag allows zero error. -/
theorem absent (v : Bool → Bool → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    0 ∈ errors (fun r ↦ if r then 1 else 0) v := by
  simpa [pMin] using upper_mem (fun r ↦ if r then 1 else 0) (by simp) v hv

/-- The original pair of bounds, for arbitrary finite marker registers. -/
theorem comparison {Z : Type*} [Fintype Z] [DecidableEq Z]
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    pMin a * overlap v ^ 2 / 64000 ≤ sInf (errors a v) ∧
      sInf (errors a v) ≤ pMin a * overlap v ^ 2 := by
  obtain ⟨lo, hi⟩ := bounds a ha v hv
  have hp := mul_nonneg (pMin_nonneg a) (sq_nonneg (overlap v))
  constructor
  · linarith only [lo, hp]
  · linarith only [hi, hp]

/-- The marker inner product is purely imaginary. -/
def marker (r z : Bool) : ℂ :=
  if r then (if z then 4 / 5 else 3 * Complex.I / 5) else if z then 0 else 1

theorem marker_unit (r : Bool) : ∑ z, conj (marker r z) * marker r z = 1 := by
  cases r
  · simp [marker]
  · norm_num [marker, map_ofNat]
    linear_combination (-9 / 25 : ℂ) * Complex.I_sq

theorem complex_bounds :
    1 / 80000 ≤ sInf (errors fair marker) ∧ 81 / 2500 ∈ errors fair marker := by
  have hh : overlap marker = 3 / 5 := by norm_num [overlap, marker, norm_div, norm_mul]
  have lo := (bounds fair fair_normalized marker marker_unit).1
  have hi := upper_mem fair fair_normalized marker marker_unit
  norm_num [pMin, fair, amplitude_sq, hh] at lo hi ⊢
  exact ⟨lo, hi⟩

/-- A rotated flag test, with a phase chosen to give rational entries. -/
def rotated (z : Bool) : ℂ :=
  if z then (-1 + 3 * Complex.I) / 10 else (9 + 3 * Complex.I) / 10

theorem rotated_unit : ∑ z, conj (rotated z) * rotated z = 1 := by
  norm_num [rotated, map_ofNat]
  linear_combination (-9 / 50 : ℂ) * Complex.I_sq

theorem rotated_miss (r : Bool) : miss (ray rotated) (guess false) marker r = 1 / 10 := by
  have hx (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  cases r
  · rw [miss_hit rotated rotated_unit false marker marker_unit, prob, hx]
    norm_num [rotated, marker, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · change miss (ray rotated) (guess false) marker (!false) = _
    rw [miss_other rotated false marker, prob, hx]
    norm_num [rotated, marker, Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- Guessing with the rotated ray gives a strictly smaller error than
projecting onto either original marker. -/
theorem rotated_gain : 9 / 500 ∈ errors fair marker ∧ (9 / 500 : ℝ) < 81 / 2500 := by
  have hw := ray_frame rotated rotated_unit
  refine ⟨⟨encoder, encoder_isometry, _, inferInstance, _, guess_complete hw (guess false), ?_⟩,
    by norm_num⟩
  rw [guess_infidelity hw _ fair fair_normalized marker marker_unit]
  norm_num [rotated_miss, fair, amplitude_sq]

/-- Sign test for the fixed code. Its existence on the nondegenerate
two-marker span and the converse for joint decoders are follow-up targets. -/
def SignTest {Z : Type*} [Fintype Z] [DecidableEq Z]
    (a : Bool → ℂ) (v : Bool → Z → ℂ) (t : ℝ) (J : Matrix Z Z ℂ) : Prop :=
  Jᴴ = J ∧ J * J = 1 ∧
    (t : ℂ) • (J *ᵥ v false) = v false -
      (2 * (‖a true‖ : ℂ) ^ 2 * ∑ z, conj (v true z) * v false z) • v true ∧
    (t : ℂ) • (J *ᵥ v true) =
      (2 * (‖a false‖ : ℂ) ^ 2 * ∑ z, conj (v false z) * v true z) • v false - v true

/-- The tilted measurement is the positive eigenspace test of this reflection. -/
def signMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ 2 * rotated i * conj (rotated j) - if i = j then 1 else 0

theorem rotated_sign : SignTest fair marker (4 / 5) signMatrix := by
  have hw : (‖amplitude‖ : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, amplitude_sq]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    cases i <;> cases j <;> simp [signMatrix, mul_assoc, mul_comm]
  · ext i j
    cases i <;> cases j <;>
      norm_num [signMatrix, rotated, Matrix.mul_apply, Matrix.one_apply, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq, pow_succ] <;> ring
  · funext i
    cases i <;> norm_num [signMatrix, fair, hw, marker, rotated, mulVec, dotProduct, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq, pow_succ]
  · funext i
    cases i <;> norm_num [signMatrix, fair, hw, marker, rotated, mulVec, dotProduct, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq, pow_succ]
    ring

/-- Staged fixed-encoder test. The code is explicit and the decoder can
operate jointly on the marker and packed row with any finite branch set. -/
def FixedOptimum {Z : Type} [Fintype Z] [DecidableEq Z] (a : Bool → ℂ) (v : Bool → Z → ℂ) :
    Prop :=
  IsLeast {e | ∃ (D : Type) (_ : Fintype D) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ),
    (∑ i, (d i)ᴴ * d i = 1) ∧ e = infidelity lost kept a v encoder d}
    (9 / 100 * (1 - Real.sqrt (1 - 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap v ^ 2)))

#print axioms signed_obstruction
#print axioms centered_gram_le
#print axioms blocks_gram
#print axioms signed_bound
#print axioms infidelity_eq
#print axioms seen_mass
#print axioms lower_of_signed_rank
#print axioms lower
#print axioms encoder_isometry
#print axioms packed
#print axioms correct_complete
#print axioms correct_blocks
#print axioms score
#print axioms guess_complete
#print axioms guess_infidelity
#print axioms upper
#print axioms bounds
#print axioms zero_iff
#print axioms last_pair
#print axioms endpoints
#print axioms absent
#print axioms comparison
#print axioms complex_bounds
#print axioms rotated_gain
#print axioms rotated_sign

end TDCSG.Physics.MarkerRateCheck
