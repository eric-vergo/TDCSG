/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.MarkerTilt
import Mathlib.Tactic

/-! # Reflected rows, endpoint guesses and a complex marker pair -/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerTiltCheck

open MarkerRate MarkerTilt PairedLoss.Examples LossCirculation

/-- A middle-cell row has the opposite erased bit. The wrong-sector certificate
depends on the last two logical columns. -/
theorem middle_crosses :
    (lossBranch (lost true) (kept true) true * sector false) 17 0 = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (9 : Fin 27)]
  · have hk : kept true 9 = 17 := by decide
    have ht : lost true 9 = true := by decide
    have hf : lost false 9 = false := by decide
    have ho : owner 9 = some 0 := by decide
    have hq : quarters 9 = 2 := by decide
    norm_num [lossBranch, sector, hk, ht, hf, ho, hq]
  · intro x _ hx
    have h := (by decide : ∀ i : Fin 27, kept true i = 17 → i = 9) x
    simp [lossBranch, show kept true x ≠ 17 from hx ∘ h]
  · simp

def fair (_ : Bool) : ℂ := amplitude

theorem fair_normalized : ∑ r, fair r * conj (fair r) = 1 := by
  rw [Fintype.sum_bool, fair, fair, mul_comm, amplitude_gram]
  norm_num

def basis (r i : Bool) : ℂ := if r = i then 1 else 0

theorem basis_unit (r : Bool) : ∑ i, conj (basis r i) * basis r i = 1 := by
  cases r <;> simp [basis]

theorem endpoint_guesses (t : Bool) :
    guessError fair basis (ray (basis false)) (guess t) = if t then 1 else 0 := by
  cases t <;> norm_num [guessError, fair, amplitude_sq, miss, prob, ray, guess, basis]

/-- Both an always correct guess and an always wrong guess give zero error
when the antisymmetric weight is optimized for that test. -/
theorem endpoint_codes (t : Bool) :
    let q := guessError fair basis (ray (basis false)) (guess t)
    (singleMode (preferred q) ((1 - 2 * q) * preferred q))ᴴ *
      singleMode (preferred q) ((1 - 2 * q) * preferred q) = 1 ∧
    infidelity lost kept fair basis (singleMode (preferred q) ((1 - 2 * q) * preferred q))
      (guessDecoder (ray (basis false)) (guess t)) = 0 := by
  intro q
  refine ⟨singleMode_isometry (preferred_normalized q), ?_⟩
  rw [singleMode_infidelity (ray_frame _ (basis_unit false)) _ fair fair_normalized basis basis_unit,
    endpoint_guesses]
  cases t <;> norm_num [loss]

/-- The two markers have purely imaginary inner product. -/
def marker (r i : Bool) : ℂ :=
  if r then (if i then 4 / 5 else 3 * Complex.I / 5) else if i then 0 else 1

theorem marker_unit (r : Bool) : ∑ i, conj (marker r i) * marker r i = 1 := by
  cases r
  · simp [marker]
  · norm_num [marker, map_ofNat]
    linear_combination (-9 / 25 : ℂ) * Complex.I_sq

/-- A rotated ray for the complex marker pair. -/
def rotated (i : Bool) : ℂ :=
  if i then (-1 + 3 * Complex.I) / 10 else (9 + 3 * Complex.I) / 10

theorem rotated_unit : ∑ i, conj (rotated i) * rotated i = 1 := by
  norm_num [rotated, map_ofNat]
  linear_combination (-9 / 50 : ℂ) * Complex.I_sq

theorem rotated_error : guessError fair marker (ray rotated) (guess false) = 1 / 10 := by
  have hx (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hf : miss (ray rotated) (guess false) marker false = 1 / 10 := by
    rw [miss_hit rotated rotated_unit false marker marker_unit, prob, hx]
    norm_num [rotated, marker, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have ht : miss (ray rotated) (guess false) marker (!false) = 1 / 10 := by
    rw [miss_other rotated false marker, prob, hx]
    norm_num [rotated, marker, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  norm_num [guessError, fair, amplitude_sq, hf, show miss (ray rotated) (guess false) marker true =
    1 / 10 from ht]

/-- The antisymmetric mode yields a strict gain over the original encoder
on the same explicit test, with an exact attained error. -/
theorem complex_gain :
    9 / 50 * (1 - Real.sqrt (41 / 50)) ∈ errors fair marker ∧
    9 / 50 * (1 - Real.sqrt (41 / 50)) < (9 / 500 : ℝ) := by
  have h := loss_mem (ray_frame rotated rotated_unit) (guess false)
    fair fair_normalized marker marker_unit
  have he : loss (1 / 10) < 9 / 50 * (1 / 10) := loss_lt _ (by norm_num)
  rw [rotated_error] at h
  norm_num [loss] at h he ⊢
  exact ⟨h, he⟩

/-- Varying the symmetric mode as well beats that exact error. -/
theorem complex_both :
    let q := guessError fair marker (ray rotated) (guess false)
    ∃ b c : ℝ, (both (preferred q) ((1 - 2 * q) * preferred q) b c)ᴴ *
        both (preferred q) ((1 - 2 * q) * preferred q) b c = 1 ∧
      infidelity lost kept fair marker (both (preferred q) ((1 - 2 * q) * preferred q) b c)
        (guessDecoder (ray rotated) (guess false)) < loss q := by
  have h0 : 0 < guessError fair marker (ray rotated) (guess false) := by
    rw [rotated_error]
    norm_num
  have h1 : guessError fair marker (ray rotated) (guess false) < 1 := by
    rw [rotated_error]
    norm_num
  exact both_improve (ray_frame rotated rotated_unit) (guess false)
    fair fair_normalized marker marker_unit h0 h1

#print axioms MarkerTilt.trace_neg
#print axioms trace_sym
#print axioms tail_lost_agree
#print axioms wrong_sector_neg
#print axioms wrong_sector_sym
#print axioms both_isometry
#print axioms both_balanced
#print axioms packed_both
#print axioms correct_both
#print axioms both_infidelity
#print axioms preferred_normalized
#print axioms singleMode_infidelity
#print axioms singleMode_improves
#print axioms singleMode_optimal
#print axioms loss_lt
#print axioms symmetric_gain
#print axioms both_improve
#print axioms loss_mem
#print axioms MarkerTilt.upper_mem
#print axioms middle_crosses
#print axioms endpoint_guesses
#print axioms endpoint_codes
#print axioms rotated_error
#print axioms complex_gain
#print axioms complex_both

end TDCSG.Physics.MarkerTiltCheck
