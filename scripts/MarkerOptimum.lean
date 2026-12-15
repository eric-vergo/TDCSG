/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.MarkerOptimum
import Mathlib.Tactic

/-! # Joint decoding tests with complex amplitudes, rank-one flags and signed modes -/

set_option autoImplicit false

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerOptimumCheck

open MarkerRate MarkerTilt MarkerOptimum PairedLoss.Examples

/-- The original fixed-encoder question with the decoder and its full domain explicit. -/
theorem original {Z : Type} [Fintype Z] [DecidableEq Z] (a : Bool → ℂ)
    (ha : ∑ r, a r * conj (a r) = 1) (z : Bool → Z → ℂ)
    (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    IsLeast {e | ∃ (D : Type) (_ : Fintype D) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ),
      (∑ i, (d i)ᴴ * d i = 1) ∧ e = infidelity lost kept a z encoder d}
      (9 / 100 * (1 - Real.sqrt (1 - 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap z ^ 2))) :=
  MarkerOptimum.isLeast a ha z hz

def fair (r : Bool) : ℂ := if r then Complex.I * amplitude else amplitude

theorem fair_unit : ∑ r, fair r * conj (fair r) = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_num [fair]
  rw [← Complex.ofReal_pow, amplitude_sq]
  norm_num

def phase (r : Bool) (_ : Unit) : ℂ := if r then Complex.I else 1

theorem phase_unit (r : Bool) : ∑ i, conj (phase r i) * phase r i = 1 := by
  cases r <;> norm_num [phase, Complex.conj_mul']

/-- Coincident rays at equal probabilities have zero bias, despite different vectors. -/
theorem tie : IsLeast (costs fair phase encoder) (9 / 100) := by
  have h := MarkerOptimum.isLeast fair fair_unit phase phase_unit
  norm_num [bias, overlap, phase, fair, amplitude_sq] at h
  exact h

/-- The same one-dimensional register with unequal priors costs 9/50 times the
smaller probability. A missing route permits zero error. -/
theorem rank_one :
    IsLeast (costs (fun r ↦ if r then 3 * Complex.I / 5 else 4 / 5) phase encoder)
      (81 / 1250) ∧
    IsLeast (costs (fun r ↦ if r then 0 else Complex.I) phase encoder) 0 := by
  have h := MarkerOptimum.isLeast (fun r ↦ if r then 3 * Complex.I / 5 else 4 / 5)
    (by simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_num) phase phase_unit
  have k := MarkerOptimum.isLeast (fun r ↦ if r then 0 else Complex.I)
    (by simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_num) phase phase_unit
  norm_num [bias, overlap, phase] at h k
  exact ⟨h, k⟩

/-- Arbitrary orthogonal rays may use a proper subspace of the marker register. -/
theorem orthogonal {Z : Type*} [Fintype Z] [DecidableEq Z] (a : Bool → ℂ)
    (ha : ∑ r, a r * conj (a r) = 1) (z : Bool → Z → ℂ)
    (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) (h : overlap z = 0) :
    IsLeast (costs a z encoder) 0 := by
  simpa [bias, h] using MarkerOptimum.isLeast a ha z hz

def marker (r i : Bool) : ℂ :=
  if r then (if i then 4 / 5 else 3 * Complex.I / 5) else if i then 0 else 1

theorem marker_unit (r : Bool) : ∑ i, conj (marker r i) * marker r i = 1 := by
  simp only [Complex.conj_mul']
  cases r <;> norm_num [marker]

/-- With inner product 3i/5 and a nonreal route amplitude, every joint decoder
costs at least 9/500 at fixed encoding. The one-mode family does better. -/
theorem complex_pair :
    IsLeast (costs fair marker encoder) (9 / 500) ∧
    IsLeast {e | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ e ∈ costs fair marker (singleMode u v)}
      (loss (1 / 10)) ∧
    loss (1 / 10) < 9 / 500 ∧ ∃ e ∈ errors fair marker, e < loss (1 / 10) := by
  have h := MarkerOptimum.isLeast fair fair_unit marker marker_unit
  have k := isLeast_single fair fair_unit marker marker_unit
  have m := improvement fair fair_unit marker marker_unit
    (by intro r; cases r <;> simp [fair, amplitude]) (by norm_num [overlap, marker])
  norm_num [bias, overlap, marker, fair, amplitude_sq] at h k m
  exact ⟨h, k, m.2⟩

/-- Both amplitude pairs are normalized. A decoder can correct negative
signs, beating the unadjusted marker-first formula on these signed inputs. -/
theorem signed_pair :
    let A := both (-1) 0 (-1) 0
    Aᴴ * A = 1 ∧
    IsLeast (costs fair marker A) (1 - rating (1 / 10) 1 0 1 0 / 100) ∧
      1 - rating (1 / 10) 1 0 1 0 / 100 < 1 - rating (1 / 10) (-1) 0 (-1) 0 / 100 := by
  refine ⟨both_isometry (by norm_num) (by norm_num), ?_, ?_⟩
  · have h := isLeast_both fair fair_unit marker marker_unit (-1) 0 (-1) 0
    norm_num [bias, overlap, marker, fair, amplitude_sq] at h
    exact h
  · norm_num [rating]
    nlinarith [show 0 < (Real.sqrt 2)⁻¹ by positivity]

#print axioms MarkerOptimum.aligned
#print axioms MarkerOptimum.bias_mem
#print axioms MarkerOptimum.bias_sq
#print axioms MarkerOptimum.bulk_gram
#print axioms MarkerOptimum.guess_lower
#print axioms MarkerOptimum.improvement
#print axioms MarkerOptimum.inner_coords
#print axioms MarkerOptimum.isLeast
#print axioms MarkerOptimum.isLeast_both
#print axioms MarkerOptimum.isLeast_single
#print axioms MarkerOptimum.joint_both_lower
#print axioms MarkerOptimum.joint_lower
#print axioms MarkerOptimum.joint_lower_of_traces
#print axioms MarkerOptimum.leading
#print axioms MarkerOptimum.neg_gram
#print axioms MarkerOptimum.optimal_ray
#print axioms MarkerOptimum.polarized
#print axioms MarkerOptimum.ray_advantage
#print axioms MarkerOptimum.rephase_gram
#print axioms MarkerOptimum.rephase_weights
#print axioms MarkerOptimum.shift_weights
#print axioms MarkerOptimum.signed_score
#print axioms MarkerOptimum.sym_gram
#print axioms MarkerOptimum.trace_bulk
#print axioms MarkerOptimum.traces_le
#print axioms MarkerOptimum.traces_sq
#print axioms original
#print axioms fair_unit
#print axioms phase_unit
#print axioms tie
#print axioms rank_one
#print axioms orthogonal
#print axioms marker_unit
#print axioms complex_pair
#print axioms signed_pair

end TDCSG.Physics.MarkerOptimumCheck
