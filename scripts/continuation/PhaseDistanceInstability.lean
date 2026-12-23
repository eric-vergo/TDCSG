/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.PhaseDistanceInstability

/-!
# Downstream checks for instability at the base-512 degree cap
-/

open Polynomial
open TDCSG.Continuation.Mahler.Poles.Stride.Phase
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.PhaseDistance

namespace PhaseDistanceInstabilityChecks

/-- At a fixed ten-position mask, normalized inputs have readings as small as prescribed,
and every such input still has at least one nonzero reading there. -/
theorem nonzero_near_collision :
    ∃ S ⊆ times, S.card = 10 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p : E[X], Valid 8 p ∧
        (∃ k : Fin 9, ‖algebraMap E ℂ (p.coeff k.val)‖ = 1) ∧
        (∀ t ∈ S, ‖sample 512 (mapped p) (t : ℤ)‖ < ε) ∧
        (∃ t ∈ S, sample 512 (mapped p) (t : ℤ) ≠ 0) := by
  obtain ⟨S, hS, hcard, _, _, hinj, k, _, h⟩ := exact_recovery_without_stability
  refine ⟨S, hS, hcard, fun ε hε ↦ ?_⟩
  obtain ⟨p, hp, hpk, hsmall⟩ := h ε hε
  refine ⟨p, hp, ⟨k, by simp [hpk]⟩, hsmall, ?_⟩
  by_contra! hz
  have h0 : Valid 8 (0 : E[X]) := by simp [Valid]
  have he : p = 0 := hinj hp h0 (fun t ht ↦ by simpa [sample] using hz t ht)
  simp [he] at hpk

#print axioms denseRange_coefficient_field
#print axioms exact_recovery_without_stability
#print axioms nonzero_near_collision

end PhaseDistanceInstabilityChecks
