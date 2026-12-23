/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.OpeningSynthesis
import TDCSG.Walls.PinGerm
import TDCSG.Walls.ThreeEdgesTable
import TDCSG.Physics.FixedEdge
import TDCSG.Physics.AnonymousGraph
import TDCSG.Physics.QutritGap
import TDCSG.Physics.SharedClockSpin
import TDCSG.Physics.SingleSwapExamples
import TDCSG.Smoothing.DriftBands
import TDCSG.Smoothing.RegisteredPeriod

/-! # Downstream tests for the opening synthesis -/

namespace OpeningChecks

open TDCSG TDCSG.CriticalRadius TDCSG.Walls.PinGerm TDCSG.Walls.DeletedPulse TDCSG.Five
open TDCSG.Continuation.OpeningSynthesis TDCSG.Continuation.ThermalCover
open TDCSG.Smoothing TDCSG.Smoothing.DriftBands
open TDCSG.Physics TDCSG.Physics.TorsionGraph TDCSG.Physics.TorsionSigned
open TDCSG.Physics.Tetrahedron TDCSG.Physics.Tetrahedron.Colour TDCSG.Physics.FixedEdge
open TDCSG.Physics.DoublingTensor TDCSG.Physics.SharedClock TDCSG.Physics.HingeSpin
open Matrix TDCSG.Physics.SurplusMemory TDCSG.Physics.SurplusMemory.JointTail
open scoped Matrix ComplexOrder ComplexConjugate

example (h : ℂ) (hh : ‖h‖ ≤ 1 / 1000) :
    (strictOrbit 5 ‖v + h‖ (y + h)).ncard = 40 ∧ (orbit 5 5 ‖v + h‖ ‖v + h‖ (y + h)).Infinite ∧
    (∀ r : ℝ, (orbit 5 5 r r (y + h)).Infinite ↔ y + h ∈ orbit 5 5 r r (zeta ^ 4 * h)) :=
  ⟨strictOrbit_ncard hh, (TDCSG.Walls.PinGerm.infinite_orbit_iff hh _).mpr le_rfl, fun r ↦
    (TDCSG.Walls.PinGerm.infinite_orbit_iff hh r).trans (mem_orbit_iff hh r).symm⟩

-- Distinct levels can certify the same high-cost golden openings.
example (B : ℝ) : GoldenTwoRims 5 5 B ∧ GoldenTwoRims 5 25 B ∧ ¬ GoldenTwoRims 3 4 B := by
  rw [goldenTwoRims_iff (by decide) (by decide), goldenTwoRims_iff (by decide) (by decide),
    goldenTwoRims_iff (by decide) (by decide)]
  decide

example (ψ : DirichletCharacter ℂ 25)
    (h : (kernel (1 : DirichletCharacter ℂ 5) (2 / 3)).re = (kernel ψ (2 / 3)).re) (B : ℝ) :
    GoldenTwoRims 5 5 B ↔ ψ 5 = 0 := by
  let : NeZero (Nat.lcm 5 5) := ⟨by decide⟩
  exact goldenTwoRims_iff_zero (by decide) (by decide) B 1 ψ (r := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num; exact h)

example (p : Equiv.Perm (Fin 6)) :
    ∃ w, ∀ i, (SpinMask.eval 4 3 2 w).1 (register43.site i) = register43.site (p i) := by
  let : NeZero (Nat.lcm 4 3) := ⟨by decide⟩
  apply (position_iff register43 (by decide) (by decide) p 1 (1 : DirichletCharacter ℂ 12)
    (r := 1 / 3) (by norm_num) (by norm_num) rfl).mpr
  left
  exact MulChar.apply_eq_zero_iff.mpr (by decide)

example (w : SpinMask.Word) (i : Fin 6) :
    ∃ u, ∀ j v, (SpinMask.eval 4 3 2 u).2 (register43.site j, v) =
      (SpinMask.eval 4 3 2 w).2 (register43.site j, if j ∈ ({i} : Finset _) then -v else v) := by
  let : NeZero (Nat.gcd 4 3) := ⟨by decide⟩
  apply (mask_iff register43 w {i} 1 (1 : DirichletCharacter ℂ 1)
    (r := 1 / 3) (by norm_num) (by norm_num) rfl).mpr
  exact Or.inl (MulChar.apply_ne_zero_iff.mpr (by decide))

example (S : Finset (Fin 6)) (hS : S.card = 4) :
    ∃ w, w.length = 10 ∧ RelativeSpin w ten S :=
  ((relativeSpin_optimal S).mpr (by rw [hS]; decide)).1

/-- The two one-loss decisions at budget three coincide at every positive
duration precisely on one half-open interval. -/
theorem eight_iff (δ : ℝ) (hδ : |δ| ≤ 1 / 10) :
    (∀ L, 0 < L → (Identifies 8 3 L ↔ ¬ DetunedLoss.lost δ L 3)) ↔
      -8 / 225 < δ ∧ δ ≤ -24 / 875 := by
  have eq (L : ℕ) (hL : 0 < L) :
      (Identifies 8 3 L ↔ ¬ DetunedLoss.lost δ L 3) ↔ (38 ≤ L ↔ threshold δ ≤ L) := by
    rw [eight_threshold_iff, classification hδ hL, not_lt]
    rfl
  constructor
  · intro h
    have a := (eq 37 (by decide)).mp (h 37 (by decide))
    have b := (eq 38 (by decide)).mp (h 38 (by decide))
    have he : threshold δ = 38 := by omega
    unfold threshold at he
    split_ifs at he <;> norm_num at he
    exact ⟨lt_of_not_ge ‹¬ δ ≤ -8 / 225›, ‹δ ≤ -24 / 875›⟩
  rintro ⟨a, b⟩ L hL
  apply (eq L hL).mpr
  have h₁ : ¬ δ ≤ -24 / 275 := by linarith only [a]
  have h₂ : ¬ δ ≤ -24 / 475 := by linarith only [a]
  rw [threshold, ite_eq_right h₁, ite_eq_right h₂,
    ite_eq_right (not_le.mpr a), ite_eq_left b]

/-- At 40 ticks the calibrated pair is always separated, whereas the
hard bank through nine still admits a common corrupted record. -/
theorem nine (δ : ℝ) (hδ : |δ| ≤ 1 / 10) :
    ¬ Identifies 9 3 40 ∧ ¬ DetunedLoss.lost δ 40 3 := by
  rw [nine_small_iff (by decide), classification hδ (by decide), not_lt]
  refine ⟨by decide, ?_⟩
  unfold threshold
  split_ifs <;> decide

example (w : Colour → ℚ) (hp : triple w ≠ 0) (hz : total w = 0) :
    gap wiring Unit w = 0 ∧ ∀ j : Edge 2, gap (double wiring j) Unit w ≠ 0 :=
  ⟨by rw [gap_eq, hz, mul_zero], fun j ↦ (any_edge Unit w j hz).mpr hp⟩

example (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hne : ∀ r, a r ≠ 0) :
    10 ∈ SingleSwap.recoverableDimensions SingleSwap.kept a ∧
    10 ∉ SingleSwap.recoverableDimensions PairedLoss.Examples.kept a := by
  obtain ⟨hu, hv⟩ := SingleSwap.sharp_dimensions a ha hne
  exact ⟨hu.1, fun h ↦ (by decide : ¬ 10 ≤ 9) (hv.2 h)⟩

example (V : Matrix (Bool × Bool × Bool) (Fin 3) ℂ) (σ τ : Matrix Bool Bool ℂ)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hV : Vᴴ * V = 1) (hs : σ.trace = 1)
    (ht : τ.trace = 1) : 81 / 200 < err V hσ ∨ 81 / 200 < err (other V) hτ := by
  have h := qutrit_gap hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht
  by_contra! e
  linarith [e.1, e.2]

#print axioms primeFactors_eq
#print axioms principal_eq_iff
#print axioms level_invariant_iff
#print axioms goldenTwoRims_iff
#print axioms goldenTwoRims_iff_zero
#print axioms position_iff
#print axioms mask_iff
#print axioms five_twentyFive
#print axioms eight_iff
#print axioms nine
#print axioms strictOrbit_ncard
#print axioms TDCSG.Walls.PinGerm.infinite_orbit_iff
#print axioms clean_all_iff
#print axioms AnonymousGraph.polynomial_iff
#print axioms AnonymousGraph.transcript_eq
#print axioms FixedEdge.double_eq
#print axioms qutrit_root
#print axioms SingleSwap.sharp_dimensions
#print axioms relativeSpin_optimal
#print axioms full_iff
#print axioms RegisteredPeriod.matched_perm
#print axioms TDCSG.Continuation.RealThermal.Half.FullTrace.rational_series_eq_iff

end OpeningChecks
