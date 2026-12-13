/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five
public import TDCSG.Family.IsolatedOrbits
public import TDCSG.Family.SpinIntegral
public import TDCSG.Family.SpinSplitting

import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Kernel signs at the fivefold critical radius

The scaled square of the order-five critical radius is not integral. Every pure lift at
that radius therefore acts by fibrewise signs, although the critical chord has a finitely
isolated seed with an infinite orbit.
-/

@[expose] public section

open Complex Equiv Set
open scoped goldenRatio Real

namespace TDCSG.Family

open CriticalRadius

private theorem not_isIntegral_criticalRadius_five_sq :
    ¬ IsIntegral ℤ ((5 : ℂ) ^ 2 * (criticalRadius 5 : ℂ) ^ 2 / 4) := by
  let x := (5 : ℂ) ^ 2 * (criticalRadius 5 : ℂ) ^ 2 / 4
  intro hx
  have hr : (criticalRadius 5 : ℂ) ^ 2 = 3 + (φ : ℂ) := by
    exact_mod_cast (show criticalRadius 5 ^ 2 = 3 + φ from by
      rw [criticalRadius_five, Real.sq_sqrt]; linarith [Real.goldenRatio_pos])
  have hφ : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have he : (6875 / 4 : ℂ) = 175 * x - 4 * x ^ 2 := by
    dsimp only [x]
    rw [hr]
    linear_combination (625 / 4 : ℂ) * hφ
  have hI : IsIntegral ℤ (6875 / 4 : ℂ) := by
    rw [he]
    exact ((isIntegral_intCast (R := ℤ) (B := ℂ) 175).mul hx).sub
      ((isIntegral_intCast (R := ℤ) (B := ℂ) 4).mul (hx.pow 2))
  have hrat : (6875 / 4 : ℂ) ∈ Set.range Rat.cast := ⟨6875 / 4, by norm_num⟩
  obtain ⟨a, ha⟩ := hI.mem_range_ratCast_iff.1 hrat
  have heq : (a : ℚ) = 6875 / 4 := Rat.cast_injective (α := ℂ) (by simpa using ha)
  have hm : (a : ℚ) * 4 = 6875 := by linarith only [heq]
  have hmint : a * 4 = 6875 := by exact_mod_cast hm
  omega

private theorem criticalRadius_five_pos : 0 < criticalRadius 5 := by
  rw [criticalRadius_five]
  exact Real.sqrt_pos.2 (by linarith [Real.goldenRatio_pos])

/-- The fibre phase of every lift fixing the plane at the order-five critical radius
has square one. -/
theorem pure_spinLiftPhase_sq_eq_one_criticalRadius_five {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup 5 (criticalRadius 5)) (z : ℂ) :
    spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 = 1 := by
  by_contra hz
  exact not_isIntegral_criticalRadius_five_sq
    (isIntegral_radius_sq_of_pure_spinLiftPhase_sq_ne_one (by decide) criticalRadius_five_pos hG hz)

/-- At the order-five critical radius an infinite orbit has a finitely isolated seed, every
pure lift acts by signs, and the projection from the lifted group splits. -/
theorem finitelyIsolated_infinite_orbit_sign_kernel_and_splits_criticalRadius_five :
    (∃ p : ℂ, FinitelyIsolated 5 (criticalRadius 5) p ∧
      (orbit 5 5 (criticalRadius 5) (criticalRadius 5) p).Infinite) ∧
    (∀ G : Perm SpinBundle, ((1 : Perm ℂ), G) ∈ spinLiftGroup 5 (criticalRadius 5) →
      ∃ S : Set ℂ, G = signPerm S) ∧
    SpinLiftSplits 5 (r := criticalRadius 5) (by
      rw [criticalRadius_five]
      exact Real.sqrt_nonneg _) := by
  have hsign (G : Perm SpinBundle) (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup 5 (criticalRadius 5)) :
      ∃ S : Set ℂ, G = signPerm S :=
    exists_signPerm_of_pure_spinLift_of_phase_sq_eq_one (by decide) criticalRadius_five_pos hG
      (pure_spinLiftPhase_sq_eq_one_criticalRadius_five hG)
  exact ⟨⟨_, finitelyIsolated_and_infinite_orbit_criticalRadius_five⟩, hsign,
    spinLiftSplits_of_odd_of_sign_kernel (by decide) criticalRadius_five_pos (by decide) hsign⟩

end TDCSG.Family

end
