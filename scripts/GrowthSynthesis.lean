/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Detecting the arithmetic class at minimum width -/

open TDCSG TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth

namespace GrowthSynthesisChecks

/-- The same real seed distinguishes two half turns from a mixed pair. -/
theorem zero :
    Bound 2 2 {0} Carries 0 ∧ ¬Bound 2 3 {0} Tight 1 ∧ Bound 2 3 Set.univ Carries 2 := by
  rw [fixed_iff (by decide) (by decide), tight_iff (by decide) (by decide),
    fixed_iff (by decide) (by decide), uniform_iff (by decide) (by decide)]
  simp only [Complex.zero_im]
  decide

/-- There is a single uniform linear bound, but no fixed bound even at one
nonreal seed. The displayed witness uses a minimum number of sites. -/
theorem nonreal :
    Bound 2 2 Set.univ Carries 1 ∧ ¬Bound 2 2 {Complex.I} Tight 0 ∧
    Fits (orbit 2 2 37 37 Complex.I) 4 2 ∧ ¬Fits (orbit 2 2 37 37 Complex.I) 3 2 := by
  refine ⟨(uniform_iff (by decide) (by decide)).mpr (by decide), ?_,
    half (k := 2) (z := Complex.I) (r := 37) (by simp) (by norm_num) (by decide),
    fun h ↦ (by decide : ¬2 * 2 ≤ 3)
      (h.width (by decide))⟩
  rw [tight_iff (by decide) (by decide), fixed_iff (by decide) (by decide)]
  simp

/-- At the seed-free infimum the strict comparison still matters. -/
theorem boundary :
    (¬∃ z, Tight (orbit 2 2 14 14 z) 2) ∧ ∃ z, Tight (orbit 2 2 15 15 z) 2 := by
  unfold Tight
  rw [GrowthHalf.fits_iff (by decide), GrowthHalf.fits_iff (by decide)]
  norm_num

/-- The quadratic examples persist away from zero with the same width. -/
theorem shifted :
    Fits (orbit 4 2 149 149 Complex.I) 8 4 ∧ ¬Fits (orbit 4 2 149 149 Complex.I) 7 4 := by
  refine ⟨square (N := 2) (by decide) (by decide) (by decide) (by norm_num) (by decide),
    fun h ↦ (by decide : ¬2 * 4 ≤ 7) (h.width (by decide))⟩

/-- Each order separately is crystallographic. Their least common multiple is not. -/
theorem mixed (z : ℂ) (d : ℕ) :
    Bound 3 3 {z} Carries 2 ∧ Bound 4 4 {z} Carries 2 ∧ ¬Bound 3 4 {z} Tight d := by
  rw [fixed_iff (by decide) (by decide), fixed_iff (by decide) (by decide),
    tight_iff (by decide) (by decide), fixed_iff (by decide) (by decide)]
  exact ⟨by simp, by simp, fun h ↦ (by decide : Nat.lcm 3 4 ∉
    ({1, 2, 3, 4, 6} : Finset ℕ)) h.1⟩

/-- One radius for both orientations, chosen before the dimension. -/
theorem either_side (z : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ k : ℕ, 2 ≤ k →
      Tight (orbit 2 5 r r z) k ∧ Tight (orbit 5 2 r r z) k := by
  obtain ⟨a, ha, h⟩ := eventually_infinite (m := 2) (n := 5) (by decide) (by decide) (by decide) z
  obtain ⟨b, _, h'⟩ := eventually_infinite (m := 5) (n := 2) (by decide) (by decide) (by decide) z
  refine ⟨max a b, lt_max_of_lt_left ha, fun r hr k hk ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hr
  exact ⟨(fits_iff (h r h₁) hk).mpr le_rfl, (fits_iff (h' r h₂) hk).mpr le_rfl⟩

end GrowthSynthesisChecks

#print axioms grid
#print axioms square
#print axioms half
#print axioms real
#print axioms eventually_infinite
#print axioms Bound.tight
#print axioms bound_iff
#print axioms tight_iff
#print axioms fixed_iff
#print axioms uniform_iff
#print axioms GrowthSynthesisChecks.zero
#print axioms GrowthSynthesisChecks.nonreal
#print axioms GrowthSynthesisChecks.boundary
#print axioms GrowthSynthesisChecks.shifted
#print axioms GrowthSynthesisChecks.mixed
#print axioms GrowthSynthesisChecks.either_side
