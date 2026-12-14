/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.OrbitDimension

/-!
# Examples at the actual first and overlap thresholds

The equal-order examples use the original strict orbit and seed threshold.
The mixed examples allow extra circle exclusions or independent radii.
-/

public section

open MeasureTheory Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.OrbitDimension

/-- At the first radius for order seven there are already many seeds
with infinite strict orbit, even after countably many circle exclusions. -/
theorem seven (c : ℕ → ℂ) (t : ℕ → ℝ) :
    let F := criticalRadius 7
    ENNReal.ofReal (1 / 14) ≤ μH[(1 / 2 : ℝ)]
      ({p | FixedLens.entry p < F ∧ seedThreshold 7 p = F ∧
        (strictOrbit 7 F p).Infinite ∧ Disjoint (orbit 7 7 F F p) (diskBoundary F)} \
          ⋃ i, sphere (c i) (t i)) := by
  intro F
  have h : Admissible 7 7 := by unfold Admissible; decide
  have hh := OrbitDimension.first h c t
  rw [Nat.lcm_self, firstRadius_eq_criticalRadius, exponent,
    show (7 : ℕ).totient / 2 - 1 = 2 by decide] at hh
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * 7 = 14 by norm_num, one_div] at hh ⊢
  refine hh.trans (measure_mono ?_)
  rintro z ⟨⟨⟨hz, -, hb, -, hi⟩, he⟩, hn⟩
  rw [openOrbit_eq] at hi
  exact ⟨⟨hz, he, hi, hb⟩, hn⟩

/-- A mixed-order first threshold in degree four. -/
theorem five_ten (c : ℕ → ℂ) (t : ℕ → ℝ) :
    ENNReal.ofReal (1 / 20) ≤ μH[1]
      (good 5 10 (firstRadius 5 10) \ ⋃ i, sphere (c i) (t i)) := by
  have h : Admissible 5 10 := by unfold Admissible; decide
  have hh := OrbitDimension.first h c t
  rw [show Nat.lcm 5 10 = 10 by decide, exponent,
    show (10 : ℕ).totient / 2 - 1 = 1 by decide] at hh
  norm_num at hh ⊢
  exact hh.trans (measure_mono (sdiff_subset_sdiff inter_subset_left Subset.rfl))

/-- The strict version also applies to different left and right radii. -/
theorem five_ten_open {r s : ℝ} {p : ℂ} (hi : (openOrbit 5 10 r s p).Infinite) :
    1 ≤ dimH (closure (openOrbit 5 10 r s p) ∩ (ball leftCenter r ∩ ball rightCenter s)) := by
  have hh := (exhausted_openOrbit 5 10 r s p).dimension (by decide) hi
  rw [show Nat.lcm 5 10 = 10 by decide, exponent,
    show (10 : ℕ).totient / 2 - 1 = 1 by decide] at hh
  simpa using hh

/-- The algebraic obstruction for the equal-order seed threshold. -/
theorem equal_maximum {n : ℕ} (h : Admissible n n)
    (ht : ¬ IsAlgebraic ℚ (overlapSuperRadius n n)) :
    let U := overlapSuperRadius n n
    ENNReal.ofReal (1 / (2 * (n : ℝ))) ≤ μH[exponent n]
      {p | FixedLens.entry p < U ∧ seedThreshold n p = U ∧ IsLocalMax (seedThreshold n) p ∧
        (strictOrbit n U p).Infinite ∧ Disjoint (orbit n n U U p) (diskBoundary U)} := by
  intro U
  have hh := maximum_of_transcendental h ht (fun _ : Empty ↦ 0) (fun _ ↦ 0)
  rw [Nat.lcm_self] at hh
  refine hh.trans (measure_mono ?_)
  rintro z ⟨⟨⟨hz, -, hb, -, hi⟩, he, hm⟩, -⟩
  rw [openOrbit_eq] at hi
  exact ⟨hz, he, hm, hi, hb⟩

end TDCSG.CriticalRadius.OrbitDimension

end
