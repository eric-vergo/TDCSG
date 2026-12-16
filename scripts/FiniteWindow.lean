/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Public probes of the one-sided finite frame thresholds -/

set_option autoImplicit false

open Filter Metric Set TDCSG.Supercritical
open scoped Real goldenRatio Topology

namespace TDCSG.CriticalRadius.FiniteWindow.Checks

/-- At radius zero the identity and an active left turn give the same point. -/
theorem collision :
    ∃ f ∈ frames 2 7 (closedBall leftCenter 0), f ≠ (1, 0) ∧
      f.1 * leftCenter + f.2 = leftCenter := by
  have hp : Path 2 7 (closedBall leftCenter 0) 0 (1, 0) := .one
  refine ⟨_, ⟨1, hp.step (Or.inl ⟨rfl, rfl⟩) (Or.inr (by simp))⟩, ?_, ?_⟩
  · intro he
    apply (isPrimitiveRoot_factor (by decide : 2 ≠ 0)).ne_one (by decide)
    simpa using congrArg Prod.fst he
  · dsimp
    ring

/-- The 153763rd frame certifies a closed window strictly beyond the second chord. -/
theorem seven_window :
    let E := threshold 2 7 153748
    2 * Real.sin (2 * π / 7) < E ∧ E < limit 2 7 ∧ IsAlgebraic ℚ E ∧
      (E : ℂ) ^ 2 ∈ cyclotomicField 14 ∧ (∀ h ≤ E, ∀ r, Finite (GG 2 7 h r)) ∧
      ∀ h < E, ∀ r x, (orbit 2 7 h r x).encard ≤ 153762 := by
  have hd : Admissible 7 7 := admissible_of_seven_le le_rfl le_rfl
  have he : endpoint 7 = threshold 2 7 153748 := by
    unfold endpoint
    congr 1
  dsimp only
  rw [← he]
  refine ⟨by simpa using second_chord_lt_endpoint hd, endpoint_lt_limit hd,
    isAlgebraic_endpoint hd, ?_, fun _ hh ↦ finite_window hd hh, ?_⟩
  · rw [he, ← show Nat.lcm 2 7 = 14 by decide]
    exact threshold_sq_mem (half_orders hd) _
  · intro h hh r x
    have hu := encard_orbit_le_of_lt_endpoint hd hh r x
    rw [show Nat.lcm 2 7 * (7 * (1 + 32 * 7 ^ 2)) = 153762 by decide] at hu
    simpa using hu

/-- There is an infinite orbit at the limit, even though no finite stage attains it. -/
theorem seven_limit :
    let H := limit 2 7
    IsLeast {h | ∃ r x, (orbit 2 7 h r x).Infinite} H ∧
      (∃ x, (orbit 2 7 H (H + 2) x).Infinite) ∧
      (∃ y, (sites 2 7 (ball y H) y).Infinite) ∧
      Tendsto (threshold 2 7) atTop (𝓝 H) ∧ ∀ k, threshold 2 7 k < H := by
  have hd : Orders 2 7 := ⟨le_rfl, by decide, by decide⟩
  exact ⟨isLeast_limit hd, exists_infinite_orbit hd le_rfl,
    (works_iff_strict hd.ne).mp (isLeast_limit hd).1, tendsto_threshold hd, threshold_lt_limit hd⟩

/-- At five the common-radius comparison alone places the optimum above two. -/
theorem five_bounds : 2 < limit 2 5 ∧ limit 2 5 ≤ 2 * √(2 + φ) := by
  have he := (firstRadius_eq_criticalRadius 5).trans criticalRadius_five
  have hb := half_bounds five_admissible
  rw [he, Real.sq_sqrt (by linarith [Real.one_lt_goldenRatio]),
    show 3 + φ - 1 = 2 + φ by ring] at hb
  have hs : 2 < √(3 + φ) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.one_lt_goldenRatio]
  exact ⟨by linarith [hb.1], hb.2⟩

/-- The finite-stage theorem also applies without a half turn. -/
theorem mixed (h : ℝ) :
    ((∃ r, Infinite (GG 3 5 h r)) ↔ limit 3 5 ≤ h) ∧
      (∀ k, IsAlgebraic ℚ (threshold 3 5 k) ∧
        (threshold 3 5 k : ℂ) ^ 2 ∈ cyclotomicField 15) := by
  have hd : Orders 3 5 := ⟨by decide, by decide, by decide⟩
  exact ⟨group_iff hd, fun k ↦ ⟨isAlgebraic_threshold hd k, threshold_sq_mem hd k⟩⟩

/-- At six even very large radii never supply an infinite orbit. -/
theorem six (h : ℝ) : ¬Works 2 6 h := by
  rintro ⟨r, x, hx⟩
  exact not_finite_iff_infinite.mpr (infinite_GG_of_infinite_orbit hx)
    (finite_GG (by decide) h r)

#print axioms infinite_orbit_iff
#print axioms short_support
#print axioms count_iff
#print axioms finite_supports
#print axioms isLeast_threshold
#print axioms threshold_support
#print axioms mem_field
#print axioms isAlgebraic_threshold
#print axioms threshold_sq_mem
#print axioms monotone_threshold
#print axioms exists_infinite_orbit
#print axioms isLeast_limit
#print axioms works_iff
#print axioms group_iff
#print axioms finite_inter_sphere
#print axioms strict_from_orbit
#print axioms works_iff_strict
#print axioms threshold_lt_limit
#print axioms tendsto_threshold
#print axioms uniform_bound
#print axioms lt_threshold_of_bound
#print axioms limit_bounds
#print axioms second_chord_lt_endpoint
#print axioms endpoint_lt_limit
#print axioms isAlgebraic_endpoint
#print axioms finite_window
#print axioms encard_orbit_le_of_lt_endpoint
#print axioms half_bounds
#print axioms collision
#print axioms seven_window
#print axioms seven_limit
#print axioms five_bounds
#print axioms mixed
#print axioms six

end TDCSG.CriticalRadius.FiniteWindow.Checks
