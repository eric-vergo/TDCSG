/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FixedLensAlgebraicity
public import TDCSG.CriticalRadius.FixedLensFrames

/-!
# Tangency, a mixed maximum and a sevenfold minimizing seed
-/

public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius.FrameRate

namespace TDCSG.CriticalRadius.FixedLens

/-- The origin passes the closed test even though both rims meet there. -/
theorem tangent (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : RimTest m n 0 ∧
    (orbit m n 1 1 0).Finite := by
  have he : entry 0 = 1 := by simp [entry, leftCenter, rightCenter]
  have h0 : (0 : ℂ) ∈ rimSeeds m n := by
    intro q _
    rw [he]
    by_contra! hlt
    have hq : q ∈ overlap (entry q) := mem_overlap_entry q
    rw [overlap_eq_empty hlt] at hq
    exact hq
  exact ⟨rimTest_of_mem h0, by simpa [he] using finite_orbit_entry hm hn h0⟩

/-- At mixed orders, the maximizing seed already has infinite orbit at the maximum. -/
theorem maximum_five_ten : ∃ p ∈ overlap (radius 5 10), value 5 10 p = overlapSuperRadius 5 10 ∧
    (orbit 5 10 (overlapSuperRadius 5 10) (overlapSuperRadius 5 10) p).Infinite := by
  have h : Admissible 5 10 := by unfold Admissible; decide
  obtain ⟨p, hp, he⟩ := (thresholds h).2.1.1
  exact ⟨p, hp, he, (infinite_iff h).mpr he.le⟩

/-- The first threshold at seven is attained after entry for some rim seed. -/
theorem minimum_seven : ∃ p ∈ rimSeeds 7 7, seedThreshold 7 p = firstRadius 7 7 ∧
    entry p < firstRadius 7 7 := by
  have h : Admissible 7 7 := by unfold Admissible; decide
  obtain ⟨p, hp, he⟩ := (isLeast_firstRadius h).1
  exact ⟨p, hp, he, (entry_lt_value h hp).trans_eq he⟩

/-- A finite maximum approximates the mixed overlap threshold with count exponent eight. -/
theorem gap_five_ten {B L : ℝ} {k : ℕ} (hB : 2 ≤ B) (hU : overlapSuperRadius 5 10 ≤ B)
    (hL : 1 ≤ L) (hk : coefficient 10 B * L ^ 8 < (k : ℝ) + 2) :
    ∃ b, IsGreatest (approx 5 10 k '' closure (rimSeeds 5 10)) b ∧
      overlapSuperRadius 5 10 - b ∈ Icc 0 (3 / L) := by
  have h : Admissible 5 10 := by unfold Admissible; decide
  have h' : coefficient (Nat.lcm 5 10) B * L ^ exponent (Nat.lcm 5 10) < (k : ℝ) + 2 := by
    rw [show Nat.lcm 5 10 = 10 by decide, show exponent 10 = 8 by decide]
    exact hk
  obtain ⟨_, b, _, hb, _, he, _⟩ := closure_gaps h hB hU hL h'
  exact ⟨b, hb, he⟩

end TDCSG.CriticalRadius.FixedLens
