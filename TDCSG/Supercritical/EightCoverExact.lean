/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.OverlapMono
public import TDCSG.Supercritical.EightCoverChord
import TDCSG.Supercritical.EightCoverWords
import TDCSG.Supercritical.EqualGap
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Exact overlap and union thresholds at order eight

The first-quadrant sector of overlap minima is covered by three strips
with infinite orbits. The lower bound is the necklace obstruction.
-/

/-
Main statements:
* AllInfinite 8 8 (necklaceRadius 8) (overlap (necklaceRadius 8)).
* overlapSuperRadius 8 8 = necklaceRadius 8.
* AllInfinite 8 8 r (overlap r) ↔ √(12 - 6 * √2) ≤ r.
* superRadius 8 8 = 2.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

namespace EightCover

local notation "s" => Real.sqrt 2
local notation "τ" => (s - 1)
local notation "A" => (1 - s / 2)
local notation "R" => necklaceRadius 8

private theorem one_le_radius : 1 ≤ R := by
  rw [necklaceRadius_eight, Real.le_sqrt (by norm_num)
    (by linarith [Eight.sqrt_two_bounds.2])]
  linarith [Eight.sqrt_two_bounds.2]

private theorem radius_lt_two : R < 2 := by
  rw [necklaceRadius_eight, Real.sqrt_lt' (by norm_num)]
  linarith [Eight.sqrt_two_bounds.1]

private theorem infinite_orbit_of_left_strip {p : ℂ}
    (hp : p ∈ overlap R) (hx₀ : 0 ≤ p.re) (hx₁ : p.re ≤ 1 / 5)
    (hy₀ : 0 ≤ p.im) (hy₁ : p.im ≤ (1 - p.re) * τ) :
    (orbit 8 8 R R p).Infinite := by
  obtain ⟨hs₀, hs₁⟩ := Eight.sqrt_two_bounds
  have hτ : 0 ≤ τ := by linarith
  have hy₂ : p.im ≤ τ := hy₁.trans
    (mul_le_of_le_one_left hτ (by linarith))
  have hz := left_word_mem hp hx₀ hx₁ hy₀ hy₁
  rw [← CriticalRadius.orbit_eq_of_mem hz]
  apply infinite_orbit_of_near_chord (x := -A) (Or.inr rfl)
  · change |4 - 3 * s - p.re - -A| ≤ 4 / 25
    rw [sub_neg_eq_add]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by change -(11 / 10) ≤ 4 - 3 * s - p.im; linarith,
      by change 4 - 3 * s - p.im ≤ 11 / 10; linarith⟩

private theorem infinite_orbit_of_middle_strip {p : ℂ} (hx₀ : 1 / 5 ≤ p.re)
    (hx₁ : p.re ≤ 2 / 5) (hy₀ : 0 ≤ p.im) (hy₁ : p.im ≤ (1 - p.re) * τ) :
    (orbit 8 8 R R p).Infinite := by
  obtain ⟨hs₀, hs₁⟩ := Eight.sqrt_two_bounds
  have hτ : 0 ≤ τ := by linarith
  have hy₂ : p.im ≤ τ := hy₁.trans
    (mul_le_of_le_one_left hτ (by linarith))
  exact infinite_orbit_of_near_chord (x := A) (Or.inl rfl)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem infinite_orbit_of_right_strip {p : ℂ}
    (hp : p ∈ overlap R) (hx₀ : 2 / 5 ≤ p.re) (hx₁ : p.re ≤ 1)
    (hy₀ : 0 ≤ p.im) (hy₁ : p.im ≤ (1 - p.re) * τ) :
    (orbit 8 8 R R p).Infinite := by
  obtain ⟨hs₀, hs₁⟩ := Eight.sqrt_two_bounds
  have hτ : 0 ≤ τ := by linarith
  have hy₂ : p.im ≤ 3 / 5 * τ := hy₁.trans
    (mul_le_mul_of_nonneg_right (by linarith) hτ)
  have hz := right_word_mem hp hx₀ hx₁ hy₀ hy₁
  rw [← CriticalRadius.orbit_eq_of_mem hz]
  apply infinite_orbit_of_near_chord (x := -A) (Or.inr rfl)
  · change |1 - s + p.im - -A| ≤ 4 / 25
    rw [sub_neg_eq_add]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by change -(11 / 10) ≤ s - 1 - p.re; linarith,
      by change s - 1 - p.re ≤ 11 / 10; linarith⟩

/-- Every overlap seed in the first-quadrant sector has infinite orbit at contact. -/
theorem infinite_orbit_of_mem_sector {p : ℂ} (hp : p ∈ overlap R) (hx₀ : 0 ≤ p.re)
    (hx₁ : p.re ≤ 1) (hy₀ : 0 ≤ p.im) (hy₁ : p.im ≤ (1 - p.re) * τ) :
    (orbit 8 8 R R p).Infinite := by
  rcases le_total p.re (1 / 5) with h | h
  · exact infinite_orbit_of_left_strip hp hx₀ h hy₀ hy₁
  rcases le_total p.re (2 / 5) with h' | h'
  · exact infinite_orbit_of_middle_strip h h' hy₀ hy₁
  · exact infinite_orbit_of_right_strip hp h' hx₁ hy₀ hy₁

end EightCover

private theorem eight_admissible : Admissible 8 8 :=
  admissible_of_seven_le (by decide) (by decide)

/-- Every order-eight overlap orbit is infinite at the necklace radius. -/
theorem allInfinite_overlap_necklaceRadius_eight :
    AllInfinite 8 8 (necklaceRadius 8) (overlap (necklaceRadius 8)) := by
  refine ⟨⟨0, ?_⟩, fun p hp hf ↦ ?_⟩
  · simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter, mem_closedBall]
      using EightCover.one_le_radius
  obtain ⟨q, hq, hx₀, hy₀, hfin, hmin⟩ := exists_quadrant_overlap_minimum (by decide) hp hf
  have hfactor : Letter.factor 8 .bInv = ⟨√2 / 2, √2 / 2⟩ := Eight.exp_two_pi_I_div_eight
  obtain ⟨hx, hy⟩ := overlap_minimum_le_sector hq
    (congrArg Complex.re hfactor) (congrArg Complex.im hfactor) hmin
  have hs : 0 < √2 / 2 := by positivity
  have hτ : √2 / 2 * (√2 - 1) = 1 - √2 / 2 := by
    nlinarith only [Eight.sqrt_two_sq]
  have hy' : q.im ≤ (1 - q.re) * (√2 - 1) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      √2 / 2 * q.im ≤ (1 - √2 / 2) * (1 - q.re) := hy
      _ = √2 / 2 * ((1 - q.re) * (√2 - 1)) := by rw [← hτ]; ring
  exact EightCover.infinite_orbit_of_mem_sector hq hx₀
    (by linarith [EightCover.radius_lt_two]) hy₀ hy' hfin

/-- The order-eight overlap threshold equals the necklace radius. -/
theorem overlapSuperRadius_eight_eq_necklaceRadius :
    overlapSuperRadius 8 8 = necklaceRadius 8 :=
  le_antisymm ((allInfinite_overlap_iff eight_admissible).mp
    allInfinite_overlap_necklaceRadius_eight) (necklaceRadius_le_overlapSuperRadius (by decide))

/-- The exact order-eight overlap threshold. -/
theorem overlapSuperRadius_eight : overlapSuperRadius 8 8 = √(12 - 6 * √2) :=
  overlapSuperRadius_eight_eq_necklaceRadius.trans necklaceRadius_eight

/-- The full ray of universal infinitude on the order-eight overlap includes its endpoint. -/
theorem allInfinite_overlap_eight_iff {r : ℝ} :
    AllInfinite 8 8 r (overlap r) ↔ √(12 - 6 * √2) ≤ r := by
  rw [allInfinite_overlap_iff eight_admissible, overlapSuperRadius_eight]

/-- The exact order-eight threshold for infinite orbits throughout the closed union. -/
theorem superRadius_eight : superRadius 8 8 = 2 := by
  rw [superRadius_eq_max_two_overlapSuperRadius eight_admissible,
    overlapSuperRadius_eight_eq_necklaceRadius, max_eq_left EightCover.radius_lt_two.le]

end TDCSG.Supercritical
