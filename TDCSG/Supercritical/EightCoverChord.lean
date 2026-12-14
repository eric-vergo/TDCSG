/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.OverlapSector
public import TDCSG.Supercritical.Necklace
public import TDCSG.Suspension.Partial

/-!
# An infinite chord and its neighborhoods at order eight

The irrational phase map on the suspension chord gives an infinite physical
orbit at every phase. Its images under the disk symmetries provide two
vertical target rectangles at the necklace radius.
-/

/-
Main statements:
* Every order-eight phase t ∈ [0, 1) has infinite orbit at √(10 - 5 * √2).
* necklaceRadius 8 = √(12 - 6 * √2).
* At this necklace radius, any z satisfying |z.im| ≤ 11/10 together with
  either |z.re - (1 - √2/2)| ≤ 4/25 or |z.re + (1 - √2/2)| ≤ 4/25
  has infinite order-eight orbit.
-/

public section

open Complex Metric Set
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

local notation "s" => Real.sqrt 2

/-- The eightfold necklace radius in the quadratic field. -/
theorem necklaceRadius_eight : necklaceRadius 8 = √(12 - 6 * s) := by
  let θ := π / (8 : ℝ)
  have hcos : Real.cos (2 * θ) = s / 2 := by
    rw [show 2 * θ = π / 4 by unfold θ; ring, Real.cos_pi_div_four]
  have hs : Real.sin θ ^ 2 = (2 - s) / 4 := by
    rw [Real.cos_two_mul_eq_one_sub] at hcos
    linarith
  have hc : Real.cos θ ^ 2 = (2 + s) / 4 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hinv : (Real.cos θ)⁻¹ ^ 2 = 4 - 2 * s := by
    rw [inv_pow, inv_eq_one_div, hc, div_eq_iff (by positivity)]
    nlinarith only [Eight.sqrt_two_sq]
  change √((Real.cos θ)⁻¹ ^ 2 + 16 * Real.sin θ ^ 2) = _
  rw [hinv, hs]
  congr 1
  ring

namespace EightCover

local notation "F" => √(10 - 5 * s)
local notation "R" => necklaceRadius 8
local notation "A" => (1 - s / 2)

open TDCSG.Suspension.Partial

/-- Every phase on the eightfold suspension chord has infinite orbit at its
closed disk radius. -/
theorem infinite_orbit_eightPoint {u : ℝ} (hu : u ∈ Ico 0 1) :
    (orbit 8 8 F F (eightPoint u)).Infinite := by
  let τ := 2 - s
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ eightPoint (Int.fract (u + k * τ))) ?_ ?_
  · intro i j hij
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp (eightPoint_injective hij)
    by_contra h
    have hn : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    apply (eight_irrational.intCast_mul hn).ne_int m
    push_cast
    linear_combination hm
  · intro k
    induction k with
    | zero =>
      simpa [Int.fract_eq_self.mpr hu] using mem_orbit_self 8 8 F F (eightPoint u)
    | succ k ih =>
      let t := Int.fract (u + k * τ)
      have ht : t ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      obtain ⟨w, _, _, hw⟩ := eight_rotation (r := F) le_rfl t ht
      have h := applyWord_mem_orbit w ih
      change applyWord 8 F w (eightPoint t) ∈ _ at h
      rw [hw] at h
      simpa [t, τ, Int.fract_fract_add, Nat.cast_succ, add_mul, add_assoc] using h

private theorem chord_margin : F + 4 / 25 ≤ R := by
  have h₁ : F < 1.712 := (Real.sqrt_lt' (by norm_num)).2
    (by linarith [Eight.sqrt_two_bounds.1])
  have h₂ : 1.873 < R := by
    rw [necklaceRadius_eight]
    exact Real.lt_sqrt_of_sq_lt (by linarith [Eight.sqrt_two_bounds.2])
  linarith

private theorem eightPoint_re (u : ℝ) : (eightPoint u).re = A := by
  simp [eightPoint, Eight.pStar, mul_re]

private theorem eightPoint_im (u : ℝ) : (eightPoint u).im = 1 - 3 * s / 2 + (4 - 2 * s) * u := by
  simp [eightPoint, Eight.pStar, mul_im]

/-- The horizontal neighborhoods of the two symmetry images of the chord contain
the stated rectangles. Every seed there has infinite orbit at the necklace radius. -/
theorem infinite_orbit_of_near_chord {z : ℂ} {x : ℝ} (hx : x = A ∨ x = -A)
    (hre : |z.re - x| ≤ 4 / 25) (him : |z.im| ≤ 11 / 10) :
    (orbit 8 8 R R z).Infinite := by
  have hL : 0 < 4 - 2 * s := by linarith [Eight.sqrt_two_bounds.2]
  let u := (-|z.im| - (1 - 3 * s / 2)) / (4 - 2 * s)
  have hu : u ∈ Ico 0 1 := by
    refine ⟨div_nonneg (by linarith [Eight.sqrt_two_bounds.1]) hL.le, ?_⟩
    exact (div_lt_one hL).2 (by linarith [Eight.sqrt_two_bounds.2, abs_nonneg z.im])
  have hym : (eightPoint u).im = -|z.im| := by
    rw [eightPoint_im]
    unfold u
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  let q : ℂ := ⟨x, z.im⟩
  have hq : q ∈
      ({eightPoint u, -eightPoint u, conj (eightPoint u), -conj (eightPoint u)} : Set ℂ) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hx with rfl | rfl <;> rcases le_total z.im 0 with hz | hz
    · left
      apply Complex.ext <;> simp [q, eightPoint_re, hym, abs_of_nonpos hz]
    · right
      right
      left
      apply Complex.ext <;> simp [q, eightPoint_re, hym, abs_of_nonneg hz]
    · right
      right
      right
      apply Complex.ext <;> simp [q, eightPoint_re, hym, abs_of_nonpos hz]
    · right
      left
      apply Complex.ext <;> simp [q, eightPoint_re, hym, abs_of_nonneg hz]
  apply infinite_orbit_of_mem_seed_symmetry_ball (by decide) (infinite_orbit_eightPoint hu)
    hq chord_margin
  apply mem_closedBall_of_sq_le (by norm_num)
  change (z.re - x) ^ 2 + (z.im - z.im) ^ 2 ≤ (4 / 25) ^ 2
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2

end EightCover

end TDCSG.Supercritical
