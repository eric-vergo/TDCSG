/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.FoldedPotential
import TDCSG.CriticalRadius.SevenOffsetBounds

/-!
# A finite set of order-seven switch states near the upper tip

The point `tip` is a fixed reference near the upper critical crossing. Its exact location
is chosen for the integer calculation, independently of the critical radius. Every normalized
switch walk within distance `7/4` of this reference stays in a set of 28 states. Integer
bounds on squared norms exclude every switch leaving this set.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

/-- A fixed reference point on the imaginary axis near the upper critical crossing. -/
noncomputable def tip : ℂ := 4 / 5 * (ζ - ζ ^ 6)

/-- The side (right if true) and the coefficients of `5 * (a - tip)` in the six
nonconstant powers of `ζ`. -/
private abbrev TipState := Bool × (Fin 6 → ℤ)

private def side (b : Bool) : ℤ := if b then 1 else -1

/-- One root in the six-power basis. The constant root is minus the sum of the other six. -/
private def direction (d : Fin 7) (j : Fin 6) : ℤ :=
  if d = 0 then -1 else if d = j.succ then 1 else 0

private def advance (s : TipState) (b : Bool) (d : Fin 7) : TipState :=
  (b, fun j ↦ s.2 j + 5 * (side b - side s.1) * direction d j)

private def states : List TipState :=
  [(false, ![1, 5, 5, 5, 5, 9]),
   (true, ![-9, -5, -5, -5, -5, -1]),
   (true, ![11, 5, 5, 5, 5, 9]),
   (true, ![1, 15, 5, 5, 5, 9]),
   (false, ![-9, -5, -5, -5, -15, -1]),
   (false, ![-9, -5, -5, -5, -5, -11]),
   (false, ![1, 15, -5, 5, 5, 9]),
   (false, ![1, 15, 5, -5, 5, 9]),
   (true, ![-9, -5, 5, -5, -15, -1]),
   (true, ![-9, -5, -5, 5, -15, -1]),
   (true, ![1, 15, 5, -5, 15, 9]),
   (true, ![1, 15, 5, -5, 5, 19]),
   (false, ![-19, -5, 5, -5, -15, -1]),
   (false, ![-9, -15, 5, -5, -15, -1]),
   (false, ![11, 25, 15, 5, 15, 29]),
   (false, ![-9, 15, 5, -5, 5, 19]),
   (true, ![-29, -15, -5, -15, -25, -11]),
   (true, ![-19, -5, 5, -5, -15, 9]),
   (true, ![-9, 25, 5, -5, 5, 19]),
   (true, ![-9, 15, 15, -5, 5, 19]),
   (false, ![-19, -5, 5, -15, -15, 9]),
   (false, ![-19, -5, 5, -5, -25, 9]),
   (false, ![-9, 15, 15, -15, 5, 19]),
   (false, ![-9, 15, 15, -5, -5, 19]),
   (true, ![-19, 5, 5, -15, -15, 9]),
   (true, ![-19, -5, 15, -15, -15, 9]),
   (true, ![-9, 15, 15, -5, -5, 29]),
   (false, ![-29, 5, 5, -15, -15, 9])]

/-- At radius `7/4` the scaled squared norm is at most `10000 * (5 * 7/4)^2 = 765625`.
Check both possible destination centers and all seven directions at every state. -/
private theorem closed : ∀ s ∈ states, ∀ (b : Bool) (d : Fin 7),
    sevenOffsetNormSqLower (advance s b d).2 ≤ 765625 → advance s b d ∈ states := by
  decide +kernel

private noncomputable def value (z : Fin 6 → ℤ) : ℂ :=
  ∑ j : Fin 6, z j • ζ ^ ((j : ℕ) + 1)

private theorem sum_powers : (∑ j : Fin 6, ζ ^ ((j : ℕ) + 1)) = -1 := by
  have hζ : IsPrimitiveRoot ζ 7 := by
    simpa only [FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp 7 (by decide)
  have hsum : ∑ d : Fin 7, ζ ^ (d : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range, hζ.geom_sum_eq_zero (by decide)]
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.val_zero, pow_zero, Fin.val_succ] at hsum
  linear_combination hsum

private theorem value_direction (d : Fin 7) : value (direction d) = ζ ^ (d : ℕ) := by
  refine Fin.cases ?_ (fun i ↦ ?_) d
  · simp [value, direction, sum_powers]
  · simp [value, direction]

private theorem value_advance (s : TipState) (b : Bool) (d : Fin 7) :
    value (advance s b d).2 =
      value s.2 + 5 * ((side b : ℂ) - side s.1) * ζ ^ (d : ℕ) := by
  rw [← value_direction d]
  simp only [value, advance, zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem initial (b : Bool) :
    ∃ z, (b, z) ∈ states ∧ value z = 5 * ((side b : ℂ) - tip) := by
  have h := sum_powers
  norm_num [Fin.sum_univ_six] at h
  cases b
  · refine ⟨![1, 5, 5, 5, 5, 9], by decide +kernel, ?_⟩
    norm_num [value, Fin.sum_univ_six, zsmul_eq_mul, side, tip]
    linear_combination 5 * h
  · refine ⟨![-9, -5, -5, -5, -5, -1], by decide +kernel, ?_⟩
    norm_num [value, Fin.sum_univ_six, zsmul_eq_mul, side, tip]
    linear_combination -5 * h

private theorem lower_le {z : Fin 6 → ℤ} {x : ℂ} (he : value z = 5 * (x - tip))
    (hx : dist tip x ≤ 7 / 4) : sevenOffsetNormSqLower z ≤ 765625 := by
  have h : (sevenOffsetNormSqLower z : ℝ) / 10000 ≤ ‖value z‖ ^ 2 :=
    sevenOffsetNormSqLower_sound z
  rw [he, norm_mul, Complex.norm_ofNat, ← dist_eq_norm, dist_comm] at h
  have h' : (sevenOffsetNormSqLower z : ℝ) ≤ 765625 := by
    linarith only [h, pow_le_pow_left₀ dist_nonneg hx 2]
  exact_mod_cast h'

/-- A normalized order-seven switch walk staying within distance `7/4` of the reference point
has finite range, whether it starts at the left center or at the right center. -/
theorem finite_range_of_dist_tip_le {a c : ℕ → ℂ} (hinit : a 0 = c 0)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist tip (a i) ≤ 7 / 4)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range a).Finite := by
  have hc (i : ℕ) : ∃ b, (side b : ℂ) = c i := by
    rcases hcenter i with h | h
    · exact ⟨false, by rw [h]; norm_num [side, leftCenter]⟩
    · exact ⟨true, by rw [mem_singleton_iff.mp h]; norm_num [side, rightCenter]⟩
  choose b hb using hc
  have hcover (i : ℕ) : ∃ z, (b i, z) ∈ states ∧ value z = 5 * (a i - tip) := by
    induction i with
    | zero =>
      rw [hinit, ← hb]
      exact initial _
    | succ i ih =>
      obtain ⟨z, hz, he⟩ := ih
      obtain ⟨k, hk⟩ := hstep i
      let d : Fin 7 := ⟨k % 7, Nat.mod_lt _ (by decide)⟩
      have hd : a (i + 1) - a i = ζ ^ (d : ℕ) * (c (i + 1) - c i) := by
        rw [← pow_eq_pow_mod k (FoldedWalk.zeta_pow_order (n := 7) (by decide))]
        exact switch_eq_zeta_mul (n := 7) (k := k) hk
      have he' : value (advance (b i, z) (b (i + 1)) d).2 = 5 * (a (i + 1) - tip) := by
        rw [value_advance]
        simp only [he, hb]
        linear_combination -5 * hd
      exact ⟨_, closed _ hz _ _ (lower_le he' (hactive _)), he'⟩
  refine (states.finite_toSet.image (fun s ↦ tip + value s.2 / 5)).subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨z, hz, he⟩ := hcover i
  refine ⟨(b i, z), hz, ?_⟩
  dsimp only
  rw [he]
  ring

end TDCSG.Seven
