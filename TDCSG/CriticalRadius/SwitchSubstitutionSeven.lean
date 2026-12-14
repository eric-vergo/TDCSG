/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SwitchSubstitution
public import TDCSG.CriticalRadius.SwitchSubstitutionCopies
public import TDCSG.CriticalRadius.SevenUpper
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.CriticalRadius.EnclosingDisk

/-!
# Substituting the sevenfold contraction

The displacement test gives the exact powers permitted on a disk-changing
block. A two-switch block admits a five-copy substitution at the first power.
The resulting infinite orbit gives an algebraic witness radius.
-/

@[expose] public section

open Polynomial
open scoped Real ComplexConjugate

namespace TDCSG.CriticalRadius.SwitchSubstitution

open FoldedWalk

local notation "ζ" => zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)

/-- Reciprocal of the sevenfold unit suggested by the origin-orbit data. -/
noncomputable def contraction : ℝ := θ / (1 + θ) ^ 3

/-- Five rotations, listed in reverse execution order. -/
def rotations : List ℕ := [2, 5, 2, 5, 0]

/-- The polynomial of the five rotations. -/
noncomputable def scalar : ℤ[X] := 1 + 2 * X ^ 2 + 2 * X ^ 5

theorem contraction_eq : contraction = 2 * θ ^ 2 - 3 := by
  have hθ : 1 < θ := by linarith only [Seven.Coeffs.theta_bounds.1]
  apply (div_eq_iff (show (1 + θ) ^ 3 ≠ 0 by positivity)).mpr
  linear_combination -(2 * θ ^ 2 + 4 * θ + 3) * Seven.theta_polynomial

theorem contraction_bounds : 0.109 < contraction ∧ contraction < 0.11 := by
  rw [contraction_eq]
  obtain ⟨hl, hu⟩ := Seven.Coeffs.theta_bounds
  constructor <;> nlinarith

theorem scalar_value : aeval ζ scalar = (contraction : ℂ) := by
  have hθ : ζ + ζ ^ 6 = (θ : ℂ) := by
    rw [← Seven.Coeffs.conj_zeta, Complex.add_conj, Seven.Coeffs.zeta_re]
    push_cast
    ring
  rw [contraction_eq]
  simp only [scalar, map_add, map_one, map_mul, map_ofNat, map_pow, aeval_X,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, ← hθ]
  linear_combination -(2 * ζ ^ 5 + 4) * (zeta_pow_order (n := 7) (by decide))

theorem mult_rotations : mult 7 rotations = (contraction : ℂ) := by
  rw [← scalar_value]
  simp only [mult, rotations, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    scalar, map_add, map_one, map_mul, map_ofNat, map_pow, aeval_X]
  ring

private theorem residue_pow (m : ℕ) :
    (((scalar ^ m).eval 1 : ℤ) : ZMod 7) = 5 ^ (m % 6) := by
  have he : (scalar.eval 1 : ℤ) = 5 := by norm_num [scalar]
  rw [eval_pow, he, Int.cast_pow, Int.cast_ofNat]
  exact pow_eq_pow_mod m (show (5 : ZMod 7) ^ 6 = 1 by decide)

variable {s t : Bool} {z : ℂ}

private theorem replace_seven (h : Block 7 s t z) (m : ℕ) (u v : Bool) :
    Block 7 u v ((contraction : ℂ) ^ m * z) ↔
      (5 : ZMod 7) ^ (m % 6) * ((side t - side s : ℤ) : ZMod 7) =
        ((side v - side u : ℤ) : ZMod 7) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he := Block.replace_iff (p := 7) (k := 0) (u := u) (v := v) h (scalar ^ m)
  simpa only [Nat.zero_add, pow_one, map_pow, scalar_value, residue_pow] using he

/-- On a disk-changing block, preserving the direction requires a multiple
of six and reversing it requires a power congruent to three. Both conditions
suffice for some replacement block without a prescribed radius. -/
theorem powers_seven (h : Block 7 s t z) (hs : s ≠ t) (m : ℕ) :
    (Block 7 s t ((contraction : ℂ) ^ m * z) ↔ m % 6 = 0) ∧
    (Block 7 t s ((contraction : ℂ) ^ m * z) ↔ m % 6 = 3) := by
  rw [replace_seven h, replace_seven h]
  have he : ∀ (s t : Bool), s ≠ t → ∀ i : Fin 6,
      ((5 : ZMod 7) ^ (i : ℕ) * ((side t - side s : ℤ) : ZMod 7) =
        ((side t - side s : ℤ) : ZMod 7) ↔ i.val = 0) ∧
      ((5 : ZMod 7) ^ (i : ℕ) * ((side t - side s : ℤ) : ZMod 7) =
        ((side s - side t : ℤ) : ZMod 7) ↔ i.val = 3) := by decide
  exact he s t hs ⟨m % 6, by omega⟩

/-- Even an arbitrary choice of the two replacement labels cannot realize
the first power on a disk-changing block. -/
theorem no_odd_seven (h : Block 7 s t z) (hs : s ≠ t) (u v : Bool) :
    ¬ Block 7 u v ((contraction : ℂ) * z) := by
  have he := replace_seven h 1 u v
  rw [pow_one] at he
  rw [he]
  exact (show ∀ (a b x y : Bool), a ≠ b →
    (5 : ZMod 7) ^ (1 % 6 : ℕ) * ((side b - side a : ℤ) : ZMod 7) ≠
      ((side y - side x : ℤ) : ZMod 7) by decide) s t u v hs

/-- The same contraction works to every power on every same-disk block. -/
theorem even_seven (h : Block 7 s s z) (m : ℕ) (u : Bool) :
    Block 7 u u ((contraction : ℂ) ^ m * z) := by
  rw [replace_seven h]
  simp

/-- Physical radius budget from the finite list, including the cost of
the intermediate visits of the base pair. -/
noncomputable def witnessRadius : ℝ :=
  2 * (max 1 ‖ζ - 1‖ + cost 7 rotations * ‖ζ - 1‖ / (1 - ‖mult 7 rotations‖))

/-- Starting at the left center, the paired rule reaches infinitely many
scaled endpoints up to the finite symmetry of the folded chart. -/
theorem infinite_seven : (orbit 7 7 witnessRadius witnessRadius leftCenter).Infinite := by
  have hd : ζ - 1 ≠ 0 := sub_ne_zero.mpr
    ((Complex.isPrimitiveRoot_exp 7 (by decide)).ne_one (by decide))
  have he := contraction_bounds
  have hm : ‖mult 7 rotations‖ = contraction := by
    rw [mult_rotations, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h := copies_pair 7 1
  rw [pow_one] at h
  exact h.infinite_orbit (l := rotations) (by decide)
    (zero_le_one.trans (le_max_left ..)) hd (by linarith) (by linarith)

private theorem alg_max {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (max a b) := by
  rcases le_total a b with he | he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]

/-- The substitution supplies a finite algebraic upper bound. -/
theorem witness_seven : IsAlgebraic ℚ witnessRadius ∧ criticalRadius 7 ≤ witnessRadius := by
  have hz : IsAlgebraic ℚ ζ :=
    isAlgebraic_of_pow_eq_one (by decide : 7 ≠ 0) (zeta_pow_order (by decide))
  have hm (l : List ℕ) : IsAlgebraic ℚ ‖mult 7 l‖ := by
    apply IntervalWalk.isAlgebraic_norm
    induction l with
    | nil => exact isAlgebraic_zero
    | cons j l ih =>
      rw [show mult 7 (j :: l) = ζ ^ j + mult 7 l by simp [mult]]
      exact (hz.pow j).add ih
  have hc (l : List ℕ) : IsAlgebraic ℚ (cost 7 l) := by
    induction l with
    | nil => exact isAlgebraic_zero
    | cons j l ih => exact alg_max (hm l) ih
  have hd := IntervalWalk.isAlgebraic_norm (hz.sub isAlgebraic_one)
  refine ⟨?_, criticalRadius_le (infinite_GG_of_infinite_orbit infinite_seven)⟩
  unfold witnessRadius
  rw [div_eq_mul_inv]
  exact (isAlgebraic_natCast 2).mul ((alg_max isAlgebraic_one hd).add
    (((hc rotations).mul hd).mul (isAlgebraic_one.sub (hm rotations)).inv))

end TDCSG.CriticalRadius.SwitchSubstitution

end
