/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Radial rotations of the plane

We count turns in revolutions, with either sign allowed. Only positive powers
of the two twists are needed to generate the orbit, including the empty word.
No regularity assumption enters the counting argument.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing

noncomputable section

/-- The unit multiplier for a signed fraction of a turn. -/
def phase (t : ℝ) : ℂ := (Circle.exp (2 * π * t) : ℂ)

/-- A twist by `f r` full turns on the circle of radius `r` about `c`. -/
def twist (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  c + phase (f ‖z - c‖) * (z - c)

/-- Noncentral turns have magnitude strictly between zero and a half turn. -/
def SmallTurns (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → 0 < |f r| ∧ |f r| < 1 / 2

/-- Forward invariance under the two normalized generators. -/
def Forward (f g : ℝ → ℝ) (S : Set ℂ) : Prop :=
  MapsTo (twist 0 f) S S ∧ MapsTo (twist 1 g) S S

/-- Every bounded portion of the set is finite. -/
def FiniteOnBalls (S : Set ℂ) : Prop :=
  ∀ (c : ℂ) (R : ℝ), {z ∈ S | ‖z - c‖ ≤ R}.Finite

/-- Reachability by finite forward words. -/
inductive Reachable (f g : ℝ → ℝ) (p : ℂ) : ℂ → Prop
  | seed : Reachable f g p p
  | left {z} : Reachable f g p z → Reachable f g p (twist 0 f z)
  | right {z} : Reachable f g p z → Reachable f g p (twist 1 g z)

/-- All endpoints of forward words from `p`. -/
def forwardOrbit (f g : ℝ → ℝ) (p : ℂ) : Set ℂ := {z | Reachable f g p z}

variable {f g : ℝ → ℝ} {c p z : ℂ} {S : Set ℂ}

/-
Counting targets for nonempty forward-invariant S with SmallTurns f and SmallTurns g.
Let N(j) count its point-centre pairs with r ≤ j and M(j) sum j² − r² there.
* FiniteOnBalls S → ∀ j ≥ 1, j*(j-1)*N(j) ≤ 2*M(j) ∧ 2*M(j) ≤ j*(j+1)*N(j)
* FiniteOnBalls S → ∃ C > 0, ∀ j ≥ 6, N(j) ≤ C*j² ∧ N(j)-N(j-1) ≤ C*j
* Tendsto (fun r ↦ r * |f r|) atTop (𝓝 0) → ¬ FiniteOnBalls S
-/

theorem forwardOrbit_nonempty (f g : ℝ → ℝ) (p : ℂ) : (forwardOrbit f g p).Nonempty :=
  ⟨p, Reachable.seed⟩

theorem forward_forwardOrbit (f g : ℝ → ℝ) (p : ℂ) : Forward f g (forwardOrbit f g p) :=
  ⟨fun _ h ↦ Reachable.left h, fun _ h ↦ Reachable.right h⟩

theorem Forward.forwardOrbit_subset (hs : Forward f g S) (hp : p ∈ S) :
    forwardOrbit f g p ⊆ S := by
  intro z hz
  change Reachable f g p z at hz
  induction hz with
  | seed => exact hp
  | left _ ih => exact hs.1 ih
  | right _ ih => exact hs.2 ih

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Circle.norm_coe _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, mul_add, Circle.exp_add, Circle.coe_mul]

theorem phase_nat_mul (n : ℕ) (t : ℝ) : phase (n * t) = phase t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

theorem phase_eq_one_iff {t : ℝ} : phase t = 1 ↔ ∃ n : ℤ, t = n := by
  change (Circle.exp (2 * π * t) : ℂ) = ((1 : Circle) : ℂ) ↔ _
  rw [← Circle.ext_iff, Circle.exp_eq_one]
  exact exists_congr fun n ↦ by rw [mul_comm (n : ℝ), mul_right_inj' (by positivity : 2 * π ≠ 0)]

theorem one_le_abs_of_phase_eq_one {t : ℝ} (ht : t ≠ 0) (he : phase t = 1) : 1 ≤ |t| := by
  obtain ⟨n, rfl⟩ := phase_eq_one_iff.mp he
  have hn : n ≠ 0 := by exact_mod_cast ht
  exact_mod_cast Int.one_le_abs hn

@[simp] theorem norm_twist_sub (c : ℂ) (f : ℝ → ℝ) (z : ℂ) :
    ‖twist c f z - c‖ = ‖z - c‖ := by simp [twist]

theorem twist_neg_twist (c : ℂ) (f : ℝ → ℝ) (z : ℂ) : twist c (-f) (twist c f z) = z := by
  rw [twist, norm_twist_sub, Pi.neg_apply, twist, add_sub_cancel_left,
    ← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul, add_sub_cancel]

theorem twist_injective (c : ℂ) (f : ℝ → ℝ) : Function.Injective (twist c f) :=
  Function.LeftInverse.injective (twist_neg_twist c f)

theorem iterate_twist (c : ℂ) (f : ℝ → ℝ) (z : ℂ) (n : ℕ) :
    (twist c f)^[n] z = c + phase (n * f ‖z - c‖) * (z - c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twist, ih, add_sub_cancel_left, norm_mul, norm_phase,
      one_mul, Nat.cast_succ, add_mul, one_mul, add_comm (_ * f _) (f _), phase_add, mul_assoc]

end

end TDCSG.Smoothing
