/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinMaskWord
public import TDCSG.Supercritical.Basic
public import TDCSG.Supercritical.DescentAngle

/-!
# Unrestricted two-centre words and active spelling

Blocks have signed integer exponents and act rightmost first. We retain both literal
exponent sums. This tracks the spin sign even for full turns at the centre.
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Physics.SpinMask TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Walls.MixedSpelling

variable {m n : ℕ} {s : ℝ} {x y : ℂ} {u w : Word}

/-- Order at the specified centre. -/
def order (m n : ℕ) (b : Bool) : ℕ := if b then n else m

/-- Clockwise elementary slope. -/
def root (l : ℕ) := exp (-(2 * π * I / l))

/-- Unrestricted power, including the inverse branch. -/
def rot (m n : ℕ) (b : Bool) (k : ℤ) (x : ℂ) :=
  center b + root (order m n b) ^ k * (x - center b)

/-- Apply all blocks as unrestricted rotations. -/
def point (m n : ℕ) : Word → ℂ → ℂ
  | [], x => x
  | (b, k) :: w, x => rot m n b k (point m n w x)

/-- Signed total at each disk, without reduction modulo the order. -/
def turns : Word → Bool → ℤ
  | [], _ => 0
  | (b, k) :: w, a => (if b = a then k else 0) + turns w a

/-- Every block starts on or inside its disk of radius `s`. Distance to its centre
stays constant for every constituent turn. -/
def Active (m n : ℕ) (s : ℝ) : Word → ℂ → Prop
  | [], _ => True
  | (b, _) :: w, x => Active m n s w x ∧ dist (point m n w x) (center b) ≤ s

/-- A reproducible word between sites with prescribed signed totals. -/
def Spells (m n : ℕ) (s : ℝ) (x y : ℂ) (t : Bool → ℤ) : Prop :=
  ∃ w, Active m n s w x ∧ point m n w x = y ∧ turns w = t

@[simp] theorem norm_root (l : ℕ) : ‖root l‖ = 1 := norm_exp_rotationAngle _

theorem root_ne (l : ℕ) : root l ≠ 0 := exp_ne_zero _

@[simp] theorem norm_center (b : Bool) : ‖center b‖ = 1 := by
  cases b <;> simp [center, leftCenter, rightCenter]

@[simp] theorem rot_dist (b : Bool) (k : ℤ) (x : ℂ) :
    dist (rot m n b k x) (center b) = dist x (center b) := by
  simp [rot, dist_eq_norm, norm_zpow]

theorem rot_add (b : Bool) (i j : ℤ) (x : ℂ) :
    rot m n b i (rot m n b j x) = rot m n b (i + j) x := by
  simp [rot, zpow_add₀ (root_ne _), mul_assoc]

@[simp] theorem rot_zero (b : Bool) (x : ℂ) : rot m n b 0 x = x := by simp [rot]

@[simp] theorem point_append (u w : Word) (x : ℂ) :
    point m n (u ++ w) x = point m n u (point m n w x) := by
  induction u with
  | nil => rfl
  | cons p _ ih => cases p; simp only [List.cons_append, point, ih]

@[simp] theorem turns_append (u w : Word) : turns (u ++ w) = turns u + turns w := by
  funext b
  induction u with
  | nil => simp [turns]
  | cons p _ ih => cases p; simp only [List.cons_append, turns, ih, Pi.add_apply, add_assoc]

@[simp] theorem turns_undo (w : Word) : turns (undo w) = -turns w := by
  induction w with
  | nil => funext b; simp [undo, turns]
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [show undo ((b, k) :: w) = undo w ++ [(b, -k)] by simp [undo], turns_append, ih]
    funext a
    by_cases h : b = a <;> simp [turns, h]

@[simp] theorem point_undo (w : Word) (x : ℂ) :
    point m n (undo w) (point m n w x) = x := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [show undo ((b, k) :: w) = undo w ++ [(b, -k)] by simp [undo]]
    simp only [point_append, point, rot_add, neg_add_cancel, rot_zero, ih]

@[simp] theorem undo_point (w : Word) (x : ℂ) :
    point m n w (point m n (undo w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [show undo ((b, k) :: w) = undo w ++ [(b, -k)] by simp [undo]]
    simp only [point_append, point, ih, rot_add, add_neg_cancel, rot_zero]

theorem Active.append (h : Active m n s u (point m n w x)) (g : Active m n s w x) :
    Active m n s (u ++ w) x := by
  induction u with
  | nil => exact g
  | cons p _ ih =>
    cases p
    simp only [List.cons_append, Active, point_append] at *
    exact ⟨ih h.1, h.2⟩

theorem Active.reverse (h : Active m n s w x) : Active m n s (undo w) (point m n w x) := by
  induction w with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [show undo ((b, k) :: w) = undo w ++ [(b, -k)] by simp [undo]]
    rw [Active] at h
    apply Active.append
    · simpa only [point, rot_add, neg_add_cancel, rot_zero] using
        (show Active m n s (undo w) (point m n w x) from ih h.1)
    · simp [Active, point, h.2]

theorem Spells.trans {z : ℂ} {a b : Bool → ℤ}
    (h : Spells m n s x y a) (g : Spells m n s y z b) : Spells m n s x z (b + a) := by
  obtain ⟨w, hw, rfl, rfl⟩ := h
  obtain ⟨u, hu, rfl, rfl⟩ := g
  exact ⟨u ++ w, hu.append hw, point_append _ _ _, turns_append _ _⟩

theorem Spells.reverse {a : Bool → ℤ} (h : Spells m n s x y a) : Spells m n s y x (-a) := by
  obtain ⟨w, hw, rfl, rfl⟩ := h
  exact ⟨undo w, hw.reverse, point_undo _ _, turns_undo _⟩

theorem Spells.refl (x : ℂ) : Spells m n s x x 0 := ⟨[], trivial, rfl, rfl⟩

theorem norm_le_dist_center (x : ℂ) (b : Bool) : ‖x‖ ≤ dist x (center b) + 1 := by
  simpa [dist_eq_norm] using dist_triangle x (center b) 0

theorem dist_center_le (x : ℂ) (b : Bool) : dist x (center b) ≤ ‖x‖ + 1 := by
  simpa [dist_eq_norm] using norm_sub_le x (center b)

/-- Radial cost of a block depends only on the centre, independent of its exponent. -/
theorem norm_point (w : Word) (x : ℂ) : ‖point m n w x‖ ≤ ‖x‖ + 2 * w.length := by
  induction w with
  | nil => simp [point]
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    simp only [point, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := norm_le_dist_center (rot m n b k (point m n w x)) b
    rw [rot_dist] at h
    linarith [dist_center_le (point m n w x) b]

/-- A two-ended clearance test. Each block can be costed from either end. -/
theorem active_of_cost (h : ‖x‖ + ‖point m n w x‖ + 2 * w.length ≤ 2 * s) :
    Active m n s w x := by
  induction w with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    simp only [point, List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have ht := dist_center_le (rot m n b k (point m n w x)) b
    rw [rot_dist] at ht
    rw [Active]
    constructor
    · apply ih
      linarith [norm_le_dist_center (point m n w x) b]
    · linarith [norm_point (m := m) (n := n) w x, dist_center_le (point m n w x) b]

end TDCSG.Walls.MixedSpelling
