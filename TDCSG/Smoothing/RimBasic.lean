/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.HorseshoeLimit

/-!
# Two-sided codes for the logistic rim

The signs and the integer windings are the edge labels. All angles are in revolutions.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

/-- The unsigned turn as a function of the scaled squared radius. -/
def turn (x : ℝ) := 2 / (1 + Real.exp x)

/-- Radius at coordinate `x`. -/
def radius (h x : ℝ) := √(1 + h * x)

/-- Cosine of the base angle at the first centre. -/
def cosine (h x y : ℝ) := (1 + h * (x - y)) / (2 * radius h x)

/-- The positive base angle, measured in turns. -/
def angle (h x y : ℝ) := Real.arccos (cosine h x y) / (2 * π)

/-- Two sign vertices, with two loops each and one edge in each other direction. -/
def Edge (s t : ℝ) (m : ℤ) : Prop :=
  (s = 1 ∧ t = 1 ∧ (m = 1 ∨ m = 2)) ∨ (s = -1 ∧ t = -1 ∧ (m = 0 ∨ m = 1)) ∨
  (s = 1 ∧ t = -1 ∧ m = 1) ∨ (s = -1 ∧ t = 1 ∧ m = 1)

/-- Sign and outgoing winding at each half step. -/
abbrev Path := ℤ → ℝ × ℤ

def Legal (p : Path) : Prop := ∀ j, Edge (p j).1 (p (j + 1)).1 (p j).2

/-- The required number of turns between successive base angles. -/
def target (h : ℝ) (p : Path) (x : ℤ → ℝ) (j : ℤ) :=
  ((p j).2 : ℝ) - ((p j).1 * angle h (x j) (x (j - 1)) +
    (p (j + 1)).1 * angle h (x j) (x (j + 1)))

def Box (x : ℤ → ℝ) : Prop := ∀ j, |x j| ≤ 3

def coord (h : ℝ) (z : ℂ) := (‖z‖ ^ 2 - 1) / h

/-- Actual two-sided orbit in the scaled layer. -/
def Orbit (h : ℝ) (z : ℤ → ℂ) : Prop :=
  Box (coord h ∘ z) ∧ ∀ j, step 1 (turns h) (z j) = z (j + 1)

/-- Read sign and winding from the physical trajectory. -/
def Reads (h : ℝ) (p : Path) (z : ℤ → ℂ) : Prop :=
  ∀ j, 0 < (p j).1 * (z j).im ∧ turn (coord h (z j)) = target h p (coord h ∘ z) j

/-- Actual starting points admitting a full orbit in the layer. -/
def layer (h : ℝ) := {w | ∃ z, Orbit h z ∧ z 0 = w}

variable {h x y u v d : ℝ}

theorem Edge.abs_sign {s t : ℝ} {m : ℤ} (he : Edge s t m) : |s| = 1 := by
  rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

theorem sq_bounds (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) :
    97 / 100 ≤ 1 + h * x ∧ 1 + h * x ≤ 103 / 100 := by
  have he := mul_le_mul hs hx (abs_nonneg _) (by norm_num)
  rw [← abs_of_pos hh, ← abs_mul, abs_le] at he
  constructor <;> linarith [he.1, he.2]

theorem radius_sq (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) :
    radius h x ^ 2 = 1 + h * x :=
  Real.sq_sqrt (by linarith [(sq_bounds hh hs hx).1])

theorem radius_bounds (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) :
    98 / 100 ≤ radius h x ∧ radius h x ≤ 102 / 100 := by
  obtain ⟨hl, hu⟩ := sq_bounds hh hs hx
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · nlinarith [radius_sq hh hs hx]

theorem cosine_mul (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (y : ℝ) :
    cosine h x y * (2 * radius h x) = 1 + h * (x - y) :=
  div_mul_cancel₀ _ (by linarith [(radius_bounds hh hs hx).1])

theorem cosine_bounds (hh : 0 < h) (hs : h ≤ 1 / 100) (hx : |x| ≤ 3) (hy : |y| ≤ 3) :
    cosine h x y ∈ Icc 0 (3 / 5) := by
  obtain ⟨hl, hu⟩ := sq_bounds hh hs hx
  obtain ⟨hm, hn⟩ := sq_bounds hh hs hy
  have hr := (radius_bounds hh hs hx).1
  unfold cosine
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith : 0 < 2 * radius h x)]
    linarith

end

end TDCSG.Smoothing.Horseshoe.Rim
