/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An arithmetic obstruction at the proposed order-seven radius

The three real embeddings bound the coefficients of a positive quadratic expression.
The trace-dual basis gives a box of integer coefficients, filtered by evaluations at rational
endpoints with exact error bounds. Within the box, a square norm forces the trace, sum of pairwise
products, and norm of the radicand to be `2457`, `55664`, and `247009`. The resulting polynomial
for an integral trace of the square root has no root modulo thirteen.
-/

@[expose] public section

namespace TDCSG.Seven

private structure Quadratic (R : Type) where
  constant : R
  linear : R
  square : R

private def Quadratic.eval {R : Type} [Ring R] (q : Quadratic R) (x : R) : R :=
  q.constant + q.linear * x + q.square * x ^ 2

/-- Multiplication modulo the monic cubic defining the three roots. -/
private def Quadratic.mul {R : Type} [Ring R] (q r : Quadratic R) : Quadratic R :=
  let p₀ := q.constant * r.constant
  let p₁ := q.constant * r.linear + q.linear * r.constant
  let p₂ := q.constant * r.square + q.linear * r.linear + q.square * r.constant
  let p₃ := q.linear * r.square + q.square * r.linear
  let p₄ := q.square * r.square
  ⟨p₀ + p₃ - p₄, p₁ + 2 * p₃ - p₄, p₂ - p₃ + 3 * p₄⟩

private theorem Quadratic.eval_mul {q r : Quadratic ℝ} {x : ℝ}
    (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
    (q.mul r).eval x = q.eval x * r.eval x := by
  simp only [eval, mul]
  linear_combination
    (-(q.linear * r.square + q.square * r.linear) + (1 - x) * (q.square * r.square)) * hx

private def Quadratic.trace {R : Type} [Ring R] (q : Quadratic R) : R :=
  3 * q.constant - q.linear + 5 * q.square

private def Quadratic.pairSum {R : Type} [Ring R] (q : Quadratic R) : R :=
  let ⟨a, b, c⟩ := q
  3 * a ^ 2 - 2 * a * b + 10 * a * c - 2 * b ^ 2 - b * c + 6 * c ^ 2

/-- The determinant of multiplication by the quadratic in the basis `1, x, x²`. -/
private def Quadratic.norm {R : Type} [Ring R] (q : Quadratic R) : R :=
  let ⟨a, b, c⟩ := q
  a * ((a + 2 * c) * (a - b + 3 * c) - (b - c) * (2 * b - c)) -
    c * (b * (a - b + 3 * c) - c * (2 * b - c)) +
    (b - c) * (b * (b - c) - c * (a + 2 * c))

private def Quadratic.radicand {R : Type} [Ring R] (q : Quadratic R) : Quadratic R :=
  ((⟨-35 - 4 * q.constant, -57 - 4 * q.linear, 75 - 4 * q.square⟩ : Quadratic R).mul q).mul
    ⟨4, 0, -1⟩

private theorem Quadratic.eval_radicand {q : Quadratic ℝ} {x : ℝ}
    (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
    q.radicand.eval x = (75 * x ^ 2 - 57 * x - 35 - 4 * q.eval x) * q.eval x * (4 - x ^ 2) := by
  rw [radicand, eval_mul hx, eval_mul hx]
  simp only [eval]
  ring

private theorem root_power_sums {x₁ x₂ x₃ : ℝ}
    (hd₂ : x₂ ≠ x₁) (hd₃ : x₃ ≠ x₁) (hd₃₂ : x₃ ≠ x₂)
    (hc₁ : x₁ ^ 3 + x₁ ^ 2 - 2 * x₁ - 1 = 0)
    (hc₂ : x₂ ^ 3 + x₂ ^ 2 - 2 * x₂ - 1 = 0)
    (hc₃ : x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ - 1 = 0) :
    x₁ + x₂ + x₃ = -1 ∧ x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 5 ∧
      x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 = -4 ∧ x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 = 13 := by
  have h₂ : x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + x₂ + x₁ - 2 = 0 := by
    have he : (x₂ - x₁) * (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + x₂ + x₁ - 2) = 0 := by
      linear_combination hc₂ - hc₁
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd₂)
  have h₃ : x₃ ^ 2 + x₃ * x₁ + x₁ ^ 2 + x₃ + x₁ - 2 = 0 := by
    have he : (x₃ - x₁) * (x₃ ^ 2 + x₃ * x₁ + x₁ ^ 2 + x₃ + x₁ - 2) = 0 := by
      linear_combination hc₃ - hc₁
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd₃)
  have hsum : x₁ + x₂ + x₃ = -1 := by
    have he : (x₃ - x₂) * (x₁ + x₂ + x₃ + 1) = 0 := by
      linear_combination h₃ - h₂
    linarith only [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd₃₂)]
  have hpair : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -2 := by
    linear_combination (x₁ + x₂) * hsum - h₂
  have hpow₂ : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 5 := by
    linear_combination (x₁ + x₂ + x₃ - 1) * hsum - 2 * hpair
  have hpow₃ : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 = -4 := by
    linear_combination hc₁ + hc₂ + hc₃ - hpow₂ + 2 * hsum
  refine ⟨hsum, hpow₂, hpow₃, ?_⟩
  linear_combination x₁ * hc₁ + x₂ * hc₂ + x₃ * hc₃ - hpow₃ + 2 * hpow₂ + hsum

private theorem Quadratic.trace_eq {x₁ x₂ x₃ : ℝ} (q : Quadratic ℝ)
    (h₁ : x₁ + x₂ + x₃ = -1) (h₂ : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 5) :
    q.trace = q.eval x₁ + q.eval x₂ + q.eval x₃ := by
  simp only [trace, eval]
  linear_combination -q.linear * h₁ - q.square * h₂

private theorem Quadratic.pairSum_norm_eq {x₁ x₂ x₃ : ℝ} (q : Quadratic ℝ)
    (h₁ : x₁ + x₂ + x₃ = -1) (h₂ : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 5)
    (hc₁ : x₁ ^ 3 + x₁ ^ 2 - 2 * x₁ - 1 = 0)
    (hc₂ : x₂ ^ 3 + x₂ ^ 2 - 2 * x₂ - 1 = 0)
    (hc₃ : x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ - 1 = 0) :
    q.pairSum = q.eval x₁ * q.eval x₂ + q.eval x₁ * q.eval x₃ + q.eval x₂ * q.eval x₃ ∧
      q.norm = q.eval x₁ * q.eval x₂ * q.eval x₃ := by
  have htr := q.trace_eq h₁ h₂
  have hsq : (q.mul q).trace = q.eval x₁ ^ 2 + q.eval x₂ ^ 2 + q.eval x₃ ^ 2 := by
    rw [Quadratic.trace_eq _ h₁ h₂, eval_mul hc₁, eval_mul hc₂, eval_mul hc₃]
    ring
  have hcube :
      ((q.mul q).mul q).trace = q.eval x₁ ^ 3 + q.eval x₂ ^ 3 + q.eval x₃ ^ 3 := by
    rw [Quadratic.trace_eq _ h₁ h₂, eval_mul hc₁, eval_mul hc₂, eval_mul hc₃,
      eval_mul hc₁, eval_mul hc₂, eval_mul hc₃]
    ring
  have hpair : 2 * q.pairSum = q.trace ^ 2 - (q.mul q).trace := by
    cases q
    simp only [pairSum, trace, mul]
    ring
  have hnorm : 6 * q.norm =
      q.trace ^ 3 - 3 * q.trace * (q.mul q).trace + 2 * ((q.mul q).mul q).trace := by
    cases q
    simp only [norm, trace, mul]
    ring
  rw [htr, hsq] at hpair
  rw [htr, hsq, hcube] at hnorm
  constructor
  · linear_combination hpair / 2
  · linear_combination hnorm / 6

private theorem dual_basis {x₁ x₂ x₃ : ℝ} (q : Quadratic ℝ)
    (h₁ : x₁ + x₂ + x₃ = -1) (h₂ : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 5)
    (h₃ : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 = -4) (h₄ : x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 = 13) :
    7 * q.constant = (7 - x₁ - 3 * x₁ ^ 2) * q.eval x₁ +
      (7 - x₂ - 3 * x₂ ^ 2) * q.eval x₂ + (7 - x₃ - 3 * x₃ ^ 2) * q.eval x₃ ∧
    7 * q.linear = (-1 + 2 * x₁ + x₁ ^ 2) * q.eval x₁ +
      (-1 + 2 * x₂ + x₂ ^ 2) * q.eval x₂ + (-1 + 2 * x₃ + x₃ ^ 2) * q.eval x₃ ∧
    7 * q.square = (-3 + x₁ + 2 * x₁ ^ 2) * q.eval x₁ +
      (-3 + x₂ + 2 * x₂ ^ 2) * q.eval x₂ + (-3 + x₃ + 2 * x₃ ^ 2) * q.eval x₃ := by
  simp only [Quadratic.eval]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (q.constant - 7 * q.linear) * h₁ +
      (3 * q.constant + q.linear - 7 * q.square) * h₂ +
      (3 * q.linear + q.square) * h₃ + 3 * q.square * h₄
  · linear_combination (-2 * q.constant + q.linear) * h₁ +
      (-q.constant - 2 * q.linear + q.square) * h₂ +
      (-q.linear - 2 * q.square) * h₃ - q.square * h₄
  · linear_combination (-q.constant + 3 * q.linear) * h₁ +
      (-2 * q.constant - q.linear + 3 * q.square) * h₂ +
      (-2 * q.linear - q.square) * h₃ - 2 * q.square * h₄

private theorem sq_bounds {x l u : ℝ} (hl₀ : 0 ≤ l) (hl : l < x) (hu : x < u) :
    l ^ 2 < x ^ 2 ∧ x ^ 2 < u ^ 2 := by
  have h₁ := mul_pos (sub_pos.mpr hl) (show 0 < x + l by linarith)
  have h₂ := mul_pos (sub_pos.mpr hu) (show 0 < u + x by linarith)
  constructor <;> nlinarith only [h₁, h₂]

private theorem mul_bounds {w x : ℝ} (l u h : ℝ) (hl : l ≤ 0) (hu : 0 ≤ u)
    (hw : l ≤ w ∧ w ≤ u) (hx₀ : 0 ≤ x) (hx : x ≤ h) :
    l * h ≤ w * x ∧ w * x ≤ u * h :=
  ⟨(mul_le_mul_of_nonpos_left hx hl).trans (mul_le_mul_of_nonneg_right hw.1 hx₀),
    (mul_le_mul_of_nonneg_right hw.2 hx₀).trans (mul_le_mul_of_nonneg_left hx hu)⟩

private theorem coefficient_bounds {x₁ x₂ x₃ : ℝ} (q : Quadratic ℝ)
    (hx₁ : 1246979 / 1000000 < x₁ ∧ x₁ < 1246980 / 1000000)
    (hx₂ : -445042 / 1000000 < x₂ ∧ x₂ < -445041 / 1000000)
    (hx₃ : -1801938 / 1000000 < x₃ ∧ x₃ < -1801937 / 1000000)
    (h₁ : x₁ + x₂ + x₃ = -1) (h₂ : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 5)
    (h₃ : x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 = -4) (h₄ : x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 = 13)
    (hm₁ : 0 < q.eval x₁) (hu₁ : q.eval x₁ ≤ (75 * x₁ ^ 2 - 57 * x₁ - 35) / 4)
    (hm₂ : 0 < q.eval x₂) (hu₂ : q.eval x₂ ≤ (75 * x₂ ^ 2 - 57 * x₂ - 35) / 4)
    (hm₃ : 0 < q.eval x₃) (hu₃ : q.eval x₃ ≤ (75 * x₃ ^ 2 - 57 * x₃ - 35) / 4) :
    (-11 < q.constant ∧ q.constant < 2) ∧
      (-16 < q.linear ∧ q.linear < 2) ∧ (-1 < q.square ∧ q.square < 20) := by
  have hs₁ := sq_bounds (by norm_num) hx₁.1 hx₁.2
  have hs₂ := sq_bounds
    (l := 445041 / 1000000) (x := -x₂) (u := 445042 / 1000000)
    (by norm_num) (by linarith only [hx₂.2]) (by linarith only [hx₂.1])
  have hs₃ := sq_bounds
    (l := 1801937 / 1000000) (x := -x₃) (u := 1801938 / 1000000)
    (by norm_num) (by linarith only [hx₃.2]) (by linarith only [hx₃.1])
  rw [neg_sq] at hs₂ hs₃
  have hm₁' : q.eval x₁ ≤ 2.64 := by nlinarith only [hu₁, hs₁.2, hx₁.1]
  have hm₂' : q.eval x₂ ≤ 1.31 := by nlinarith only [hu₂, hs₂.2, hx₂.1]
  have hm₃' : q.eval x₃ ≤ 77.81 := by nlinarith only [hu₃, hs₃.2, hx₃.1]
  obtain ⟨ha, hb, hc⟩ := dual_basis q h₁ h₂ h₃ h₄
  have ha₁ := mul_bounds (w := 7 - x₁ - 3 * x₁ ^ 2) 0 1.09 2.64 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₁.2, hs₁.2], by nlinarith only [hx₁.1, hs₁.1]⟩ hm₁.le hm₁'
  have ha₂ := mul_bounds (w := 7 - x₂ - 3 * x₂ ^ 2) 0 6.86 1.31 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₂.2, hs₂.2], by nlinarith only [hx₂.1, hs₂.1]⟩ hm₂.le hm₂'
  have ha₃ := mul_bounds (w := 7 - x₃ - 3 * x₃ ^ 2) (-0.94) 0 77.81 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₃.2, hs₃.2], by nlinarith only [hx₃.1, hs₃.1]⟩ hm₃.le hm₃'
  have hb₁ := mul_bounds (w := -1 + 2 * x₁ + x₁ ^ 2) 0 3.05 2.64 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₁.1, hs₁.1], by nlinarith only [hx₁.2, hs₁.2]⟩ hm₁.le hm₁'
  have hb₂ := mul_bounds (w := -1 + 2 * x₂ + x₂ ^ 2) (-1.70) 0 1.31 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₂.1, hs₂.1], by nlinarith only [hx₂.2, hs₂.2]⟩ hm₂.le hm₂'
  have hb₃ := mul_bounds (w := -1 + 2 * x₃ + x₃ ^ 2) (-1.36) 0 77.81 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₃.1, hs₃.1], by nlinarith only [hx₃.2, hs₃.2]⟩ hm₃.le hm₃'
  have hc₁ := mul_bounds (w := -3 + x₁ + 2 * x₁ ^ 2) 0 1.36 2.64 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₁.1, hs₁.1], by nlinarith only [hx₁.2, hs₁.2]⟩ hm₁.le hm₁'
  have hc₂ := mul_bounds (w := -3 + x₂ + 2 * x₂ ^ 2) (-3.05) 0 1.31 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₂.1, hs₂.1], by nlinarith only [hx₂.2, hs₂.2]⟩ hm₂.le hm₂'
  have hc₃ := mul_bounds (w := -3 + x₃ + 2 * x₃ ^ 2) 0 1.70 77.81 (by norm_num) (by norm_num)
    ⟨by nlinarith only [hx₃.1, hs₃.1], by nlinarith only [hx₃.2, hs₃.2]⟩ hm₃.le hm₃'
  exact ⟨⟨by linarith only [ha, ha₁.1, ha₂.1, ha₃.1], by linarith only [ha, ha₁.2, ha₂.2, ha₃.2]⟩,
    ⟨by linarith only [hb, hb₁.1, hb₂.1, hb₃.1], by linarith only [hb, hb₁.2, hb₂.2, hb₃.2]⟩,
    ⟨by linarith only [hc, hc₁.1, hc₂.1, hc₃.1], by linarith only [hc, hc₁.2, hc₂.2, hc₃.2]⟩⟩

private def Quadratic.toReal (q : Quadratic ℤ) : Quadratic ℝ :=
  ⟨q.constant, q.linear, q.square⟩

private def Quadratic.sample (q : Quadratic ℤ) (k : ℤ) : ℤ :=
  q.constant * 1000000 ^ 2 + q.linear * k * 1000000 + q.square * k ^ 2

/-- Necessary tests at the left endpoint of an interval of width one millionth.
Both inequalities are scaled by the square of the endpoint denominator. -/
private def Quadratic.admissibleAt (q : Quadratic ℤ) (k : ℤ) : Prop :=
  -100000000 < q.sample k ∧
    4 * q.sample k - (⟨-35, -57, 75⟩ : Quadratic ℤ).sample k ≤ 1000000000

private instance (q : Quadratic ℤ) (k : ℤ) : Decidable (q.admissibleAt k) := by
  unfold Quadratic.admissibleAt
  infer_instance

private theorem Quadratic.sample_eq (q : Quadratic ℤ) (k : ℤ) :
    (q.sample k : ℝ) = 1000000 ^ 2 * q.toReal.eval ((k : ℝ) / 1000000) := by
  simp only [sample, toReal, eval]
  push_cast
  ring

private theorem Quadratic.admissibleAt_of_bounds (q : Quadratic ℤ) (k : ℤ) {x : ℝ}
    (hk : -2 ≤ (k : ℝ) / 1000000 ∧ (k : ℝ) / 1000000 ≤ 2)
    (hx : (k : ℝ) / 1000000 < x ∧ x < ((k : ℝ) + 1) / 1000000)
    (hx' : -2 ≤ x ∧ x ≤ 2)
    (hb : -15 ≤ q.toReal.linear ∧ q.toReal.linear ≤ 1)
    (hc : 0 ≤ q.toReal.square ∧ q.toReal.square ≤ 19)
    (hm : 0 < q.toReal.eval x) (hu : q.toReal.eval x ≤ (75 * x ^ 2 - 57 * x - 35) / 4) :
    q.admissibleAt k := by
  let r : ℝ := (k : ℝ) / 1000000
  let e := x - r
  have he₀ : 0 ≤ e := by dsimp [e, r]; linarith only [hx.1]
  have he : e ≤ 1 / 1000000 := by dsimp [e, r]; linarith only [hx.2]
  have hr : -4 ≤ x + r ∧ x + r ≤ 4 := by
    dsimp [r]
    exact ⟨by linarith only [hx'.1, hk.1], by linarith only [hx'.2, hk.2]⟩
  have hcr := mul_bounds (-4) 4 19 (by norm_num) (by norm_num) hr hc.1 hc.2
  have hme := mul_bounds (-91) 91 (1 / 1000000) (by norm_num) (by norm_num)
    (w := q.toReal.linear + q.toReal.square * (x + r))
    ⟨by linarith only [hcr.1, hb.1], by linarith only [hcr.2, hb.2]⟩ he₀ he
  have hfe := mul_bounds (-357) 357 (1 / 1000000) (by norm_num) (by norm_num)
    (w := 75 * (x + r) - 57)
    ⟨by linarith only [hr.1], by linarith only [hr.2]⟩ he₀ he
  rw [show (q.toReal.linear + q.toReal.square * (x + r)) * e =
      q.toReal.eval x - q.toReal.eval r by simp only [eval, e]; ring] at hme
  rw [show (75 * (x + r) - 57) * e =
      (75 * x ^ 2 - 57 * x - 35) - (75 * r ^ 2 - 57 * r - 35) by dsimp [e]; ring] at hfe
  unfold admissibleAt
  constructor
  · exact_mod_cast (show (-100000000 : ℝ) < (q.sample k : ℝ) by
      rw [q.sample_eq]
      exact (show _ < 1000000 ^ 2 * q.toReal.eval r by linarith only [hme.2, hm]))
  · exact_mod_cast (show 4 * (q.sample k : ℝ) -
        ((⟨-35, -57, 75⟩ : Quadratic ℤ).sample k : ℝ) ≤ 1000000000 by
      rw [q.sample_eq, Quadratic.sample_eq]
      change 4 * (1000000 ^ 2 * q.toReal.eval r) -
        1000000 ^ 2 * (⟨-35, -57, 75⟩ : Quadratic ℤ).toReal.eval r ≤ 1000000000
      rw [show (⟨-35, -57, 75⟩ : Quadratic ℤ).toReal.eval r = 75 * r ^ 2 - 57 * r - 35 by
        simp only [toReal, eval, Int.cast_neg, Int.cast_ofNat]
        ring]
      linarith only [hme.1, hfe.2, hu])

private theorem Quadratic.radicand_toReal (q : Quadratic ℤ) :
    q.radicand.toReal = q.toReal.radicand := by
  cases q
  simp only [toReal, radicand, mul]
  push_cast
  rfl

private theorem Quadratic.trace_toReal (q : Quadratic ℤ) :
    q.toReal.trace = q.trace := by
  simp only [trace, toReal]
  push_cast
  rfl

private theorem Quadratic.pairSum_toReal (q : Quadratic ℤ) :
    q.toReal.pairSum = q.pairSum := by
  cases q
  simp only [pairSum, toReal]
  push_cast
  rfl

private theorem Quadratic.norm_toReal (q : Quadratic ℤ) :
    q.toReal.norm = q.norm := by
  cases q
  simp only [norm, toReal]
  push_cast
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction checks the admissibility tests and norms throughout the 4080-element box.
/-- Among the admissible coefficients, a square norm forces a single trace, pair sum,
and norm. -/
private theorem square_norm_in_box :
    ∀ (i : Fin 12) (j : Fin 17) (k : Fin 20),
      let q : Quadratic ℤ := ⟨(i.val : ℤ) - 10, (j.val : ℤ) - 15, k.val⟩
      q.constant ≠ 0 ∨ q.linear ≠ 0 ∨ q.square ≠ 0 →
      q.admissibleAt 1246979 → q.admissibleAt (-445042) → q.admissibleAt (-1801938) →
      Int.sqrt q.radicand.norm * Int.sqrt q.radicand.norm = q.radicand.norm →
      q.radicand.trace = 2457 ∧ q.radicand.pairSum = 55664 ∧ q.radicand.norm = 247009 := by
  decide +kernel

private theorem trace_obstruction (t : ℤ) :
    ((t ^ 2 - 2457) ^ 2 - 4 * 55664) ^ 2 ≠ 64 * 247009 * t ^ 2 := by
  intro ht
  have h := congrArg (Int.cast : ℤ → ZMod 13) ht
  push_cast at h
  exact (show ∀ u : ZMod 13, ((u ^ 2 - 2457) ^ 2 - 4 * 55664) ^ 2 ≠
    64 * 247009 * u ^ 2 by decide) (t : ZMod 13) h

/-- Quadratics with rational coefficients have rational trace and norm across the three
distinct roots of the order-seven cubic. -/
theorem exists_rat_trace_norm {x₁ x₂ x₃ : ℝ}
    (hd₂ : x₂ ≠ x₁) (hd₃ : x₃ ≠ x₁) (hd₃₂ : x₃ ≠ x₂)
    (hc₁ : x₁ ^ 3 + x₁ ^ 2 - 2 * x₁ - 1 = 0)
    (hc₂ : x₂ ^ 3 + x₂ ^ 2 - 2 * x₂ - 1 = 0)
    (hc₃ : x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ - 1 = 0)
    (a b c : ℚ) :
    let q (x : ℝ) := (a : ℝ) + b * x + c * x ^ 2
    ∃ t n : ℚ, q x₁ + q x₂ + q x₃ = t ∧ q x₁ * q x₂ * q x₃ = n := by
  obtain ⟨hs₁, hs₂, _, _⟩ := root_power_sums hd₂ hd₃ hd₃₂ hc₁ hc₂ hc₃
  let q : Quadratic ℝ := ⟨a, b, c⟩
  let r : Quadratic ℚ := ⟨a, b, c⟩
  refine ⟨r.trace, r.norm, ?_, ?_⟩
  · have h : (r.trace : ℝ) = q.trace := by
      simp only [q, r, Quadratic.trace]
      push_cast
      rfl
    rw [h, q.trace_eq hs₁ hs₂]
    rfl
  · have h : (r.norm : ℝ) = q.norm := by
      simp only [q, r, Quadratic.norm]
      push_cast
      rfl
    rw [h, (q.pairSum_norm_eq hs₁ hs₂ hc₁ hc₂ hc₃).2]
    rfl

/-- The double-contact radicand at the proposed order-seven radius has no square root
with integral trace and norm in the three real embeddings. -/
theorem no_integral_trace_norm_of_box
    {x₁ x₂ x₃ : ℝ}
    (hx₁ : 1246979 / 1000000 < x₁ ∧ x₁ < 1246980 / 1000000)
    (hx₂ : -445042 / 1000000 < x₂ ∧ x₂ < -445041 / 1000000)
    (hx₃ : -1801938 / 1000000 < x₃ ∧ x₃ < -1801937 / 1000000)
    (hc₁ : x₁ ^ 3 + x₁ ^ 2 - 2 * x₁ - 1 = 0)
    (hc₂ : x₂ ^ 3 + x₂ ^ 2 - 2 * x₂ - 1 = 0)
    (hc₃ : x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ - 1 = 0)
    (a b c : ℤ) :
    let m (x : ℝ) := (a : ℝ) + b * x + c * x ^ 2
    let f (x : ℝ) := 75 * x ^ 2 - 57 * x - 35
    let D (x : ℝ) := (f x - 4 * m x) * m x * (4 - x ^ 2)
    0 < m x₁ → m x₁ ≤ f x₁ / 4 →
    0 < m x₂ → m x₂ ≤ f x₂ / 4 →
    0 < m x₃ → m x₃ ≤ f x₃ / 4 →
    ¬ ∃ (y₁ y₂ y₃ : ℝ) (t n : ℤ),
      y₁ ^ 2 = D x₁ ∧ y₂ ^ 2 = D x₂ ∧ y₃ ^ 2 = D x₃ ∧
        y₁ + y₂ + y₃ = t ∧ y₁ * y₂ * y₃ = n := by
  dsimp only
  intro hm₁ hu₁ hm₂ hu₂ hm₃ hu₃
  rintro ⟨y₁, y₂, y₃, t, n, hy₁, hy₂, hy₃, ht, hn⟩
  have hd₂ : x₂ ≠ x₁ := by linarith only [hx₁.1, hx₂.2]
  have hd₃ : x₃ ≠ x₁ := by linarith only [hx₁.1, hx₃.2]
  have hd₃₂ : x₃ ≠ x₂ := by linarith only [hx₂.1, hx₃.2]
  obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := root_power_sums hd₂ hd₃ hd₃₂ hc₁ hc₂ hc₃
  let q : Quadratic ℤ := ⟨a, b, c⟩
  have hbds := coefficient_bounds q.toReal hx₁ hx₂ hx₃ hs₁ hs₂ hs₃ hs₄ hm₁ hu₁ hm₂ hu₂ hm₃ hu₃
  change (-11 < (a : ℝ) ∧ (a : ℝ) < 2) ∧
    (-16 < (b : ℝ) ∧ (b : ℝ) < 2) ∧ (-1 < (c : ℝ) ∧ (c : ℝ) < 20) at hbds
  have hbdsZ : (-11 < a ∧ a < 2) ∧ (-16 < b ∧ b < 2) ∧ (-1 < c ∧ c < 20) := by
    exact_mod_cast hbds
  have hbr : (-15 : ℝ) ≤ q.toReal.linear ∧ q.toReal.linear ≤ 1 := by
    change (-15 : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1
    exact_mod_cast (show -15 ≤ b ∧ b ≤ 1 by omega)
  have hcr : 0 ≤ q.toReal.square ∧ q.toReal.square ≤ 19 := by
    change 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 19
    exact_mod_cast (show 0 ≤ c ∧ c ≤ 19 by omega)
  have had₁ := q.admissibleAt_of_bounds 1246979 (by norm_num) (by norm_num at hx₁ ⊢; exact hx₁)
    ⟨by linarith only [hx₁.1], by linarith only [hx₁.2]⟩ hbr hcr hm₁ hu₁
  have had₂ := q.admissibleAt_of_bounds (-445042) (by norm_num) (by norm_num at hx₂ ⊢; exact hx₂)
    ⟨by linarith only [hx₂.1], by linarith only [hx₂.2]⟩ hbr hcr hm₂ hu₂
  have had₃ := q.admissibleAt_of_bounds (-1801938) (by norm_num) (by norm_num at hx₃ ⊢; exact hx₃)
    ⟨by linarith only [hx₃.1], by linarith only [hx₃.2]⟩ hbr hcr hm₃ hu₃
  have hq₀ : q.constant ≠ 0 ∨ q.linear ≠ 0 ∨ q.square ≠ 0 := by
    change a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
    by_contra! h
    simp [h.1, h.2.1, h.2.2] at hm₁
  let i : Fin 12 := ⟨(a + 10).toNat, by omega⟩
  let j : Fin 17 := ⟨(b + 15).toNat, by omega⟩
  let k : Fin 20 := ⟨c.toNat, by omega⟩
  have hi : (i.val : ℤ) - 10 = a := by dsimp [i]; omega
  have hj : (j.val : ℤ) - 15 = b := by dsimp [j]; omega
  have hk : (k.val : ℤ) = c := by dsimp [k]; omega
  have hfin := square_norm_in_box i j k
  dsimp only at hfin
  simp only [hi, hj, hk] at hfin
  have htrace := q.toReal.radicand.trace_eq hs₁ hs₂
  obtain ⟨hpair, hnorm⟩ := q.toReal.radicand.pairSum_norm_eq hs₁ hs₂ hc₁ hc₂ hc₃
  rw [← q.radicand_toReal, q.radicand.trace_toReal] at htrace
  rw [← q.radicand_toReal, q.radicand.pairSum_toReal] at hpair
  rw [← q.radicand_toReal, q.radicand.norm_toReal] at hnorm
  have he₁ : q.radicand.toReal.eval x₁ = y₁ ^ 2 := by
    rw [q.radicand_toReal, Quadratic.eval_radicand hc₁]
    exact hy₁.symm
  have he₂ : q.radicand.toReal.eval x₂ = y₂ ^ 2 := by
    rw [q.radicand_toReal, Quadratic.eval_radicand hc₂]
    exact hy₂.symm
  have he₃ : q.radicand.toReal.eval x₃ = y₃ ^ 2 := by
    rw [q.radicand_toReal, Quadratic.eval_radicand hc₃]
    exact hy₃.symm
  rw [he₁, he₂, he₃] at htrace hpair hnorm
  have hsq : n * n = q.radicand.norm := by
    exact_mod_cast (calc
      (n : ℝ) * (n : ℝ) = (y₁ * y₂ * y₃) * (y₁ * y₂ * y₃) := by rw [hn]
      _ = y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2 := by ring
      _ = (q.radicand.norm : ℝ) := hnorm.symm)
  obtain ⟨hu, hp, hN⟩ := hfin hq₀ had₁ had₂ had₃
    ((Int.exists_mul_self _).mp ⟨n, hsq⟩)
  rw [hu] at htrace
  rw [hp] at hpair
  rw [hN] at hnorm
  have hpoly :
      (((y₁ + y₂ + y₃) ^ 2 - (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2)) ^ 2 -
        4 * (y₁ ^ 2 * y₂ ^ 2 + y₁ ^ 2 * y₃ ^ 2 + y₂ ^ 2 * y₃ ^ 2)) ^ 2 =
        64 * (y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2) * (y₁ + y₂ + y₃) ^ 2 := by ring
  rw [ht, ← htrace, ← hpair, ← hnorm] at hpoly
  exact trace_obstruction t (by exact_mod_cast hpoly)

end TDCSG.Seven

end
