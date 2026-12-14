/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Ten

/-!
# Transport across a short decagonal edge by long edges
-/

@[expose] public section

open Complex Metric
open scoped Real goldenRatio

namespace TDCSG.Supercritical.GoldenBridge

/-- The counterclockwise tenth root. -/
noncomputable def η : ℂ := exp (2 * π * I / 10)

/-- A vertex of the closed ball incident to a long edge. -/
def Active (z : ℂ) (R : ℝ) (p : ℂ) : Prop :=
  p ∈ closedBall z R ∧ ∃ j : ℕ, p + 2 * (φ : ℂ) * η ^ j ∈ closedBall z R

theorem norm_η : ‖η‖ = 1 := by
  rw [η, show 2 * π * I / 10 = ((π / 5 : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

theorem η_pow_five : η ^ 5 = -1 := by
  rw [η, ← exp_nat_mul, show ((5 : ℕ) : ℂ) * (2 * π * I / 10) = π * I by
    push_cast; ring, exp_pi_mul_I]

theorem η_pow_ten : η ^ 10 = 1 := by
  rw [show 10 = 5 * 2 by decide, pow_mul, η_pow_five]
  norm_num

theorem η_pow_mod (i : ℕ) : η ^ (i % 10) = η ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i 10, pow_add, pow_mul, η_pow_ten, one_pow, mul_one]

theorem η_sq : η ^ 2 = Five.zeta := by
  rw [η, ← exp_nat_mul, Five.zeta]
  push_cast
  congr 1
  ring

theorem conj_η : (starRingEnd ℂ) η = η ^ 9 := by
  rw [η, ← exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
  rw [show (2 * π * -I / 10 : ℂ) = -(2 * π * I / 10) by ring, exp_neg]
  change η⁻¹ = η ^ 9
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', η_pow_ten])

theorem re_η : η.re = φ / 2 := by
  rw [η, Ten.exp_two_pi_I_div_ten, neg_re, Five.re_zeta_pow_three]
  ring

/-- Vertical component of the long step at angle π/5. -/
noncomputable def height : ℝ := 2 * φ * η.im

theorem height_pos : 0 < height := by
  have hi : 0 < η.im := by
    rw [η, show 2 * π * I / 10 = ((π / 5 : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact mul_pos (mul_pos (by norm_num) Real.goldenRatio_pos) hi

theorem height_sq : height ^ 2 = φ + 2 := by
  have h : η.re ^ 2 + η.im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← normSq_apply, normSq_eq_norm_sq, norm_η, one_pow]
  rw [re_η] at h
  rw [height]
  linear_combination 4 * φ ^ 2 * h - (φ ^ 2 + φ - 2) * Real.goldenRatio_sq

/-- Cartesian coordinates with the vertical unit scaled to the first step. -/
noncomputable def point (x y : ℝ) : ℂ := ⟨x, height * y⟩

/-- The long displacement of index j. -/
noncomputable def step (j : ℕ) : ℂ := 2 * (φ : ℂ) * η ^ j

theorem step_add_five (j : ℕ) : step (j + 5) = -step j := by
  simp only [step, pow_add, η_pow_five, mul_neg, mul_one]

theorem step_zero : step 0 = point (2 * φ) 0 := by
  apply Complex.ext <;> norm_num [step, point]

theorem step_one : step 1 = point (φ + 1) 1 := by
  apply Complex.ext <;> norm_num [step, point, height, re_η]
  nlinarith only [Real.goldenRatio_sq, show (1 + √5) / 2 = φ from rfl]

theorem step_two : step 2 = point 1 φ := by
  have hi : Five.zeta.im = φ * η.im := by
    rw [← η_sq, pow_two, mul_im, re_η]
    ring
  apply Complex.ext <;> norm_num [step, point, height, η_sq, Five.re_zeta, hi]
  · nlinarith only [Real.goldenRatio_sq, show (1 + √5) / 2 = φ from rfl]
  · ring

theorem step_three : step 3 = point (-1) φ := by
  have h : step 3 = -(starRingEnd ℂ) (step 2) := by
    rw [step, step, η_sq, show η ^ 3 = η ^ 2 * η from pow_succ η 2,
      η_sq, η, Ten.exp_two_pi_I_div_ten, map_mul, map_mul, map_ofNat, conj_ofReal,
      Five.conj_zeta]
    ring
  rw [h, step_two]
  apply Complex.ext <;> simp [point]

theorem step_four : step 4 = point (-(φ + 1)) 1 := by
  have h : step 4 = -(starRingEnd ℂ) (step 1) := by
    rw [step, step, pow_one, map_mul, map_mul, map_ofNat, conj_ofReal, conj_η,
      show η ^ 9 = η ^ 4 * η ^ 5 from pow_add η 4 5, η_pow_five]
    ring
  rw [h, step_one]
  apply Complex.ext <;> simp [point]

/-- A predicate transported along all legal long edges also crosses each
short edge between active vertices. -/
def Transport : Prop :=
  ∀ {z p q : ℂ} {R : ℝ} {i : ℕ} {P : ℂ → Prop},
    2 * √(4 - √5) ≤ R →
    Active z R p → Active z R q → q = p + 2 * η ^ i →
    (∀ (u : ℂ) (j : ℕ), u ∈ closedBall z R →
      u + 2 * (φ : ℂ) * η ^ j ∈ closedBall z R → P u → P (u + 2 * (φ : ℂ) * η ^ j)) →
    P p → P q

end TDCSG.Supercritical.GoldenBridge
