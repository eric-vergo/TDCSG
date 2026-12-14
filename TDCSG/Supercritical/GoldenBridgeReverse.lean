/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenBridgeBasic

/-!
# Two short edges replace a long decagonal edge at every radius
-/

@[expose] public section

open Complex Metric
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Supercritical.GoldenBridge

variable {z p q : ℂ} {R : ℝ} {i : ℕ} {P : ℂ → Prop}

/-- A long edge in the closed ball can be replaced by two short edges
whose intermediate vertex lies strictly inside the ball. -/
def Subdivision : Prop :=
  ∀ {z p q : ℂ} {R : ℝ} {i : ℕ},
    p ∈ closedBall z R → q ∈ closedBall z R → q = p + step i →
    ∃ j k : ℕ, p + 2 * η ^ j ∈ ball z R ∧ q = p + 2 * η ^ j + 2 * η ^ k

/-- The short directions on either side sum to the long displacement. -/
theorem step_eq_add (j : ℕ) : step j = 2 * η ^ (j + 1) + 2 * η ^ (j + 9) := by
  have h : η + η ^ 9 = (φ : ℂ) := by
    rw [← conj_η, Complex.add_conj, re_η]
    push_cast
    ring
  rw [step, pow_succ, pow_add]
  linear_combination -2 * η ^ j * h

private theorem sum_sq (p z a b : ℂ) :
    dist (p + a) z ^ 2 + dist (p + b) z ^ 2 + ‖a + b‖ ^ 2 =
    dist p z ^ 2 + dist (p + (a + b)) z ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [dist_eq_norm, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, add_re, add_im]
  ring

/-- One of the two orders gives a strict intermediate point, even for endpoints on the rim. -/
theorem subdivide (hp : p ∈ closedBall z R) (hq : q ∈ closedBall z R)
    (he : q = p + step i) :
    ∃ j k : ℕ, p + 2 * η ^ j ∈ ball z R ∧ q = p + 2 * η ^ j + 2 * η ^ k := by
  let a := 2 * η ^ (i + 1)
  let b := 2 * η ^ (i + 9)
  have hab : a + b = step i := (step_eq_add i).symm
  have ha : ‖a‖ = 2 := by simp [a, norm_pow, norm_η]
  have hb : ‖b‖ = 2 := by simp [b, norm_pow, norm_η]
  have hi : ‖step i‖ = 2 * φ := by
    rw [step, norm_mul, norm_pow, norm_η, one_pow, mul_one, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos, Complex.norm_ofNat]
  have hs := sum_sq p z a b
  rw [hab, ← he, ha, hb, hi] at hs
  have hp' := (sq_le_sq₀ dist_nonneg (dist_nonneg.trans (mem_closedBall.mp hp))).mpr
    (mem_closedBall.mp hp)
  have hq' := (sq_le_sq₀ dist_nonneg (dist_nonneg.trans (mem_closedBall.mp hq))).mpr
    (mem_closedBall.mp hq)
  rw [he, ← hab]
  rcases lt_or_ge (dist (p + a) z) R with h | h
  · exact ⟨i + 1, i + 9, mem_ball.mpr h, (add_assoc p a b).symm⟩
  refine ⟨i + 9, i + 1, mem_ball.mpr ?_, ?_⟩
  · have hR := dist_nonneg.trans (mem_closedBall.mp hp)
    change dist (p + b) z < R
    by_contra! h'
    linarith only [hs, hp', hq', pow_le_pow_left₀ hR h 2, pow_le_pow_left₀ hR h' 2,
      Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  · change p + (a + b) = p + b + a
    abel

/-- Subdivision works without a lower bound on the radius. -/
theorem subdivision : Subdivision := fun hp hq he ↦ subdivide hp hq he

end TDCSG.Supercritical.GoldenBridge
