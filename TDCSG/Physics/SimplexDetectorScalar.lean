/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scalar certificates for simultaneous positive detectors

The two real coordinates of the scaled correct-label error are `axis` and `planar`.
The certificate supports their feasible region at the proposed minimizer and
bounds the squared error at every other label.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.Holography.SimplexDetector

/-- Axial component of the correct-label error, scaled by the number of labels. -/
def axis (k a b t : ℝ) := k * a - t * b

/-- Component along the selected simplex vector, with the same scaling. -/
def planar (k a b t y : ℝ) := (k + 1 - y) * b - t * a

/-- Squared norm of the scaled error on a wrong label. -/
def wrong (k a b t y : ℝ) :=
  (axis k a b t / k) ^ 2 + (t * a - y * b / k) ^ 2 +
    ((k - y) / (k - 1) * b) ^ 2 * (1 - 1 / k ^ 2)

/-- Feasible entries, a supporting linear functional and control of wrong labels.
The optimum squared error is `D / (k + 1) ^ 2`. -/
structure Certificate (k a b t y D : ℝ) : Prop where
  parabola : t ^ 2 ≤ y
  cap : y ≤ k
  size : axis k a b t ^ 2 + planar k a b t y ^ 2 = D
  support : ∀ s q : ℝ, s ^ 2 ≤ q → q ≤ k →
    D ≤ axis k a b t * axis k a b s + planar k a b t y * planar k a b s q
  miss : wrong k a b t y ≤ D

/-- Positive root of the stationary equation on the parabola. -/
def root (k p : ℝ) := (Real.sqrt (p ^ 2 + 8 * (2 * k + 1)) - p) / 4

/-- Squared error numerator on the curved part of the boundary. -/
def curved (k b p t : ℝ) := (b * (k - t ^ 2)) ^ 2 * ((2 * t + p) ^ 2 + 1)

variable {k a b r t p : ℝ}

/-- At nonpositive overlap the optimal entries lie on the horizontal boundary. -/
theorem certificate_nonpos (hk : 2 ≤ k) (hu : a ^ 2 + b ^ 2 = 1)
    (hr : k * r = (k + 1) * a ^ 2 - 1) (hr₀ : r ≤ 0) :
    Certificate k a b ((k + 1) * a * b) k ((k * r) ^ 2) := by
  have hk₀ : 0 < k := by linarith
  have hA : axis k a b ((k + 1) * a * b) = k * r * a := by
    unfold axis
    linear_combination -a * hr - (k + 1) * a * hu
  have hB : planar k a b ((k + 1) * a * b) k = -(k * r) * b := by
    unfold planar
    linear_combination b * hr
  constructor
  · have h₁ : 0 ≤ 1 - (k + 1) * a ^ 2 := by linarith [mul_nonpos_of_nonneg_of_nonpos hk₀.le hr₀]
    have h₂ : 0 ≤ k - (k + 1) * a ^ 2 := by linarith
    linear_combination mul_nonneg h₁ h₂ + ((k + 1) * a) ^ 2 * hu
  · exact le_rfl
  · rw [hA, hB]
    linear_combination (k * r) ^ 2 * hu
  · intro s q _ hq
    rw [hA, hB]
    unfold axis planar
    have hn := mul_nonneg (mul_nonneg (neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos hk₀.le hr₀)) (sq_nonneg b)) (sub_nonneg.mpr hq)
    linear_combination hn + k * r * hr + k * r * hu
  · unfold wrong
    rw [hA, show k * r * a / k = r * a by field_simp,
      show (k + 1) * a * b * a - k * b / k = k * r * b by
        rw [mul_div_cancel_left₀ _ hk₀.ne']
        linear_combination -b * hr]
    have h := mul_nonneg (sq_nonneg (r * a)) (show 0 ≤ k ^ 2 - 1 by nlinarith)
    simp only [sub_self, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    linear_combination h + (k * r) ^ 2 * hu

/-- The positive root lies in the allowed range. -/
theorem root_spec (hk : 2 ≤ k) (hp : 0 ≤ p) (hs : 1 ≤ k * p ^ 2) :
    0 < root k p ∧ 2 * root k p ^ 2 + p * root k p = 2 * k + 1 ∧ root k p ^ 2 ≤ k := by
  have h := Real.sq_sqrt (show 0 ≤ p ^ 2 + 8 * (2 * k + 1) by nlinarith)
  have ht : 0 < root k p := by
    unfold root
    have := Real.sqrt_nonneg (p ^ 2 + 8 * (2 * k + 1))
    nlinarith
  have he : 2 * root k p ^ 2 + p * root k p = 2 * k + 1 := by
    unfold root
    linear_combination h / 8
  refine ⟨ht, he, ?_⟩
  by_contra! hkt
  have hpt : p * root k p < 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hkt.le (sq_nonneg p), mul_nonneg hp ht.le,
    mul_self_le_mul_self (mul_nonneg hp ht.le) hpt.le]

private theorem wrong_bound (hk : 2 ≤ k) (ht : t ^ 2 ≤ k)
    (he : 2 * t ^ 2 + p * t = 2 * k + 1) :
    (2 * t + p) ^ 2 + (2 * k + 1) ^ 2 + (k + 1) / (k - 1) ≤
      k ^ 2 * ((2 * t + p) ^ 2 + 1) := by
  have hq : 12 ≤ (2 * t + p) ^ 2 := by
    have h : t * (2 * t + p) = 2 * k + 1 := by linarith
    have h' := mul_le_mul_of_nonneg_right ht (sq_nonneg (2 * t + p))
    rw [← mul_pow, h] at h'
    apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
    nlinarith [sq_nonneg (k - 2)]
  have hdiv : (k + 1) / (k - 1) ≤ 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  nlinarith only [hk, hdiv, sq_nonneg (k - 2),
    mul_nonneg (show 0 ≤ k ^ 2 - 1 by nlinarith) (sub_nonneg.mpr hq)]

/-- At positive overlap the stationary equation gives a supporting tangent. -/
theorem certificate_curved (hk : 2 ≤ k) (ht : t ^ 2 ≤ k)
    (he : 2 * t ^ 2 + p * t = 2 * k + 1) :
    Certificate k (p * b) b t (t ^ 2) (curved k b p t) := by
  have hA : axis k (p * b) b t = (2 * t + p) * (b * (k - t ^ 2)) := by
    unfold axis
    linear_combination t * b * he
  have hB : planar k (p * b) b t (t ^ 2) = -(b * (k - t ^ 2)) := by
    unfold planar
    linear_combination -b * he
  constructor
  · exact le_rfl
  · exact ht
  · rw [hA, hB]
    unfold curved
    ring
  · intro s q hq _
    rw [hA, hB]
    unfold axis planar curved
    have hn := mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ht))
      (add_nonneg (sub_nonneg.mpr hq) (sq_nonneg (s - t)))
    linear_combination hn - b ^ 2 * (k - t ^ 2) * (t * (2 * t + p) + 1) * he
  · have hk₀ : 0 < k := by linarith
    have hk₁ : 0 < k - 1 := by linarith
    have hmiss : wrong k (p * b) b t (t ^ 2) * k ^ 2 = (b * (k - t ^ 2)) ^ 2 *
        ((2 * t + p) ^ 2 + (2 * k + 1) ^ 2 + (k + 1) / (k - 1)) := by
      have h : t * (p * b) - t ^ 2 * b / k = b * (k - t ^ 2) * (2 * k + 1) / k := by
        field_simp
        linear_combination k * b * he
      unfold wrong
      rw [hA, h]
      field_simp
      ring
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk₀)
    rw [hmiss]
    exact (mul_le_mul_of_nonneg_left (wrong_bound hk ht he) (sq_nonneg _)).trans_eq
      (by unfold curved; ring)

end TDCSG.Physics.Holography.SimplexDetector
