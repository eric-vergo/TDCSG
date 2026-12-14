/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.SmallHeightGeometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The order-nine two-switch route near a unit direction -/

public section

namespace TDCSG.Supercritical.Height.Small

open Complex
open scoped Real ComplexConjugate

private noncomputable def θ : ℝ := 2 * (π / 9)

private lemma root_re (p : ℤ) : (root 9 p).re = Real.cos (p * θ) := by
  rw [root, Letter.factor, ← exp_int_mul,
    show (p : ℂ) * -(2 * π * I / (↑(9 : ℕ) : ℂ)) = ((-((p : ℝ) * θ) : ℝ) : ℂ) * I by
      unfold θ; push_cast; ring,
    exp_ofReal_mul_I_re, Real.cos_neg]

private lemma root_neg (p : ℤ) : root 9 (-p) = conj (root 9 p) := by
  rw [root, zpow_neg, ← root, Complex.inv_eq_conj (norm_root 9 p)]

private lemma cos_step_bounds : 0.75 ≤ Real.cos θ ∧ Real.cos θ ≤ 0.77 := by
  have ht : θ ≤ 0.7 := by unfold θ; linarith [Real.pi_lt_d2]
  have ht' : 0 ≤ θ := by unfold θ; positivity
  let c := Real.cos θ
  have hl : 0.75 ≤ c := by
    dsimp [c]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ), (sq_le_sq₀ ht' (by norm_num)).mpr ht]
  refine ⟨hl, ?_⟩
  have he := Real.cos_three_mul θ
  rw [show 3 * θ = π - π / 3 by unfold θ; ring, Real.cos_pi_sub, Real.cos_pi_div_three] at he
  change -(1 / 2 : ℝ) = 4 * c ^ 3 - 3 * c at he
  change c ≤ 0.77
  by_contra! hh
  have hc : 0 ≤ 4 * (c ^ 2 + 0.77 * c + 0.77 ^ 2) - 3 := by
    nlinarith [(sq_le_sq₀ (by norm_num) (by linarith)).mpr hh.le]
  nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) hc]

private lemma norm_one_sq : ‖2 * (1 - root 9 1)‖ ^ 2 = 8 * (1 - Real.cos θ) := by
  rw [norm_mul, Complex.norm_two, mul_pow, Complex.sq_norm, normSq_sub, normSq_one,
    ← Complex.sq_norm, norm_root, one_mul, conj_re, root_re, Int.cast_one, one_mul]
  ring

private lemma norm_two_sq (k : ℤ) :
    ‖2 * (1 - root 9 1 + root 9 k)‖ ^ 2 =
      4 * (3 - 2 * Real.cos θ + 2 * Real.cos (k * θ) - 2 * Real.cos ((k - 1 : ℤ) * θ)) := by
  have he : root 9 1 * conj (root 9 k) = root 9 (-(k - 1)) := by
    rw [← root_neg, show -(k - 1) = 1 + -k by omega, root_add]
    rfl
  rw [norm_mul, Complex.norm_two, mul_pow, Complex.sq_norm, normSq_add, normSq_sub]
  simp only [← Complex.sq_norm, norm_root, norm_one, one_pow, one_mul, conj_re, sub_mul,
    sub_re, he, root_re, Int.cast_one, Int.cast_neg, neg_mul, Real.cos_neg]
  ring

private lemma nominal_one (h : ℤ) (hh : h = -1 ∨ h = 1) :
    0.3 ≤ ‖2 * (1 - root 9 h)‖ ∧ ‖2 * (1 - root 9 h)‖ ≤ 1.75 := by
  have he : ‖2 * (1 - root 9 h)‖ = ‖2 * (1 - root 9 1)‖ := by
    rcases hh with rfl | rfl
    · rw [root_neg]
      simpa using norm_conj (2 * (1 - root 9 1))
    · rfl
  rw [he]
  constructor
  · apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [norm_one_sq]
    linarith [cos_step_bounds.2]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_one_sq]
    linarith [cos_step_bounds.1]

private lemma nominal_two (h k : ℤ) (hh : h = -1 ∨ h = 1) (hk : k = 3 ∨ k = 4) :
    0.3 ≤ ‖2 * (1 - root 9 h + root 9 (k * h))‖ ∧
      ‖2 * (1 - root 9 h + root 9 (k * h))‖ ≤ 1.75 := by
  have he : ‖2 * (1 - root 9 h + root 9 (k * h))‖ = ‖2 * (1 - root 9 1 + root 9 k)‖ := by
    rcases hh with rfl | rfl
    · rw [mul_neg_one, root_neg, root_neg]
      simpa using norm_conj (2 * (1 - root 9 1 + root 9 k))
    · rw [mul_one]
  rw [he]
  have hc := cos_step_bounds
  have h₃ : Real.cos (3 * θ) = -1 / 2 := by
    rw [show 3 * θ = π - π / 3 by unfold θ; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have h₄ : Real.cos (4 * θ) = -Real.cos (π / 9) := by
    rw [show 4 * θ = π - π / 9 by unfold θ; ring, Real.cos_pi_sub]
  have h₂ : 0.93 ≤ Real.cos (π / 9) := by
    have h' : π / 9 ≤ 0.35 := by linarith [Real.pi_lt_d2]
    linarith [Real.one_sub_sq_div_two_le_cos (x := π / 9),
      (sq_le_sq₀ (by positivity) (by norm_num)).mpr h']
  have hs : 0.3 ^ 2 ≤ ‖2 * (1 - root 9 1 + root 9 k)‖ ^ 2 ∧
      ‖2 * (1 - root 9 1 + root 9 k)‖ ^ 2 ≤ 1.75 ^ 2 := by
    rw [norm_two_sq]
    rcases hk with rfl | rfl
    · norm_num at *
      rw [h₃, Real.cos_two_mul]
      constructor <;> nlinarith [(sq_le_sq₀ (by norm_num) (by linarith [hc.1])).mpr hc.1,
        (sq_le_sq₀ (by linarith [hc.1]) (by norm_num)).mpr hc.2]
    · norm_num at *
      rw [h₃, h₄]
      constructor <;> linarith [hc.1, hc.2, Real.cos_le_one (π / 9)]
  exact ⟨(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hs.1,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hs.2⟩

private lemma perturb {x z : ℂ} (h : ‖x - z‖ ≤ 0.15)
    (hl : 0.3 ≤ ‖z‖) (hh : ‖z‖ ≤ 1.75) : 0.05 ≤ ‖x‖ ∧ ‖x‖ ≤ 1.93 := by
  have h₁ := norm_sub_norm_le x z
  have h₂ := norm_sub_norm_le z x
  rw [norm_sub_rev] at h₂
  constructor <;> linarith

/-- Either first switch has its output in the smaller annulus. -/
lemma near_nine_first {y : ℂ} (j h : ℤ) (hh : h = -1 ∨ h = 1)
    (hy : ‖y - 2 * root 9 j‖ ≤ 0.15) :
    0.05 ≤ ‖step 9 (j + h) y‖ ∧ ‖step 9 (j + h) y‖ ≤ 1.93 := by
  let z := step 9 (j + h) (2 * root 9 j)
  have hz : ‖z‖ = ‖2 * (1 - root 9 h)‖ := by
    rw [show z = -(root 9 j * (2 * (1 - root 9 h))) by
      simp only [z, step, root_add]
      simp only [root]
      ring,
      norm_neg, norm_mul, norm_root, one_mul]
  refine perturb ?_ (hz ▸ (nominal_one h hh).1) (hz ▸ (nominal_one h hh).2)
  rwa [show step 9 (j + h) y - z = -(y - 2 * root 9 j) by simp only [z, step]; ring, norm_neg]

/-- Either optional second switch also returns to the smaller annulus. -/
lemma near_nine_second {y : ℂ} (j h k : ℤ) (hh : h = -1 ∨ h = 1) (hk : k = 3 ∨ k = 4)
    (hy : ‖y - 2 * root 9 j‖ ≤ 0.15) :
    0.05 ≤ ‖step 9 (j + k * h) (step 9 (j + h) y)‖ ∧
      ‖step 9 (j + k * h) (step 9 (j + h) y)‖ ≤ 1.93 := by
  let z := step 9 (j + k * h) (step 9 (j + h) (2 * root 9 j))
  have hz : ‖z‖ = ‖2 * (1 - root 9 h + root 9 (k * h))‖ := by
    rw [show z = root 9 j * (2 * (1 - root 9 h + root 9 (k * h))) by
      simp only [z, step, root_add]
      simp only [root]
      ring, norm_mul, norm_root, one_mul]
  refine perturb ?_ (hz ▸ (nominal_two h k hh hk).1) (hz ▸ (nominal_two h k hh hk).2)
  rwa [show step 9 (j + k * h) (step 9 (j + h) y) - z = y - 2 * root 9 j by
    simp only [z, step]; ring]

end TDCSG.Supercritical.Height.Small
