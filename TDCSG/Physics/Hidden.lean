/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Rhomb

/-!
# A covered disk in the four-rhomb fan

For every radius at least `√(3 + φ)`, the open disks at the four tips and at the
opposite corner of the thin rhomb cover the closed disk at the common vertex.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Five.Hidden

/-- The five possible sides, in steps of 72 degrees. The fan uses the first four. -/
noncomputable def ray (j : ℕ) : ℂ := 2 * (1 - zeta) * zeta ^ j

/-- The thin rhomb completes the five directions with a shorter vector. -/
theorem short_eq : ray 3 + ray 0 = ((φ : ℂ) - 1) * ray 4 := by
  unfold ray
  rw [← zeta_add_zeta_pow_four]
  linear_combination -2 * (1 - zeta) * (1 + zeta ^ 3) * zeta_pow_five

theorem phi_bounds : 1.618 < φ ∧ φ < 1.619 := by
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

theorem ray_bounds (j : ℕ) : 2.34 < ‖ray j‖ ∧ ‖ray j‖ < 2.36 := by
  rw [ray, norm_mul, norm_pow, norm_zeta, one_pow, mul_one, norm_mul, Complex.norm_ofNat]
  have h : ‖1 - zeta‖ ^ 2 = 3 - φ := by
    rw [Complex.sq_norm, normSq_sub, map_one, normSq_eq_norm_sq, norm_zeta, one_mul,
      conj_re, re_zeta]
    ring
  obtain ⟨a, b⟩ := phi_bounds
  constructor <;> nlinarith [norm_nonneg (1 - zeta)]

private theorem short_bounds : 1.4 < ‖ray 3 + ray 0‖ ∧ ‖ray 3 + ray 0‖ < 1.47 := by
  rw [short_eq, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]
  obtain ⟨a, b⟩ := phi_bounds
  obtain ⟨c, d⟩ := ray_bounds 4
  constructor <;> nlinarith

private theorem projection (w : ℂ) (h : (w * zeta).re ≤ w.re)
    (k : (w * conj zeta).re ≤ w.re) : 4 * ‖w‖ ≤ 5 * w.re := by
  simp only [mul_re, conj_re, conj_im] at h k
  have a : 0.3 ≤ zeta.re := by rw [re_zeta]; linarith [phi_bounds.1]
  have b : zeta.re < 1 := by rw [re_zeta]; linarith [phi_bounds.2]
  have c : 0 ≤ w.re := by
    by_contra! hn
    nlinarith
  have d : zeta.re * zeta.re + zeta.im * zeta.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, norm_zeta, one_pow]
  have e : 0 ≤ (1 - zeta.re) *
      ((1 - zeta.re) * w.re ^ 2 - (1 + zeta.re) * w.im ^ 2) := by
    have p := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)
    linear_combination p - w.im ^ 2 * d
  have f := nonneg_of_mul_nonneg_right e (sub_pos.mpr b)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Complex.sq_norm, normSq_apply]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sq_nonneg w.re),
    mul_nonneg (sub_nonneg.mpr a) (sq_nonneg w.im)]

/-- One of five equally spaced rays has cosine at least four fifths. -/
theorem best_ray (z a : ℂ) :
    ∃ j < 5, 4 * (‖z‖ * ‖(a * zeta ^ j)‖) ≤ 5 * (z * conj (a * zeta ^ j)).re := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (Finset.range 5)
    (fun i => (z * conj ((a * zeta ^ i))).re) (by simp)
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  have bound (i : ℕ) :
      (z * conj (a * zeta ^ j) * conj (zeta ^ i)).re ≤ (z * conj (a * zeta ^ j)).re := by
    have h := hm ((j + i) % 5) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    simpa only [zeta_pow_mod, pow_add, map_mul, mul_assoc] using h
  rw [← Complex.norm_conj (a * zeta ^ j), ← norm_mul]
  apply projection
  · simpa only [← conj_zeta, starRingEnd_self_apply] using bound 4
  · simpa using bound 1

private theorem close_of_projection {r : ℝ} {z p : ℂ} (hr : √(3 + φ) ≤ r)
    (hz : ‖z‖ ≤ r) (ht : 2 / 3 ≤ ‖z‖) (hl : 1.4 ≤ ‖p‖) (hu : ‖p‖ ≤ 2.36)
    (hd : 4 * (‖z‖ * ‖p‖) ≤ 5 * (z * conj p).re) : ‖z - p‖ < r := by
  have hr' := Real.sqrt_le_iff.mp hr
  apply (sq_lt_sq₀ (norm_nonneg _) hr'.1).mp
  rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq]
  by_cases h : 1.5 ≤ ‖z‖
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz 2,
      mul_pos (show 0 < ‖p‖ by linarith) (show 0 < 1.6 * ‖z‖ - ‖p‖ by linarith)]
  · nlinarith only [hr'.2, phi_bounds.1, ht, hu,
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge h)),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl), hd]

/-- Strict cover, including every point of the final circle. -/
theorem covered {r : ℝ} (hr : √(3 + φ) ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖z - (ray 3 + ray 0)‖ < r ∨ ∃ j < 4, ‖z - ray j‖ < r := by
  obtain ⟨a, b⟩ := short_bounds
  by_cases ht : 2 / 3 ≤ ‖z‖
  · obtain ⟨j, hj, hd⟩ := best_ray z (2 * (1 - zeta))
    change 4 * (‖z‖ * ‖ray j‖) ≤ 5 * (z * conj (ray j)).re at hd
    by_cases h : j < 4
    · obtain ⟨c, d⟩ := ray_bounds j
      exact .inr ⟨j, h, close_of_projection hr hz ht (by linarith) d.le hd⟩
    · have : j = 4 := by omega
      subst j
      left
      apply close_of_projection hr hz ht a.le (by linarith)
      rw [short_eq, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio), map_mul,
        Complex.conj_ofReal, mul_left_comm z, Complex.re_ofReal_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hd (sub_pos.mpr Real.one_lt_goldenRatio).le]
  · left
    have hr' := Real.sqrt_le_iff.mp hr
    have : 2.14 < r := by nlinarith [hr'.1, hr'.2, phi_bounds.1]
    linarith [norm_sub_le z (ray 3 + ray 0)]

end TDCSG.Five.Hidden
