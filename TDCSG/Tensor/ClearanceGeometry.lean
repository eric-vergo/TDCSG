/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.ClearanceBasic

/-! # Distance to the cut and saturation at a circle -/

@[expose] public noncomputable section

open Set TDCSG.Tiling TDCSG.Tiling.Distance
open Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

variable {m k : ℕ} {z : Fin m × Site → ℂ} {S : Set ℂ} {ε : ℝ}

variable {R : ℝ} {c : ℂ}

theorem proj_sub (θ : ℝ) (x y : ℂ) : proj θ (x - y) = proj θ x - proj θ y := by
  simp only [proj, Complex.sub_re, Complex.sub_im]
  ring

theorem abs_proj_le (θ : ℝ) (x : ℂ) : |proj θ x| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, Complex.sq_norm,
    Complex.normSq_apply, proj]
  linear_combination (x.re ^ 2 + x.im ^ 2) * sin_sq_add_cos_sq θ +
    sq_nonneg (x.re * sin θ - x.im * cos θ)

private def radial (θ r : ℝ) : ℂ := ⟨r * cos θ, r * sin θ⟩

private theorem radial_sq (θ r : ℝ) (x : ℂ) :
    ‖x - radial θ r‖ ^ 2 = ‖x‖ ^ 2 - 2 * r * proj θ x + r ^ 2 := by
  simp only [radial, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, proj]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ

/-- The distance is taken to the whole cutting line in the Euclidean plane. -/
theorem infDist_line (θ h : ℝ) (x : ℂ) :
    Metric.infDist x {y : ℂ | proj θ y = h} = |proj θ x - h| := by
  let r := proj θ x - h
  have hp : x - radial θ r ∈ {y : ℂ | proj θ y = h} := by
    change proj θ (x - radial θ r) = h
    rw [proj_sub]
    have hr : proj θ (radial θ r) = r := by
      simp only [proj, radial]
      linear_combination r * sin_sq_add_cos_sq θ
    rw [hr]
    unfold r
    ring
  have hd : dist x (x - radial θ r) = |r| := by
    rw [dist_eq_norm, sub_sub_cancel, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
      sq_abs, Complex.sq_norm, Complex.normSq_apply, radial]
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hp).trans hd.le)
    ((Metric.le_infDist ⟨_, hp⟩).mpr ?_)
  intro y hy
  change proj θ y = h at hy
  rw [← hy, ← proj_sub, dist_eq_norm]
  exact abs_proj_le _ _

theorem witness_iff {w b : Word m} {θ h : ℝ} (he : 0 < ε) :
    Witness z θ h w b ε ↔ above z θ h = oriented w b ∧
      ∀ p, ε ≤ Metric.infDist (z p) {y : ℂ | proj θ y = h} := by
  constructor
  · intro hw
    refine ⟨(hw.strict he).above_eq, fun p ↦ ?_⟩
    rw [infDist_line, le_abs]
    by_cases hp : p ∈ oriented w b
    · exact Or.inl (by linarith [(hw p).1 hp])
    · exact Or.inr (by linarith [(hw p).2 hp])
  rintro ⟨ha, hd⟩ p
  have hp := hd p
  rw [infDist_line, le_abs] at hp
  rw [← ha]
  change (h < proj θ (z p) → _) ∧ (¬ h < proj θ (z p) → _)
  rcases hp with hp | hp <;> constructor <;> intro <;> linarith

private theorem extreme {x : ℂ} {θ : ℝ} (hR : 0 < R) (hx : x ∈ Metric.closedBall c R)
    (he : R ≤ proj θ (x - c)) : x - c = radial θ R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hu := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hx
  have hh : ‖x - c - radial θ R‖ ^ 2 ≤ 0 := by
    rw [radial_sq]
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - c - radial θ R)]))

private theorem delta (θ φ : ℝ) (x : ℂ) :
    proj φ x - proj θ x = 2 * sin ((φ - θ) / 2) * proj ((φ + θ) / 2 + π / 2) x := by
  simp only [proj, cos_add_pi_div_two, sin_add_pi_div_two]
  have hc := cos_sub_cos φ θ
  have hs := sin_sub_sin φ θ
  linear_combination x.re * hc + x.im * hs

/-- When the two cuts reverse one link, its new positive endpoint is unique
if the angular gap is just large enough to attain the clearance. -/
theorem reversed {x y : ℂ} {θ φ : ℝ} (he : 0 < ε)
    (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.closedBall c R)
    (hg : φ - θ ∈ Icc 0 π)
    (hθ : 2 * ε ≤ proj θ (y - x)) (hφ : 2 * ε ≤ proj φ (x - y)) :
    ε ≤ R * sin ((φ - θ) / 2) ∧
      (R * sin ((φ - θ) / 2) ≤ ε → proj ((φ + θ) / 2 + π / 2) (x - c) = R) := by
  let a := (φ + θ) / 2 + π / 2
  let s := sin ((φ - θ) / 2)
  have hs : 0 ≤ s := sin_nonneg_of_nonneg_of_le_pi (by linarith [hg.1]) (by linarith [hg.2, pi_pos])
  have hb (u : ℂ) (hu : u ∈ Metric.closedBall c R) : |proj a (u - c)| ≤ R :=
    (abs_proj_le _ _).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
  have h1 := (abs_le.mp (hb x hx)).2
  have h2 := (abs_le.mp (hb y hy)).1
  have hd : 2 * ε ≤ s * (proj a (x - c) - proj a (y - c)) := by
    rw [proj_sub] at hθ hφ
    rw [proj_sub, proj_sub, sub_sub_sub_cancel_right]
    have h := delta θ φ (x - y)
    simp only [proj_sub] at h
    unfold s a
    linarith
  have hl : ε ≤ R * s := by nlinarith
  refine ⟨hl, fun h ↦ le_antisymm h1 ?_⟩
  have hpos : 0 < s := lt_of_le_of_ne hs (fun h0 ↦ by rw [← h0, mul_zero] at hl; linarith)
  change R * s ≤ ε at h
  exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith)

theorem extreme_unique {x y : ℂ} {θ : ℝ} (hR : 0 < R)
    (hx : x ∈ Metric.closedBall c R) (hy : y ∈ Metric.closedBall c R)
    (hex : proj θ (x - c) = R) (hey : proj θ (y - c) = R) : x = y :=
  sub_left_inj.mp ((extreme hR hx hex.ge).trans (extreme hR hy hey.ge).symm)

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance
