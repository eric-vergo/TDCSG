/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RadiusPatch
public import TDCSG.Continuation.AttainmentUpper
public import TDCSG.Continuation.GermFullness
import TDCSG.CriticalRadius.Five.Cyclotomic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Switching representatives enlarges a continuation domain

For the left fifth-turn at the origin, the largest ball covered by one word has
radius `r - 1`. Under fullness and `4 ≤ r`, different words for the very same
rotation cover a strictly larger ball with strict activation at every seed.
-/

public section

open Metric TDCSG.Supercritical

namespace TDCSG.Continuation

theorem full_of_large {n : ℕ} {r : ℝ} (hn : 4 ≤ n) (hr : 8 * (n : ℝ) + 21 < r) :
    Full n r := by
  rintro g U hU _ ⟨z, -, s, hs, w, rfl, hw⟩ x hx
  by_cases he : globalWord n w = id
  · exact ⟨s, hs, [], he.symm, trivial⟩
  exact (radius_lt_iff (by linarith : 0 < r)).mp
    ((radius_lt_iff_mem_openUnion hn hr ⟨w, rfl⟩ he).mpr (hU hx))

theorem exists_larger_ball_of_closedBall_subset {n : ℕ} {r d : ℝ} {x : ℂ} {g : ℂ → ℂ}
    (hr : 0 < r) (hd : 0 ≤ d) (h : closedBall x d ⊆ strictDomain n r g) :
    ∃ e > d, ball x e ⊆ strictDomain n r g := by
  obtain ⟨ε, hε, he⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open
    (isOpen_strictDomain n hr g) h
  rw [thickening_closedBall hε hd] at he
  exact ⟨_, lt_add_of_pos_left _ hε, he⟩

private theorem fifth_factor_bounds :
    1 / 4 < (Letter.factor 5 .a).re ∧ (Letter.factor 5 .a).re < 1 := by
  rw [Letter.factor, Nat.cast_ofNat, TDCSG.Five.exp_rotationAngle_five, TDCSG.Five.re_zeta_pow_four]
  unfold Real.goldenRatio
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    Real.sqrt_nonneg (5 : ℝ)]

private theorem fifth_ne_id : Letter.glob 5 .a ≠ id := by
  intro h
  have he := congrArg Complex.re (congrFun h 0)
  simp [Letter.glob, Letter.center, leftCenter] at he
  linarith [fifth_factor_bounds.2]

private theorem openUnion_of_pos_re {r : ℝ} {x : ℂ} (hx : 0 < x.re)
    (hl : dist x leftCenter ≤ r) : x ∈ openUnion r := by
  right
  rw [mem_ball]
  apply lt_of_lt_of_le _ hl
  apply (pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
  rw [dist_sq_eq_re_im, dist_sq_eq_re_im]
  simp only [leftCenter, rightCenter, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im]
  linarith

private theorem fifth_overlap {r : ℝ} (hr : 4 ≤ r) :
    closedBall 0 (r - 1) ⊆ openUnion r ∩ (Letter.glob 5 .a) ⁻¹' openUnion r := by
  intro z hz
  have hb := mem_closedBall.mp hz
  rw [dist_zero_right] at hb
  have hl : dist z leftCenter ≤ r := by
    have h := dist_triangle z 0 leftCenter
    simp only [dist_zero_right, dist_zero_left, leftCenter, norm_neg, norm_one] at h ⊢
    linarith
  have he : dist (Letter.glob 5 .a z) leftCenter = dist z leftCenter :=
    Letter.dist_glob 5 .a z
  rcases hl.eq_or_lt with h | h
  · have hrz : z.re ≤ r - 1 := (Complex.re_le_norm z).trans hb
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hs
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    simp only [dist_sq_eq_re_im, leftCenter, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im] at hsq
    have hre : z.re = r - 1 := by linarith
    have him : z.im = 0 := by rw [hre] at hs; nlinarith [sq_nonneg z.im]
    refine ⟨openUnion_of_pos_re (by linarith) hl, openUnion_of_pos_re ?_ (he.le.trans hl)⟩
    simp only [Letter.glob, Letter.center, leftCenter, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, hre, him]
    nlinarith [fifth_factor_bounds.1]
  · exact ⟨Or.inl h, Or.inl (he.trans_lt h)⟩

/-- Uniform activation of one representative is strictly more restrictive than
allowing the representative to depend on the seed. -/
theorem fifth_switching_gain_of_full {r : ℝ} (hr : 4 ≤ r) (hf : Full 5 r) :
    Patch 5 r (Letter.glob 5 .a) 0 (r - 1) ∧
      ∃ d > r - 1, ball 0 d ⊆ strictDomain 5 r (Letter.glob 5 .a) ∧
        ¬ Patch 5 r (Letter.glob 5 .a) 0 d := by
  have hc : wordCost 5 [.a] 0 = 1 := by
    simp [wordCost_cons, Letter.center, leftCenter]
  have hp : 0 < r - 1 := by linarith
  refine ⟨(patch_iff_wordCost fifth_ne_id hp).mpr ⟨[.a], rfl, by linarith⟩, ?_⟩
  have hm : (0 : ℂ) ∈ strictDomain 5 r (Letter.glob 5 .a) :=
    ⟨1, by linarith, [.a], rfl, (wordCost_le_iff zero_le_one).mp hc.le⟩
  have ht := hf _ _ (fifth_overlap hr) (convex_closedBall _ _).isPreconnected
    ⟨0, mem_closedBall_self hp.le, hm⟩
  obtain ⟨d, hd, hsub⟩ := exists_larger_ball_of_closedBall_subset (by linarith) hp.le ht
  refine ⟨d, hd, hsub, fun h ↦ ?_⟩
  obtain ⟨w, he, hw⟩ := (patch_iff_wordCost fifth_ne_id (hp.trans hd)).mp h
  cases w with
  | nil => exact fifth_ne_id he.symm
  | cons l w =>
    have he' : dist (0 : ℂ) l.center = 1 := by
      cases l <;> simp [Letter.center, leftCenter, rightCenter]
    rw [wordCost_cons, he', max_le_iff] at hw
    linarith [hw.1]

theorem fifth_switching_gain {r : ℝ} (hr : 61 < r) :
    Patch 5 r (Letter.glob 5 .a) 0 (r - 1) ∧
      ∃ d > r - 1, ball 0 d ⊆ strictDomain 5 r (Letter.glob 5 .a) ∧
        ¬ Patch 5 r (Letter.glob 5 .a) 0 d :=
  fifth_switching_gain_of_full (by linarith)
    (full_of_large (by decide) (by norm_num; exact hr))

end TDCSG.Continuation

end
