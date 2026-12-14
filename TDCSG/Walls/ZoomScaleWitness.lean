/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ZoomScale
import TDCSG.CriticalRadius.IntervalExamples

/-!
# A tangential departure from the critical orbit of zero

A critical path of 36 signed turns reaches the tangent to the right rim at `-E`.
After widening by its squared tangential displacement, one inverse right turn
takes the site outside the old disk union.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius
open scoped goldenRatio Real

namespace TDCSG.Five

open Cyc

private def tangentWord : List Letter :=
  [.aInv, .bInv, .aInv, .b, .a, .b, .a, .a, .b,
  .a, .b, .aInv, .bInv, .aInv, .b, .a, .b, .aInv,
  .bInv, .aInv, .bInv, .bInv, .aInv, .bInv, .aInv, .aInv, .bInv,
  .aInv, .bInv, .a, .b, .a, .bInv, .aInv, .bInv, .a]

private def origin : Cyc := ⟨0, 0, 0, 0⟩

private def tangentSite : Cyc := ⟨-39, -3, -22, -26⟩

private def exitSite : Cyc := ⟨27, -14, 23, 4⟩

private theorem embed_origin : embed origin = 0 := by simp [origin, embed]

private theorem tangentWord_valid :
    WordValid 5 (criticalRadius 5) tangentWord 0 0 ∧
      globalWord 5 tangentWord 0 = embed tangentSite := by
  have hr : √(pentagon.α + pentagon.β * φ) ≤ criticalRadius 5 := by
    rw [criticalRadius_five]
    simp [pentagon]
  obtain ⟨hv, he, -⟩ := IntervalWalk.valid_and_run_of_wordCheck pentagon_isSound hr
    (word := tangentWord) (P := origin) (Q := origin) (P' := tangentSite) (Q' := tangentSite)
    (by decide)
  simpa only [embed_origin] using And.intro hv he

private theorem sq_norm_tangent_right : ‖embed (tangentSite - right)‖ ^ 2 = 2011 - 1240 * φ := by
  rw [norm_embed_sq (by decide) (by decide)]
  norm_num [tangentSite, right, mul, conj, mulZeta, add_def, sub_def, smul_def]

private theorem sq_norm_exit_left : ‖embed (exitSite - left)‖ ^ 2 = 2147 - 1322 * φ := by
  rw [norm_embed_sq (by decide) (by decide)]
  norm_num [exitSite, left, mul, conj, mulZeta, add_def, sub_def, smul_def]

private theorem sq_norm_exit_right : ‖embed (exitSite - right)‖ ^ 2 = 2011 - 1240 * φ := by
  rw [norm_embed_sq (by decide) (by decide)]
  norm_num [exitSite, right, mul, conj, mulZeta, add_def, sub_def, smul_def]

private theorem critical_sq : criticalRadius 5 ^ 2 = 3 + φ := by
  rw [criticalRadius_five, Real.sq_sqrt (by positivity)]

private theorem phi_pos_of_nonnegCheck {a b : ℤ} (ha : a ≠ 0) (h : nonnegCheck a b = true) :
    0 < (a : ℝ) + b * φ :=
  (nonneg_of_nonnegCheck h).lt_of_ne (fun he ↦ ha
    (eq_zero_of_add_mul_phi_eq_zero he.symm).1)

/-- A critical 36-turn path reaches the tangent line to the right rim through `-E`.
The squared excess in the right disk test is exactly its squared distance to `-E`. -/
theorem critical_tangent_site :
    ∃ x ∈ depthImage (criticalRadius 5) 36,
      dist x rightCenter ^ 2 = 2011 - 1240 * φ ∧
      dist x rightCenter ^ 2 = criticalRadius 5 ^ 2 + ‖x + embed pointE‖ ^ 2 := by
  obtain ⟨hv, he⟩ := tangentWord_valid
  refine ⟨embed tangentSite, ⟨tangentWord, by decide,
    (IntervalWalk.applyWord_eq_globalWord_of_valid hv).trans he⟩, ?_, ?_⟩
  · rw [dist_eq_norm, ← show embed right = rightCenter from embed_center .b, ← embed_sub]
    exact sq_norm_tangent_right
  · have ht : ‖embed (tangentSite + pointE)‖ ^ 2 = 2008 - 1241 * φ := by
      rw [norm_embed_sq (by decide) (by decide)]
      norm_num [tangentSite, pointE, mul, conj, mulZeta, add_def, smul_def]
    rw [dist_eq_norm, ← show embed right = rightCenter from embed_center .b, ← embed_sub,
      sq_norm_tangent_right, critical_sq, ← embed_add, ht]
    ring

/-- At the radius of the tangential test an inverse right turn from the critical site
reaches a point outside both old disks, in 37 signed turns from zero. -/
theorem tangential_exit_depth :
    ∃ y ∈ depthImage (√(2011 - 1240 * φ)) 37,
      y ∉ diskUnion (criticalRadius 5) (criticalRadius 5) := by
  have hd := phi_pos_of_nonnegCheck (a := 2008) (b := -1241) (by decide) (by decide)
  push_cast at hd
  have hr : criticalRadius 5 ≤ √(2011 - 1240 * φ) := by
    rw [criticalRadius_five]
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hv, he⟩ := tangentWord_valid
  have hh : embed tangentSite ∈ closedBall Letter.bInv.center (√(2011 - 1240 * φ)) := by
    rw [mem_closedBall, dist_eq_norm, ← embed_center .bInv, ← embed_sub]
    exact (Real.le_sqrt (norm_nonneg _) (by linarith)).2 sq_norm_tangent_right.le
  have hend : Letter.bInv.glob 5 (embed tangentSite) = embed exitSite := by
    rw [← pentagon_isSound.embed_step]
    rfl
  refine ⟨embed exitSite, ⟨tangentWord ++ [.bInv], by decide, ?_⟩, ?_⟩
  · rw [applyWord_append, IntervalWalk.applyWord_eq_globalWord_of_valid (hv.mono hr), he]
    change Letter.bInv.perm 5 _ _ = _
    rw [Letter.perm_apply_of_mem hh, hend]
  · have hR : 0 ≤ criticalRadius 5 := by rw [criticalRadius_five]; positivity
    intro h
    change embed exitSite ∈ closedBall leftCenter (criticalRadius 5) ∨
      embed exitSite ∈ closedBall rightCenter (criticalRadius 5) at h
    rcases h with h | h
    · rw [mem_closedBall, dist_eq_norm, ← show embed left = leftCenter from embed_center .a,
        ← embed_sub] at h
      have hc : ‖embed (exitSite - left)‖ ^ 2 ≤ criticalRadius 5 ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hR).2 h
      rw [sq_norm_exit_left, critical_sq] at hc
      have hf := phi_pos_of_nonnegCheck (a := 2144) (b := -1323) (by decide) (by decide)
      push_cast at hf
      linarith
    · rw [mem_closedBall, dist_eq_norm, ← show embed right = rightCenter from embed_center .b,
        ← embed_sub] at h
      have hc : ‖embed (exitSite - right)‖ ^ 2 ≤ criticalRadius 5 ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hR).2 h
      rw [sq_norm_exit_right, critical_sq] at hc
      linarith

end TDCSG.Five

end
