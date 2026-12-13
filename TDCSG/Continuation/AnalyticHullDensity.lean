/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticApproach

/-!
# Approaching zero and translating a common patch in the hull

Half-turn symmetry transfers the left-disk construction to the right disk. This
allows sources from either disk to move arbitrarily close to zero. Small periods
are simultaneously available on both slightly smaller closed disks.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x : ℂ} {g : ℂ → ℂ}

private def exchange : Letter → Letter
  | .a => .b
  | .aInv => .bInv
  | .b => .a
  | .bInv => .aInv

private theorem exchange_glob (n : ℕ) (l : Letter) (z : ℂ) :
    (exchange l).glob n z = -(l.glob n (-z)) := by
  cases l <;> simp only [Letter.glob, Letter.factor, Letter.center, exchange,
    leftCenter, rightCenter] <;> ring

private theorem exchange_word (n : ℕ) (w : List Letter) (z : ℂ) :
    globalWord n (w.map exchange) z = -globalWord n w (-z) := by
  induction w generalizing z with
  | nil => simp [globalWord]
  | cons l w ih => simp only [List.map_cons, globalWord, ih, exchange_glob, neg_neg]

private theorem exchange_valid {w : List Letter} (h : WordValid n r w x x) :
    WordValid n r (w.map exchange) (-x) (-x) := by
  induction w generalizing x with
  | nil => trivial
  | cons l w ih =>
    have he : (exchange l).center = -l.center := by
      cases l <;> simp [exchange, Letter.center, leftCenter, rightCenter]
    have hx : -x ∈ closedBall (exchange l).center r := by
      rw [mem_closedBall, he, dist_neg_neg]
      exact mem_closedBall.mp h.1
    refine ⟨hx, hx, ?_⟩
    simp only [exchange_glob, neg_neg]
    exact ih h.2.2

private theorem neg_openUnion (hx : x ∈ openUnion r) : -x ∈ openUnion r := by
  rcases hx with h | h
  · right
    rw [mem_ball, rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
    exact mem_ball.mp h
  · left
    rw [mem_ball, leftCenter, dist_neg_neg]
    exact mem_ball.mp h

theorem Hull.reflect (h : Hull n r g x) : Hull n r (fun z ↦ -g (-z)) (-x) := by
  induction h with
  | strict h =>
    obtain ⟨s, hs, w, rfl, hw⟩ := h
    exact .strict ⟨_, hs, w.map exchange, funext (exchange_word n w), exchange_valid hw⟩
  | @trans g f x _ _ ih ih' =>
    have hh := ih.trans (f := fun z ↦ -f (-z)) (by simpa using ih')
    simpa [Function.comp_def] using hh
  | @inv g f x _ hl hr ih =>
    have hh := ih.inv (f := fun z ↦ -f (-z)) (fun z ↦ by simp [hl (-z)])
      (fun z ↦ by simp [hr (-z)])
    simpa using hh
  | @extend g x y U _ ho hc hu hx hy ih =>
    refine ih.extend (isOpenMap_neg ℂ U ho) (hc.image Neg.neg continuous_neg.continuousOn)
      ?_ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    have hh := hu hz
    refine ⟨neg_openUnion hh.1, ?_⟩
    simpa only [mem_preimage, neg_neg] using neg_openUnion (show g z ∈ openUnion r from hh.2)

theorem hull_near_zero (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (hx : x ∈ openUnion r) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, Hull n r (fun z ↦ z + s) x ∧ ‖x + s‖ < ε := by
  have h₁ := one_lt_of_inner_lt (by omega) hr
  have h₀ : (0 : ℂ) ∈ ball leftCenter r := by simpa [mem_ball, leftCenter] using h₁
  rcases hx with h | h
  · obtain ⟨s, hs, hz, hdist⟩ := hull_approx hn hr h h₀ ε hε
    exact ⟨s, hs _ h hz, by simpa using hdist⟩
  · have hx' : -x ∈ ball leftCenter r := by
      rw [mem_ball, leftCenter, dist_neg_neg]
      exact mem_ball.mp h
    obtain ⟨s, hs, hz, hdist⟩ := hull_approx hn hr hx' h₀ ε hε
    refine ⟨-s, ?_, ?_⟩
    · simpa [neg_add, add_comm] using (hs _ hx' hz).reflect
    · rw [← norm_neg]
      simpa [neg_add, add_comm] using hdist

theorem hull_small_translations (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    {δ : ℝ} (hδ : 0 < δ) (hd : 1 + 6 * δ ≤ r) :
    ∃ v : ℂ, v ≠ 0 ∧ (2 * (n : ℝ) + 1) * ‖v‖ ≤ δ ∧
      ∀ k : ℕ, ∀ z ∈ closedUnion (1 + 5 * δ),
        Hull n r (fun w ↦ w + Letter.factor n .a ^ k * v) z := by
  have hp := hull_periods (by omega) hr
  obtain ⟨v, hv, hv₀, hv'⟩ := hp.small hn hr (δ / (2 * (n : ℝ) + 1)) (by positivity)
  have hb := (lt_div_iff₀ (by positivity : 0 < 2 * (n : ℝ) + 1)).mp hv'
  rw [mul_comm] at hb
  refine ⟨v, hv₀, hb.le, ?_⟩
  intro k z hz
  let t := Letter.factor n .a ^ k * v
  have ht : ‖t‖ < δ := by
    simp only [t, norm_mul, norm_pow, Letter.norm_factor, one_pow, one_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg v)]
  have step {w u : ℂ} (hw : dist w leftCenter ≤ 1 + 5 * δ)
      (hu : HullPeriod n r u) (hu' : ‖u‖ < δ) : Hull n r (fun y ↦ y + u) w := by
    apply hu _ (mem_ball.mpr (by linarith))
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    rw [dist_eq_norm] at hw
    linarith [norm_add_le (w - leftCenter) u]
  have htp : HullPeriod n r t := hp.forward (by omega) hv k
  rcases hz with hl | h
  · exact step (mem_closedBall.mp hl) htp ht
  · have hh : dist (-z) leftCenter ≤ 1 + 5 * δ := by
      rw [leftCenter, dist_neg_neg]
      exact mem_closedBall.mp h
    simpa only [neg_add, neg_neg] using
      (step hh (hp.neg _ htp) (by rwa [norm_neg])).reflect

end TDCSG.Continuation
