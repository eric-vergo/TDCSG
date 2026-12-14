/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpellingRound

/-!
# Signed mixed-order matching at one site

The radius is measured in units of half the distance between centres. Closed endpoints
permit weak tests. At open endpoints we work with a single smaller radius.
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Physics.SpinMask TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Walls.MixedSpelling

variable {m n : ℕ} {s : ℝ} {x y : ℂ} {u w : Word}

namespace Grid

variable (G : Grid m n)

theorem integral_add {a b : ℂ} (ha : G.Integral a) (hb : G.Integral b) :
    G.Integral (a + b) := by
  obtain ⟨i, j, rfl⟩ := ha
  obtain ⟨k, l, rfl⟩ := hb
  refine ⟨i + k, j + l, ?_⟩
  unfold vec
  push_cast
  ring

/-- Replay an arbitrary finite sum, reducing the current site after each generator. -/
theorem offset (hs : 25 ≤ s) (hx : ‖x‖ ≤ 19) {d : ℂ} (hd : Offset m n d) :
    ∃ a, G.Integral a ∧ ‖x + d + a‖ ≤ 11 ∧ Spells m n s x (x + d + a) 0 := by
  induction hd with
  | zero => simpa using G.round hs hx
  | @step d e _ he hb ih =>
    obtain ⟨a, ha, hy, hw⟩ := ih
    have ht : ‖x + d + a + e‖ ≤ 19 := (norm_add_le _ _).trans (by linarith)
    obtain ⟨b, hbi, hz, hu⟩ := G.round hs ht
    refine ⟨a + b, G.integral_add ha hbi, ?_⟩
    rw [show x + (d + e) + (a + b) = x + d + a + e + b by ring]
    exact ⟨hz, by simpa using (hw.trans (he.spells hs (by linarith) ht)).trans hu⟩

include G in
/-- Bounded endpoints make the accumulated lattice error removable. -/
theorem translate (hs : 25 ≤ s) (hx : ‖x‖ ≤ 19) {d : ℂ} (hd : Offset m n d)
    (hy : ‖x + d‖ ≤ 4) : Spells m n s x (x + d) 0 := by
  obtain ⟨a, ha, hz, hw⟩ := G.offset hs hx hd
  have hb : ‖a‖ ≤ 15 := by
    have h := norm_sub_le (x + d + a) (x + d)
    rw [add_sub_cancel_left] at h
    linarith
  simpa using hw.trans (G.cleanup hs ha (x := x + d) (by linarith))

end Grid

/-- A site in the small ball admits every prescribed frame ending there. -/
theorem small_ball (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 25 ≤ s) (hx : ‖x‖ ≤ 4)
    (hy : ‖point m n w x‖ ≤ 4) : Spells m n s x (point m n w x) (turns w) := by
  obtain ⟨G⟩ := grid_exists hm hn
  obtain ⟨i, j, d, ht, hd, hp⟩ := decompose m n w
  rw [hp] at hy ⊢
  rw [← ht]
  have hb := norm_point (m := m) (n := n) (rep i j) x
  have hl : (rep i j).length = 2 := rfl
  rw [hl] at hb
  norm_num at hb
  have ha : Spells m n s x (point m n (rep i j) x) (turns (rep i j)) := by
    refine ⟨_, active_of_cost ?_, rfl, rfl⟩
    rw [hl]
    push_cast
    linarith
  simpa using ha.trans (G.translate hs (by linarith) hd hy)

private theorem closer (hm : 3 ≤ m) (hn : 3 ≤ n) (b : Bool)
    (hx : 3 < dist x (center b)) :
    ∃ k : ℤ, dist (rot m n b k x) (center (!b)) ^ 2 + 1 ≤ dist x (center b) ^ 2 := by
  have ho : 3 ≤ order m n b := by cases b <;> first | exact hm | exact hn
  obtain ⟨k, hk⟩ := exists_nearest_power ho (center (!b) - center b) (x - center b)
  have hc : ‖center (!b) - center b‖ = 2 := by
    cases b <;> norm_num [center, leftCenter, rightCenter, ← two_mul]
  rw [hc, ← dist_eq_norm x] at hk
  refine ⟨k, ?_⟩
  rw [dist_comm, dist_eq_norm, rot, zpow_natCast, ← sub_sub, root]
  linarith

/-- Descent starts at either available disk and can use its rim, including at order three. -/
theorem descend (hm : 3 ≤ m) (hn : 3 ≤ n) (hx : x ∈ closedUnion s) :
    ∃ w, Active m n s w x ∧ ‖point m n w x‖ ≤ 4 := by
  obtain ⟨b, hb⟩ : ∃ b, dist x (center b) ≤ s := by
    rcases hx with hx | hx
    · exact ⟨false, mem_closedBall.mp hx⟩
    exact ⟨true, mem_closedBall.mp hx⟩
  clear hx
  obtain ⟨N, hN⟩ := exists_nat_gt (dist x (center b) ^ 2)
  induction N generalizing x b with
  | zero => norm_num at hN; exact (sq_nonneg _).not_gt hN |>.elim
  | succ N ih =>
    by_cases h : dist x (center b) ≤ 3
    · exact ⟨[], trivial, by rw [point]; linarith [norm_le_dist_center x b]⟩
    obtain ⟨k, hk⟩ := closer hm hn b (lt_of_not_ge h)
    push_cast at hN
    have ht : dist (rot m n b k x) (center (!b)) ≤ dist x (center b) :=
      le_of_sq_le_sq (by linarith) dist_nonneg
    obtain ⟨w, hw, hy⟩ := ih (x := rot m n b k x) (!b) (ht.trans hb) (by linarith)
    have ha : Active m n s [(b, k)] x := ⟨trivial, hb⟩
    refine ⟨w ++ [(b, k)], Active.append (w := [(b, k)]) hw ha, ?_⟩
    rw [point_append]
    exact hy

/-- Single-site matching, preserving the signed exponent sums at both disks. -/
theorem closed (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 25 ≤ s)
    (hx : x ∈ closedUnion s) (hy : point m n w x ∈ closedUnion s) :
    Spells m n s x (point m n w x) (turns w) := by
  obtain ⟨u, hu, hx'⟩ := descend hm hn hx
  obtain ⟨v, hv, hy'⟩ := descend hm hn hy
  have hp : point m n (v ++ w ++ undo u) (point m n u x) =
      point m n v (point m n w x) := by simp
  have h := small_ball hm hn hs hx' (w := v ++ w ++ undo u) (by rwa [hp])
  rw [hp, turns_append, turns_append, turns_undo] at h
  have ha : Spells m n s x (point m n u x) (turns u) := ⟨_, hu, rfl, rfl⟩
  have hb : Spells m n s (point m n w x) (point m n v (point m n w x)) (turns v) :=
    ⟨_, hv, rfl, rfl⟩
  simpa only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] using
    (ha.trans h).trans hb.reverse

private theorem smaller (hx : x ∈ openUnion s) :
    ∃ t < s, ∀ u ≥ t, x ∈ closedUnion u := by
  rcases hx with hx | hx
  · exact ⟨_, mem_ball.mp hx, fun _ h ↦ Or.inl (mem_closedBall.mpr h)⟩
  exact ⟨_, mem_ball.mp hx, fun _ h ↦ Or.inr (mem_closedBall.mpr h)⟩

/-- Strict endpoints permit a single smaller common radius for the entire spelling. -/
theorem strict (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 25 < s)
    (hx : x ∈ openUnion s) (hy : point m n w x ∈ openUnion s) :
    ∃ t < s, Spells m n t x (point m n w x) (turns w) := by
  obtain ⟨a, ha, hx'⟩ := smaller hx
  obtain ⟨b, hb, hy'⟩ := smaller hy
  exact ⟨max 25 (max a b), max_lt hs (max_lt ha hb), closed hm hn (le_max_left _ _)
    (hx' _ (le_max_of_le_right (le_max_left _ _)))
    (hy' _ (le_max_of_le_right (le_max_right _ _)))⟩

end TDCSG.Walls.MixedSpelling
