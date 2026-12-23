/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls

/-!
# Downstream checks for zero-orbit transcript separation
-/

open Complex Metric TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Scan
open TDCSG.Scan.SwapTranscript TDCSG.Five.EdgeTranscript TDCSG.Five.PricedEdge

namespace SwapTranscriptCheck

private theorem halfturn_right_zero : Letter.b.perm 2 1 0 = 2 := by
  have hm : (0 : ℂ) ∈ closedBall Letter.b.center 1 := by
    norm_num [mem_closedBall, dist_eq_norm, Letter.center, rightCenter]
  have harg : 2 * (Real.pi : ℂ) * I / (2 : ℕ) = Real.pi * I := by push_cast; ring
  have hf : Letter.b.factor 2 = -1 := by
    simp only [Letter.factor, harg, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  rw [Letter.perm_apply_of_mem hm, Letter.glob, hf]
  norm_num [Letter.center, rightCenter]

private theorem halfturn_left_idle : Letter.a.perm 2 1 2 = 2 := by
  have hm : (2 : ℂ) ∉ closedBall Letter.a.center 1 := by
    norm_num [mem_closedBall, dist_eq_norm, Letter.center, leftCenter,
      show (2 : ℂ) + 1 = 3 by norm_num]
  exact diskRotation_of_notMem hm

/-- A crossing really translates when the route starts on the common rim
and its second turn idles. -/
theorem rim_and_idle_crossing :
    bits 2 1 [.b, .a] 0 = [true, false] ∧
      applyWord 2 1 (crossing [.b, .a]) 2 = -2 := by
  have hb : (0 : ℂ) ∈ closedBall Letter.b.center 1 := by
    norm_num [mem_closedBall, dist_eq_norm, Letter.center, rightCenter]
  have ha : (2 : ℂ) ∉ closedBall Letter.a.center 1 := by
    norm_num [mem_closedBall, dist_eq_norm, Letter.center, leftCenter,
      show (2 : ℂ) + 1 = 3 by norm_num]
  refine ⟨by simp only [bits, hb, halfturn_right_zero, ha, decide_true, decide_false], ?_⟩
  have hz : applyWord 2 1 [.b, .a] 0 = 2 := by
    simp only [applyWord, halfturn_right_zero, halfturn_left_idle]
  linear_combination crossing_translation hz (y := (2 : ℂ)) rfl

/-- At least one of the two specified words separates zero and the half-turn
arrival even when the supplied route deliberately contains an idle turn. -/
theorem two_rim_probes :
    let q := repeatWord (crossing [.b, .a]) 2
    bits 2 1 q 0 ≠ bits 2 1 q 2 ∨ bits 2 1 (swap q) 0 ≠ bits 2 1 (swap q) 2 := by
  have hz : applyWord 2 1 [.b, .a] 0 = 2 := by
    simp only [applyWord, halfturn_right_zero, halfturn_left_idle]
  have hk : (1 : ℝ) + 1 < (2 * (2 : ℝ) - 1) * ‖applyWord 2 1 ([.b, .a] ++ undo []) 0‖ := by
    simp [undo, hz]
    norm_num
  exact two_probes le_rfl (show applyWord 2 1 [] 0 = 0 from rfl) hz 2 hk

/-- A same-displacement collision that survives the uniform depth has both
shifted endpoints beyond the budget for the two reference endpoints. -/
theorem collision_exceeds_budget {L : ℕ} {S : Set ℂ} {a b h : ℂ}
    (ha : a ∈ depthImage (5 / 2) L) (hb : b ∈ depthImage (5 / 2) L) (hn : h ≠ 0)
    (hc : Collision (5 / 2) (28 * L ^ 2 + 5 * L) S a b h) :
    L < zeroCost hc.1.1.1 ∧ L < zeroCost hc.2.1.1.1 := by
  have hne (x : ℂ) : x ≠ x + h := fun e ↦ hn (by linear_combination -e)
  exact ⟨cost_gt_of_same_five_halves ha hc.1.1.1 (hne a) hc.2.2.1,
    cost_gt_of_same_five_halves hb hc.2.1.1.1 (hne b) hc.2.2.2⟩

/-- A fixed experiment separates the two named one-turn candidates and
returns every input to its starting point. -/
theorem one_returning_word :
    ∃ w : List Letter, w.length ≤ 264 ∧ (∀ x, applyWord 5 (5 / 2) w x = x) ∧
      bits 5 (5 / 2) w 0 ≠ bits 5 (5 / 2) w (zeta - 1) := by
  have hr : (0 : ℂ) ∈ closedBall Letter.aInv.center (5 / 2) := by
    norm_num [mem_closedBall, dist_eq_norm, Letter.center, leftCenter]
  have he : applyWord 5 (5 / 2) [.aInv] 0 = zeta - 1 := by
    rw [applyWord, applyWord, Letter.perm_apply_of_mem hr, Letter.glob, Letter.center, leftCenter,
      Letter.factor, Nat.cast_ofNat, exp_two_pi_I_div_five]
    ring
  have hh : ∀ x ∈ [(0 : ℂ), zeta - 1], x ∈ depthImage (5 / 2) 1 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[.aInv], by decide, he⟩
  obtain ⟨w, hl, hw, hi⟩ := exists_returning_word_five_halves [0, zeta - 1] hh
  refine ⟨w, hl, hw, fun hs ↦ ?_⟩
  have hz := hi 0 (by simp) (zeta - 1) (by simp) hs
  exact isPrimitiveRoot_zeta.ne_one (by norm_num) (by linear_combination -hz)

end SwapTranscriptCheck

#print axioms swapLetter
#print axioms swap
#print axioms length_swap
#print axioms bits_swap_neg
#print axioms crossing
#print axioms length_crossing
#print axioms crossing_translation
#print axioms repeatWord
#print axioms length_repeatWord
#print axioms two_probes
#print axioms exists_distinguishing_word
#print axioms exists_uniform_depth
#print axioms distinguishing_word_five_halves
#print axioms same_five_halves_iff
#print axioms cost_gt_of_same_five_halves
#print axioms exists_returning_word_five_halves
#print axioms SwapTranscriptCheck.rim_and_idle_crossing
#print axioms SwapTranscriptCheck.two_rim_probes
#print axioms SwapTranscriptCheck.collision_exceeds_budget
#print axioms SwapTranscriptCheck.one_returning_word
