/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

/-!
# Downstream checks for joint returning tests
-/

open Metric TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Scan
open TDCSG.Scan.JointProbe TDCSG.Five.EdgeTranscript

namespace JointProbeCheck

local notation "r₅" => (5 / 2 : ℝ)

/-- A single disk reading fails even for one-turn arrivals. Repeating an entry
does not enlarge the returning budget of the two distinct candidates. -/
theorem one_turn_pair :
    ∃ z ∈ depthImage r₅ 1, z ≠ 0 ∧ Same 5 r₅ 1 0 z ∧
      ∃ w : List Letter, w.length ≤ 66 ∧ (∀ x, applyWord 5 r₅ w x = x) ∧
        bits 5 r₅ w 0 ≠ bits 5 r₅ w z := by
  have h₀ (l : Letter) : (0 : ℂ) ∈ closedBall l.center r₅ := by
    cases l <;> norm_num [mem_closedBall, Letter.center, leftCenter, rightCenter]
  have hz : zeta - 1 ∈ depthImage r₅ 1 := by
    refine ⟨[.aInv], le_rfl, ?_⟩
    rw [applyWord, applyWord, Letter.perm_apply_of_mem (h₀ _), Letter.glob, Letter.center,
      leftCenter, Letter.factor, Nat.cast_ofNat, exp_two_pi_I_div_five]
    ring
  have hnorm : ‖zeta - 1‖ = shortChord := norm_sub_rev ..
  have hne := norm_pos_iff.mp (hnorm.trans_gt shortChord_pos)
  have hm (l : Letter) : zeta - 1 ∈ closedBall l.center r₅ := by
    have hc : ‖l.center‖ = 1 := by cases l <;> simp [Letter.center, leftCenter, rightCenter]
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le ..).trans ?_
    rw [hnorm, hc]
    nlinarith [shortChord_sq, Real.one_lt_goldenRatio]
  refine ⟨zeta - 1, hz, hne, ?_, ?_⟩
  · rintro (_ | ⟨l, _ | ⟨j, u⟩⟩) hw
    · rfl
    · exact bits_cons_eq.mpr ⟨iff_of_true (h₀ l) (hm l), rfl⟩
    · simp at hw
  · have hs : ∀ x ∈ [(0 : ℂ), zeta - 1, 0], x ∈ depthImage r₅ 1 := by
      simp [hz, show (0 : ℂ) ∈ depthImage r₅ 1 from ⟨[], by decide, rfl⟩]
    obtain ⟨w, hl, hr, hi⟩ := returning_five_halves [0, zeta - 1, 0] hs
    have hcard : [(0 : ℂ), zeta - 1, 0].toFinset.card = 2 := by
      simp [Finset.card_pair hne]
    rw [hcard] at hl
    exact ⟨w, hl, hr, fun he ↦ hne (hi 0 (by simp) _ (by simp) he).symm⟩

/-- A preset decoder for the whole arrival set handles arbitrary incidence
tables. Its operation does not determine which table should be supplied. -/
theorem all_relations :
    ∃ C : ℕ, ∀ L : ℕ, ∃ (w : List Letter) (f : List Bool → ℂ),
      w.length ≤ 2 * ((depthImage r₅ L).ncard - 1) * (C * L) ∧
      (∀ x, applyWord 5 r₅ w x = x) ∧
      ∀ R : ℂ → ℂ → Prop, ∀ x ∈ depthImage r₅ L, ∀ y ∈ depthImage r₅ L,
        R (f (bits 5 r₅ w x)) (f (bits 5 r₅ w y)) ↔ R x y := by
  obtain ⟨C, hc⟩ := returning_linear
  refine ⟨C, fun L ↦ ?_⟩
  have h := finite_depthImage r₅ L
  obtain ⟨F, -, -, hb, hr, hi⟩ := hc L h.toFinset (by simp)
  rw [Set.Finite.coe_toFinset] at hi
  obtain ⟨f, hf⟩ := read_relation hi
  refine ⟨_, f, ?_, hr, hf⟩
  rw [Set.ncard_eq_toFinset_card _ h]
  exact hb.trans (Nat.mul_le_mul_left _ (min_le_left ..))

/-- Even without a query-count bound the same false side fools every
depth-limited accepting rule. Its two endpoints remain within budget. -/
theorem adaptive_control (m : ℕ) :
    ∃ (k C : ℕ) (x y : ℂ), PenroseEdge m x y ∧
      ∀ N : ℕ, ∃ h : ℂ,
        let a := chordScale k * x
        let b := chordScale k * y
        (∀ z ∈ [a, b, a + h, b + h], z ∈ depthImage r₅ (C * (N + 1) ^ 2)) ∧
        (¬ ∃ u v, PenroseEdge m u v ∧ chordScale k * u = a + h ∧ chordScale k * v = b + h) ∧
        ∀ f : Rule, (∀ s q, f s = .inr q → q.word.length + 1 ≤ N) →
          Halts r₅ f a b [] true → Halts r₅ f (a + h) (b + h) [] true := by
  obtain ⟨k, C, _, _, _, ⟨x, y, hp, rfl, rfl⟩, -, -, -, hc⟩ := placed_control m
  refine ⟨k, C, x, y, hp, fun N ↦ ?_⟩
  obtain ⟨h, -, ht, -, -, hb⟩ := hc N
  refine ⟨h, hb, ?_, fun _ hf ↦ transfer_run hf ht⟩
  rintro ⟨u, _, hu, he, -⟩
  exact ht.1.2 ⟨u, hu.1, he⟩

/-- Any single experiment that distinguishes the entire quadratic budget
must exceed the chosen depth, even without a return requirement. -/
theorem depth_obstruction :
    ∃ C : ℕ, ∀ (N : ℕ) (w : List Letter),
      Set.InjOn (bits 5 r₅ w) (depthImage r₅ (C * (N + 1) ^ 2)) → N < w.length := by
  obtain ⟨C, hc⟩ := common_budget_collision
  refine ⟨C, fun N w hi ↦ ?_⟩
  obtain ⟨y, hy, hne, h⟩ := hc N
  exact lt_of_not_ge fun hw ↦ hne (hi ⟨[], Nat.zero_le _, rfl⟩ hy (h w hw)).symm

end JointProbeCheck

#print axioms records
#print axioms exists_menu
#print axioms exists_schedule
#print axioms returning_five_halves
#print axioms read_relation
#print axioms net_translation
#print axioms cutting_disk
#print axioms seed_resolution
#print axioms linear_depth
#print axioms common_budget_collision
#print axioms placed_control
#print axioms returning_linear
#print axioms transfer_run
#print axioms JointProbeCheck.one_turn_pair
#print axioms JointProbeCheck.all_relations
#print axioms JointProbeCheck.adaptive_control
#print axioms JointProbeCheck.depth_obstruction
