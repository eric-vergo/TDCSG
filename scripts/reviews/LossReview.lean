/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream tests for golden singleton recovery and fivefold probe depth -/

open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.EdgeTranscript TDCSG.Five.Label TDCSG.Scan
open TDCSG.Tiling.GoldenBell TDCSG.Tiling.GoldenLeak
open TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak
open scoped InnerProductSpace

namespace TDCSG.Review.Loss

local notation "r₅" => (5 / 2 : ℝ)

def before_tail : Fin 132 := 11

def at_tail : Fin 132 := 12

/-- The first site at the smallest legal block size is completely dephased. -/
theorem first_bell_loss : bellLoss 1 (0 : Fin 12) = (1 / 2 : ℝ) := by
  have h := bit_difference (by decide : 0 < 1) (0 : Fin 12)
  have hbits : word 12 false 1 0 = true ∧ word 12 true 1 0 = false := by
    cases hf : word 12 false 1 0 <;> cases ht : word 12 true 1 0 <;>
      first | decide | norm_num [hf, ht] at h
  have hi : Finset.Ico 1 (2 * 1) = ({1} : Finset ℕ) := by decide
  norm_num [bellLoss, probability_eq_sum, hi, TDCSG.Tiling.GoldenLeak.weight, hbits.1, hbits.2]

/-- The final leaking site still has positive optimal loss at the first block
size covered by the uniform upper bound. -/
theorem last_leaking_site :
    1 / (4 * (6 : ℝ) ^ 4) ≤ bellLoss 6 before_tail ∧ bellLoss 6 before_tail ≤ 1 / (6 : ℝ) ^ 4 :=
  ⟨bellLoss_ge (by decide) (by decide) (by decide), bellLoss_le (by decide) (by decide) _⟩

/-- The next site admits exact recovery of every matrix unit in the repository's
general recovery definition. -/
theorem first_perfect_site :
    ∃ D : Decoder Bool (Survivor at_tail) Bool, Recovers D (branch (column 6 132) {at_tail}) := by
  have hm : 0 < (6 : ℕ) := by decide
  have hn : 24 * 6 - 12 ≤ (132 : ℕ) := by decide
  have hz := (bellLoss_eq_zero_iff hm hn at_tail).mpr (by decide)
  have hc : coherence 6 at_tail false true = 1 := by
    rw [bellLoss_eq_coherence hm hn] at hz
    linarith
  have hc' : coherence 6 at_tail true false = 1 := by
    simpa only [coherence, mul_comm] using hc
  have hall (i j : Bool) : coherence 6 at_tail i j = 1 := by
    cases i <;> cases j
    · exact coherence_self hm hn _ _
    · exact hc
    · exact hc'
    · exact coherence_self hm hn _ _
  obtain ⟨D, hD⟩ := exists_decodes hm hn at_tail
  refine ⟨D, hD.matrix_units.1, fun i j a b ↦ ?_⟩
  rw [hD.matrix_units.2, hall, Complex.ofReal_one]

/-- A two-element candidate set defeats every word of the prescribed depth,
although some globally returning word separates it. -/
theorem short_collision_long_schedule :
    ∃ C : ℕ, ∀ N : ℕ, ∃ y ∈ depthImage r₅ (C * (N + 1) ^ 2), y ≠ 0 ∧
      Same 5 r₅ N 0 y ∧ ∃ w : List Letter, N < w.length ∧
        (∀ x, applyWord 5 r₅ w x = x) ∧ bits 5 r₅ w 0 ≠ bits 5 r₅ w y := by
  obtain ⟨C, hC⟩ := JointProbe.common_budget_collision
  obtain ⟨_, hSchedule⟩ := JointProbe.returning_linear
  refine ⟨C, fun N ↦ ?_⟩
  obtain ⟨y, hy, hne, hSame⟩ := hC N
  let S : Finset ℂ := {0, y}
  have hS : ∀ x ∈ S, x ∈ depthImage r₅ (C * (N + 1) ^ 2) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨[], Nat.zero_le _, rfl⟩
    · simpa only [Finset.mem_singleton.mp hx] using hy
  obtain ⟨F, _, _, _, hReturn, hInjective⟩ := hSchedule _ S hS
  have hSep : bits 5 r₅ (schedule F) 0 ≠ bits 5 r₅ (schedule F) y :=
    fun he ↦ hne (hInjective (Finset.mem_insert_self ..) (by simp [S]) he).symm
  exact ⟨y, hy, hne, hSame, schedule F, lt_of_not_ge fun h ↦ hSep (hSame _ h),
    hReturn, hSep⟩

/-- True and false placed pairs have the same halting behavior for every
depth-bounded rule, from any history. The true edge and its transport are fixed
before the depth is supplied. -/
theorem placed_halts_iff (m : ℕ) :
    ∃ (k C : ℕ) (a b : ℂ) (w : List Letter),
      (∃ x y, PenroseEdge m x y ∧ chordScale k * x = a ∧ chordScale k * y = b) ∧
      ∀ N : ℕ, ∃ h : ℂ, h ≠ 0 ∧ b + h - (a + h) = b - a ∧
        applyWord 5 r₅ w a = b ∧ applyWord 5 r₅ w (a + h) = b + h ∧
        a + h ∉ ((chordScale k * ·) '' penroseSide m) ∧
        b + h ∉ ((chordScale k * ·) '' penroseSide m) ∧
        (∀ x ∈ [a, b, a + h, b + h], x ∈ depthImage r₅ (C * (N + 1) ^ 2)) ∧
        ∀ (f : Rule) (t : List Bool) (out : Bool),
          (∀ s q, f s = .inr q → q.word.length + 1 ≤ N) →
          (Halts r₅ f a b t out ↔ Halts r₅ f (a + h) (b + h) t out) := by
  obtain ⟨k, C, a, b, w, hplaced, _, _, htransport, hControl⟩ := JointProbe.placed_control m
  refine ⟨k, C, a, b, w, hplaced, fun N ↦ ?_⟩
  obtain ⟨h, hne, hc, _, htransport', hbudget⟩ := hControl N
  refine ⟨h, hne, by ring, htransport, htransport', hc.1.2, hc.2.1.2, hbudget,
    fun f t out hf ↦ ⟨JointProbe.transfer_run hf hc, ?_⟩⟩
  intro hr
  induction hr with
  | stop hs => exact .stop hs
  | ask hq _ ih =>
    refine .ask hq ?_
    rw [PricedEdge.probe_answer_eq_of_same (hf _ _ hq) hc.2.2.1 hc.2.2.2]
    exact ih

#print axioms TDCSG.Tiling.GoldenBell.inverse_fourth
#print axioms TDCSG.Tiling.GoldenBell.worst_site
#print axioms TDCSG.Tiling.GoldenBell.Decodes.reference
#print axioms TDCSG.Tiling.GoldenBell.bellLoss_eq_zero_iff
#print axioms JointProbe.seed_resolution
#print axioms JointProbe.returning_linear
#print axioms JointProbe.common_budget_collision
#print axioms JointProbe.placed_control
#print axioms JointProbe.transfer_run
#print axioms first_bell_loss
#print axioms last_leaking_site
#print axioms first_perfect_site
#print axioms short_collision_long_schedule
#print axioms placed_halts_iff

end TDCSG.Review.Loss
