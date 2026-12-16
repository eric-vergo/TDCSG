/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.JointProbeBasic
public import TDCSG.Walls.JointProbeLinear
public import TDCSG.Walls.JointProbeLower

/-!
# Joint returning tests for fivefold arrivals
-/

@[expose] public section

open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.EdgeTranscript

namespace TDCSG.Scan.JointProbe

local notation "r₅" => (5 / 2 : ℝ)

/-- Each fixed list of bounded arrivals admits a predetermined menu of
linear-depth tests, performed as a single globally returning word. -/
theorem returning_linear :
    ∃ C : ℕ, ∀ (L : ℕ) (S : Finset ℂ), (∀ x ∈ S, x ∈ depthImage r₅ L) →
      let D := min (C * L) (28 * L ^ 2 + 5 * L)
      ∃ F : List (List Letter), F.length ≤ S.card - 1 ∧
        (∀ w ∈ F, w.length ≤ D) ∧ (schedule F).length ≤ 2 * (S.card - 1) * D ∧
        (∀ x, applyWord 5 r₅ (schedule F) x = x) ∧ Set.InjOn (bits 5 r₅ (schedule F)) ↑S := by
  obtain ⟨C, hC⟩ := linear_depth
  refine ⟨C, fun L S hS ↦ exists_schedule ?_⟩
  intro x hx y hy
  rw [Nat.min_def]
  split
  · exact hC L x (hS x hx) y (hS y hy)
  · exact (SwapTranscript.same_five_halves_iff (hS x hx) (hS y hy)).mp

/-- Every adaptive run whose queries have bounded depth transfers across
a collision at that depth, with no limit on the number of questions. -/
theorem transfer_run {N : ℕ} {f : Rule} {a b h : ℂ} {S : Set ℂ}
    {t : List Bool} {out : Bool} (hf : ∀ s q, f s = .inr q → q.word.length + 1 ≤ N)
    (hc : Collision r₅ N S a b h) (ht : Halts r₅ f a b t out) :
    Halts r₅ f (a + h) (b + h) t out := by
  induction ht with
  | stop hs => exact .stop hs
  | ask hq _ ih =>
    refine .ask hq ?_
    rw [← PricedEdge.probe_answer_eq_of_same (hf _ _ hq) hc.2.2.1 hc.2.2.2]
    exact ih

end TDCSG.Scan.JointProbe

end
