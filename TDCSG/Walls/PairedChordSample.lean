/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedChordBasic
public import TDCSG.Walls.PortalPenroseGrid
import TDCSG.CriticalRadius.ChordReach

/-!
# Sampling a two-site Penrose code

The sampled grid takes at most ten Penrose edges per positive unit step.
Both sites follow the same concatenation.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- One bounded common word per directed Penrose edge. -/
def PairPenroseBound (k : ℕ) (r : ℝ) (B : ℕ) (f : ℂ → ℂ × ℂ) : Prop :=
  ∀ x y, PenroseEdge k x y → ∃ w : List Letter, w.length ≤ B ∧
    applyWord 5 r w (f x).1 = (f y).1 ∧ applyWord 5 r w (f x).2 = (f y).2

variable {k B : ℕ} {r : ℝ} {f : ℂ → ℂ × ℂ}

/-- A walk of length `m` has a common word of length at most `m * B`. -/
theorem PairPenroseBound.walk (h : PairPenroseBound k r B f)
    {x y : ℂ} {m : ℕ} (p : PenroseWalk k m x y) :
    ∃ w : List Letter, w.length ≤ m * B ∧
      applyWord 5 r w (f x).1 = (f y).1 ∧ applyWord 5 r w (f x).2 = (f y).2 := by
  induction p with
  | nil => exact ⟨[], Nat.zero_le _, rfl, rfl⟩
  | cons e _ ih =>
    obtain ⟨w, hw, he, he'⟩ := h _ _ e
    obtain ⟨v, hv, ht, ht'⟩ := ih
    exact ⟨w ++ v, by rw [List.length_append, Nat.succ_mul]; omega,
      by rw [applyWord_append, he, ht], by rw [applyWord_append, he', ht']⟩

/-- Restricting to one sampled quadrant preserves bounded common words. -/
theorem PairPenroseBound.grid (h : PairPenroseBound k r B f) :
    ∃ g : ℕ × ℕ → ℂ, Function.Injective g ∧ (∀ p, g p ∈ penroseSide k) ∧
      PairGrid r (10 * B) (f ∘ g) := by
  obtain ⟨g, hi, hg, he⟩ := exists_penrose_grid k
  refine ⟨g, hi, hg, fun i j ↦ ?_⟩
  have step {x y : ℂ} (p : ∃ m ≤ 10, PenroseWalk k m x y) :
      ∃ w : List Letter, w.length ≤ 10 * B ∧
        applyWord 5 r w (f x).1 = (f y).1 ∧ applyWord 5 r w (f x).2 = (f y).2 := by
    obtain ⟨m, hm, hp⟩ := p
    obtain ⟨w, hw, hv⟩ := h.walk hp
    exact ⟨w, hw.trans (Nat.mul_le_mul_right _ hm), hv⟩
  exact ⟨step (he i j).1, step (he i j).2⟩

end TDCSG.Five.Label

end
