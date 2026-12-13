/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
public import TDCSG.Supercritical.Basic
public import TDCSG.Suspension.Sheets

/-!
# Bounded common words on a pair of sites

Each edge uses one list of actual turns. A letter can be active at just one
of the two current positions.
-/

@[expose] public section

namespace TDCSG.Five.Label

open scoped goldenRatio

/-- The second rotated sheet on a window of width `4 - 2φ`, indexed by an irrational rotation. -/
noncomputable def pairTrack (x : ℝ) (i : ℕ) : ℂ :=
  Suspension.sheet 2 (3 - 2 * φ + (4 - 2 * φ) * Int.fract (x + i * (φ - 1)))

/-- A quadrant whose positive edges are realized simultaneously on both sites. -/
def PairGrid (r : ℝ) (B : ℕ) (f : ℕ × ℕ → ℂ × ℂ) : Prop :=
  ∀ i j : ℕ,
    (∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f (i, j)).1 = (f (i + 1, j)).1 ∧
      applyWord 5 r w (f (i, j)).2 = (f (i + 1, j)).2) ∧
    (∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f (i, j)).1 = (f (i, j + 1)).1 ∧
      applyWord 5 r w (f (i, j)).2 = (f (i, j + 1)).2)

/-- Advancing one sequence admits one word per index which fixes the whole other sequence. -/
def PairControl (r : ℝ) (B : ℕ) (x y : ℕ → ℂ) : Prop :=
  ∀ i, ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (x i) = x (i + 1) ∧
    ∀ j, applyWord 5 r w (y j) = y j

end TDCSG.Five.Label

end
