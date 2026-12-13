/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Portal
public import Mathlib.Data.Set.Card
import TDCSG.Walls.StarLowerAffine
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Bounded edge words on a square grid

Every positive coordinate step inside a finite square must be realized by a
word of at most `B` letters. This condition persists when increasing the radius
because one can first delete all inactive letters along the given edge.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- The bound concerns exactly the two positive steps inside the square
`[0,N) × [0,N)`. No condition is imposed outside the square. -/
def GridBound (r : ℝ) (B N : ℕ) (f : ℕ × ℕ → ℂ) : Prop :=
  ∀ i < N, ∀ j < N,
    (i + 1 < N → ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f (i, j)) = f (i + 1, j)) ∧
    (j + 1 < N → ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f (i, j)) = f (i, j + 1))

/-- A point of the plane has at most `J` preimages in the given square. -/
def GridFibers (J N : ℕ) (f : ℕ × ℕ → ℂ) : Prop :=
  ∀ z, {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p = z}.ncard ≤ J

/-- Every word up to the edge budget misses the forbidden set, even the empty word. -/
def GridGood (D : Set ℂ) (B : ℕ) (z : ℂ) : Prop :=
  ∀ w : List Letter, w.length ≤ B → applyWord 5 (criticalRadius 5) w z ∉ D

/-- Deleting inactive letters preserves the edge bound at all larger radii. -/
theorem GridBound.mono_radius {r s : ℝ} {B N : ℕ} {f : ℕ × ℕ → ℂ}
    (h : GridBound r B N f) (hrs : r ≤ s) : GridBound s B N f := by
  have step {a b : ℂ} (he : ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w a = b) :
      ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 s w a = b := by
    obtain ⟨w, hw, he⟩ := he
    obtain ⟨v, hv, ht, he'⟩ := exists_short_globalWord r w a
    exact ⟨v, hv.trans hw, (IntervalWalk.applyWord_eq_globalWord_of_valid
      (ht.mono hrs)).trans (he'.trans he)⟩
  intro i hi j hj
  obtain ⟨hs, ht⟩ := h i hi j hj
  exact ⟨fun h' ↦ step (hs h'), fun h' ↦ step (ht h')⟩

end TDCSG.Five.Label
