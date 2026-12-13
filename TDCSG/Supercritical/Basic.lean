/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Group

/-!
# Orbit questions for equal radii

The seed domain varies independently of the action. Both generators always act on closed
disks, and density always means that the orbit closure contains their entire union.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Supercritical

/-- The union of the two closed disks. -/
noncomputable def closedUnion (r : ℝ) : Set ℂ := diskUnion r r

/-- The union of the two open disks. -/
noncomputable def openUnion (r : ℝ) : Set ℂ := ball leftCenter r ∪ ball rightCenter r

/-- The common part of the two closed disks. -/
noncomputable def overlap (r : ℝ) : Set ℂ := leftDisk r ∩ rightDisk r

/-- The orbit of the seed approximates every point of the closed union. -/
def DenseOrbit (m n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  closedUnion r ⊆ closure (orbit m n r r p)

/-- Some seed in the domain has an infinite orbit. -/
def HasInfinite (m n : ℕ) (r : ℝ) (D : Set ℂ) : Prop :=
  ∃ p ∈ D, (orbit m n r r p).Infinite

/-- The domain is inhabited and every seed in it has an infinite orbit. -/
def AllInfinite (m n : ℕ) (r : ℝ) (D : Set ℂ) : Prop :=
  D.Nonempty ∧ ∀ p ∈ D, (orbit m n r r p).Infinite

/-- Some seed in the domain has a dense orbit. -/
def HasDense (m n : ℕ) (r : ℝ) (D : Set ℂ) : Prop :=
  ∃ p ∈ D, DenseOrbit m n r p

/-- The domain is inhabited and every seed in it has a dense orbit. -/
def AllDense (m n : ℕ) (r : ℝ) (D : Set ℂ) : Prop :=
  D.Nonempty ∧ ∀ p ∈ D, DenseOrbit m n r p

end TDCSG.Supercritical
