/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalLens

/-!
# Critical portals and the corresponding orbit points

A portal is a weight-zero label on a chosen integer level of coordinate zero
whose physical projection lies near one of four translated lens tips. A portal
level is one where every crossing edge away from the portals has a leaf end.

The exceptional orbit points are the five left-centred frames over each
portal. The containing strip uses both centres and has one extra layer in
coordinate one for the right-centred frames.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

/-- Possible limiting positions of the lower endpoint relative to the window centre. -/
noncomputable def portalOffset : Fin 4 → ℂ :=
  ![-portalTip 1, -portalTip 4, portalTip 1 - 1, portalTip 4 - 1]

/-- A lower endpoint on the level and near one of the four limiting positions. -/
def IsPortal (x : ℂ) (ε : ℝ) (m : ℤ) (n : Label) : Prop :=
  weight n = 0 ∧ n 0 = m ∧ ∃ i : Fin 4, ‖proj n - (x + portalOffset i)‖ < ε

/-- Away from the portals, edges crossing this level have a leaf end. -/
def PortalLevel (x : ℂ) (ε : ℝ) (m : ℤ) : Prop :=
  ∀ n : Label, n 0 = m → CenterEdge R x n (n + basis 0) → ¬IsPortal x ε m n →
    (∀ w, (centerGraph R x).Adj n w → w = n + basis 0) ∨
    (∀ w, (centerGraph R x).Adj (n + basis 0) w → w = n)

/-- The forbidden points over the two cuts within a coordinate-one budget. -/
def portalBad (x : ℂ) (ε : ℝ) (lo hi : ℤ) (N : ℕ) : Set ℂ :=
  {y | ∃ (n : Label) (j : Fin 5), (IsPortal x ε lo n ∨ IsPortal x ε hi n) ∧
    |n 1| ≤ (N : ℤ) ∧ y = leftCenter + 2 * (x - proj n) / dir j}

/-- Orbit frames within one step of the slab and within the coordinate-one budget. -/
def portalStrip (x : ℂ) (lo hi : ℤ) (N : ℕ) : Set ℂ :=
  {y | ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ (j : Fin 5) (n : Label),
    (weight n = 0 ∨ weight n = 1) ∧ InWindow R x n ∧ lo ≤ n 0 ∧ n 0 ≤ hi + 1 ∧
    |n 1| ≤ (N : ℤ) + 1 ∧ y = c + 2 * (x - proj n) / dir j}

end TDCSG.Five.Label
