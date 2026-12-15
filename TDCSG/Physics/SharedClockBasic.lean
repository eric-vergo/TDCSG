/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ThickClockPhase

/-!
# One disk word for several registrations of a marked clock
-/

@[expose] public noncomputable section

open Equiv TDCSG.Physics.SpinMask TDCSG.Physics.SensorBlocks TDCSG.Physics.ThickClock

namespace TDCSG.Physics.SharedClock

variable {p : ℕ} [NeZero p] {u : Circle} {R : ℝ} {T : Set (ZMod p)}
  {a b c d : ZMod p} {w : Word}

/-- Shift the active mask by s ticks. The physical tick labelled i becomes i − s. -/
def phase (u : Circle) (s : ZMod p) : Circle := u * ZMod.toCircle (-s)

/-- Every allowed registration must use the same signed word. -/
def Shared (u : Circle) (R : ℝ) (T : Set (ZMod p)) (a b c d : ZMod p) (w : Word) : Prop :=
  ∀ s ∈ T, Moves (phase u s) R a b c d w

/-- The shift set is disjoint from its translate by e. -/
def Clear (T : Set (ZMod p)) (e : ZMod p) : Prop := ∀ s ∈ T, s + e ∉ T

theorem site_phase (u : Circle) (s i : ZMod p) : site (phase u s) i = site u (i - s) := by
  rw [site, site, phase, Circle.coe_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    show i - s = -s + i by abel, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

theorem active_phase (s i : ZMod p) : Active (phase u s) R i ↔ Active u R (i - s) := by
  simp only [Active, site_phase]

theorem moves_phase (s : ZMod p) :
    Moves (phase u s) R a b c d w ↔ Moves u R (a - s) (b - s) (c - s) (d - s) w := by
  simp only [Moves, site_phase]

/-- A common word gives a partial permutation on the original register. -/
theorem shared_iff :
    Shared u R T a b c d w ↔ ∀ s ∈ T, Moves u R (a - s) (b - s) (c - s) (d - s) w := by
  simp only [Shared, moves_phase]

/-- Coincident input ticks force coincident outputs and conversely, since the
planar disk action is invertible. No radius hypothesis is needed for this test. -/
theorem necessary (hne : d - c ≠ b - a) (h : Shared u R T a b c d w) :
    Clear T (b - a) ∧ Clear T (d - c) := by
  have he (s t : ZMod p) (hs : s ∈ T) (ht : t ∈ T) :
      a - s = b - t ↔ c - s = d - t := by
    rw [← (site_injective u).eq_iff, ← (eval p 2 R w).1.injective.eq_iff,
      ((shared_iff.mp h) s hs).1, ((shared_iff.mp h) t ht).2, (site_injective u).eq_iff]
  constructor
  · intro s hs ht
    have hc := (he s _ hs ht).mp (by abel)
    exact hne (by linear_combination (norm := abel) -hc)
  intro s hs ht
  have ha := (he s _ hs ht).mpr (by abel)
  exact hne (by linear_combination (norm := abel) ha)

/-- Equal directed separations require at most one signed power at every phase. -/
theorem translation (hR : 1 ≤ R) (he : d - c = b - a) (u : Circle) (T : Set (ZMod p)) :
    Shared u R T a b c d [(false, (a - c).val)] := by
  intro s _
  simp only [Moves, eval_single, gate_zpow_fst (zero_le_one.trans hR), center, Bool.false_eq_true,
    ↓reduceIte, shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_cancel, true_and]
  congr 1
  linear_combination (norm := abel) -he

end TDCSG.Physics.SharedClock
