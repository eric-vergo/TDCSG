/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicLines
public import TDCSG.CriticalRadius.QuarticReturns
import TDCSG.CriticalRadius.EnclosingDisk
import TDCSG.CriticalRadius.Nonempty

/-!
# Orders admitting algebraic slice walks

An algebraic chord with infinitely many reachable returns gives an algebraic slice walk.
The quartic orders admit such chords at the critical radius, and every order at least
seven admits one at radius `29`.
-/

@[expose] public section

open Complex Set

namespace TDCSG.CriticalRadius

/-- A nondegenerate chord with algebraic seed and direction whose finite list of return
words reaches infinitely many parameters. -/
def HasAlgebraicChord (n : ℕ) (r : ℝ) : Prop :=
  ∃ (p V : ℂ) (W : List (List Letter)), V ≠ 0 ∧ IsAlgebraic ℚ p ∧ IsAlgebraic ℚ V ∧
    {s | ChordReach n r p V W 0 s}.Infinite

/-- An algebraic chord with infinitely many reachable parameters gives an algebraic slice
walk at the same radius. -/
theorem HasAlgebraicChord.hasAlgebraicSliceWalk {n : ℕ} {r : ℝ}
    (h : HasAlgebraicChord n r) : HasAlgebraicSliceWalk n r := by
  obtain ⟨p, V, W, hV, hp, hVa, hreach⟩ := h
  exact hasAlgebraicSliceWalk_of_chordReach hV hp hVa hreach

/-- The quartic orders have algebraic chords at their critical radii. -/
theorem hasAlgebraicChord_criticalRadius_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : HasAlgebraicChord n (criticalRadius n) :=
  exists_infinite_chordReach_criticalRadius_with_algebraic_chord hn

/-- The quartic orders have algebraic slice walks at their critical radii. -/
theorem hasAlgebraicSliceWalk_criticalRadius_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : HasAlgebraicSliceWalk n (criticalRadius n) :=
  (hasAlgebraicChord_criticalRadius_of_mem_quartic_orders hn).hasAlgebraicSliceWalk

/-- At a quartic order, algebraic slice walks exist exactly from the critical radius
upwards. -/
theorem hasAlgebraicSliceWalk_iff_of_mem_quartic_orders {n : ℕ} {r : ℝ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    HasAlgebraicSliceWalk n r ↔ criticalRadius n ≤ r :=
  ⟨fun h ↦ criticalRadius_le h.infinite_GG,
    (hasAlgebraicSliceWalk_criticalRadius_of_mem_quartic_orders hn).mono⟩

/-- At radius `29`, every order at least seven has an algebraic chord with infinitely
many reachable parameters. -/
theorem hasAlgebraicChord_twentyNine_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    HasAlgebraicChord n 29 := by
  obtain ⟨W, hV, hreach⟩ := exists_infinite_chordReach_twentyNine_of_seven_le hn
  have hn₀ : n ≠ 0 := by omega
  have hu : IsAlgebraic ℚ (Letter.factor n .a) :=
    isAlgebraic_of_pow_eq_one hn₀ (exp_rotationAngle_pow_self hn₀)
  exact ⟨0, _, W, hV, isAlgebraic_zero,
    (isAlgebraic_natCast 2).mul (isAlgebraic_one.sub hu), hreach⟩

/-- Some radius admits an algebraic slice walk exactly for order five and the orders
at least seven. -/
theorem exists_hasAlgebraicSliceWalk_iff {n : ℕ} :
    (∃ r, HasAlgebraicSliceWalk n r) ↔ n = 5 ∨ 7 ≤ n := by
  refine ⟨fun ⟨_, hw⟩ ↦ hw.order, fun hn ↦ ?_⟩
  rcases hn with rfl | hn
  · exact ⟨_, hasAlgebraicSliceWalk_criticalRadius_of_mem_quartic_orders (n := 5) (by decide)⟩
  · exact ⟨29, (hasAlgebraicChord_twentyNine_of_seven_le hn).hasAlgebraicSliceWalk⟩

end TDCSG.CriticalRadius

end
