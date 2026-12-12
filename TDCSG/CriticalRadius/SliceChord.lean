/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SliceOrders

/-!
# Equivalence of algebraic slice walks and algebraic chords

Bounded returns to one slice produce a finite list of chord words that works for
an open interval of seeds.
-/

public section

namespace TDCSG.CriticalRadius

open Set

/-- A slice walk gives an open interval containing zero on an algebraic chord, with
infinitely many reachable parameters from each seed using the same list of words. -/
theorem HasAlgebraicSliceWalk.exists_chordReach_interval {n : ℕ} {r : ℝ}
    (h : HasAlgebraicSliceWalk n r) :
    ∃ (p V : ℂ) (W : List (List Letter)) (a b : ℝ),
      V ≠ 0 ∧ IsAlgebraic ℚ p ∧ IsAlgebraic ℚ V ∧ a < 0 ∧ 0 < b ∧
        ∀ x ∈ Ioo a b, {s | ChordReach n r p V W x s}.Infinite := by
  have hn := h.ne_zero
  obtain ⟨p, V, a, c, hV, hVa, hinf, hcenter, hactive, hstep, hf, halg⟩ := h
  exact exists_chordReach_interval_of_parallel_slices hn hV hVa hinf hcenter hactive hstep hf halg

/-- A slice walk gives an algebraic chord with infinitely many reachable parameters. -/
theorem HasAlgebraicSliceWalk.hasAlgebraicChord {n : ℕ} {r : ℝ}
    (h : HasAlgebraicSliceWalk n r) : HasAlgebraicChord n r := by
  obtain ⟨p, V, W, a, b, hV, hp, hVa, ha, hb, hreach⟩ := h.exists_chordReach_interval
  exact ⟨p, V, W, hV, hp, hVa, hreach 0 ⟨ha, hb⟩⟩

/-- At every matching order and radius, algebraic slice walks and algebraic chords
exist under the same conditions. -/
theorem hasAlgebraicSliceWalk_iff_hasAlgebraicChord {n : ℕ} {r : ℝ} :
    HasAlgebraicSliceWalk n r ↔ HasAlgebraicChord n r := by
  exact ⟨HasAlgebraicSliceWalk.hasAlgebraicChord, HasAlgebraicChord.hasAlgebraicSliceWalk⟩

/-- A slice walk gives an open segment of seeds with infinite physical orbits. -/
theorem HasAlgebraicSliceWalk.exists_infinite_orbit_segment {n : ℕ} {r : ℝ}
    (h : HasAlgebraicSliceWalk n r) :
    ∃ (p V : ℂ) (a b : ℝ),
      V ≠ 0 ∧ IsAlgebraic ℚ p ∧ IsAlgebraic ℚ V ∧ a < 0 ∧ 0 < b ∧
        ∀ x ∈ Ioo a b, (orbit n n r r (p + (x : ℂ) * V)).Infinite := by
  obtain ⟨p, V, W, a, b, hV, hp, hVa, ha, hb, hreach⟩ := h.exists_chordReach_interval
  exact ⟨p, V, a, b, hV, hp, hVa, ha, hb, fun x hx ↦
    infinite_orbit_of_infinite_chordReach_at hV (hreach x hx)⟩

end TDCSG.CriticalRadius
