/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FixedLens
public import TDCSG.CriticalRadius.SeedThreshold

/-!
# A strict-orbit obstruction at the overlap maximum

For equal orders, a transcendental overlap threshold strictly above
the fixed lens radius forces an infinite strict orbit at a local maximum.
-/

public section

open Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.FixedLens

variable {n : ℕ} {p : ℂ}

theorem value_eq_seedThreshold (n : ℕ) : value n n = seedThreshold n := rfl

/-- The maximum is local in the plane whenever the maximizing seed lies
strictly inside both disks at the universal threshold. -/
theorem localMax (h : Admissible n n) (hp : entry p < overlapSuperRadius n n)
    (he : seedThreshold n p = overlapSuperRadius n n) : IsLocalMax (seedThreshold n) p := by
  have hm : IsMaxOn (seedThreshold n) {q | entry q < overlapSuperRadius n n} p := by
    intro q hq
    exact (value_le_overlapSuperRadius h (entry_le_iff.mp (le_of_lt hq))).trans_eq he.symm
  exact hm.isLocalMax ((isOpen_lt continuous_entry continuous_const).mem_nhds hp)

/-- The boundary case is stated separately so this implication needs no
quantifier elimination or arithmetic hypothesis about the lens radius. -/
theorem obstruction (h : Admissible n n) (ht : ¬ IsAlgebraic ℚ (overlapSuperRadius n n)) :
    radius n n = overlapSuperRadius n n ∨
      ∃ p ∈ closure (rimSeeds n n), seedThreshold n p = overlapSuperRadius n n ∧
        IsLocalMax (seedThreshold n) p ∧ (strictOrbit n (overlapSuperRadius n n) p).Infinite := by
  rcases (radius_le h).eq_or_lt with he | hlt
  · exact .inl he
  obtain ⟨p, hp, he⟩ := (closure_extrema h).2.1
  have hs := closure_minimal (subset_lens h) (isCompact_overlap _).isClosed
  have hm := localMax h ((entry_le_iff.mpr (hs hp)).trans_lt hlt) he
  refine .inr ⟨p, hp, he, hm, ?_⟩
  have hn : (infiniteRadii n).Nonempty :=
    ⟨_, hasInfinite_closedUnion_iff.mp (hasInfinite_firstRadius h)⟩
  change seedThreshold n p = _ at he
  rw [← he] at ht ⊢
  exact fun hf ↦ ht (isAlgebraic_seedThreshold_of_isLocalMax_of_finite_strictOrbit hn hm hf)

end TDCSG.CriticalRadius.FixedLens
