/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ObserverPenrose
public import TDCSG.Walls.PenroseGeneric

/-!
# Generic witnesses for the recovered patches
-/

@[expose] public section

open Filter Topology TDCSG.Five.Label

namespace TDCSG.Exterior

/-- A single generic shift and its negative realize all later observed patches
on a fixed ball, with parity choosing the sign. -/
theorem exists_generic_observerPenrose (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ GenericShift ε ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
      observerPenrose r k ∩ Metric.closedBall 0 R =
        penroseWindow ((-1 : ℂ) ^ k * ε) ∩ Metric.closedBall 0 R := by
  obtain ⟨N, hn⟩ := eventually_observerPenrose_eq R
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hg, he, hh⟩ := (frequently_genericShift.and_eventually (hp.and hn)).exists
  exact ⟨ε, he, hg, eventually_atTop.mpr ⟨N, hh⟩⟩

/-- Every sufficiently late patch admits a nonsingular four-window realization. -/
theorem eventually_observerPenrose_generic (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → ∃ u : ℂ, GenericShift u ∧
      observerPenrose r k ∩ Metric.closedBall 0 R = penroseWindow u ∩ Metric.closedBall 0 R := by
  obtain ⟨ε, -, hg, h⟩ := exists_generic_observerPenrose R
  filter_upwards [h] with k hk r hr
  refine ⟨_, ?_, hk r hr⟩
  rcases Nat.even_or_odd k with he | ho
  · simpa only [he.neg_one_pow, one_mul] using hg
  · simpa only [ho.neg_one_pow, neg_one_mul] using hg.neg

end TDCSG.Exterior

end
