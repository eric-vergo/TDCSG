/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Nonempty
public import TDCSG.CriticalRadius.StrictSplit

/-!
# Chord distances of split contacts

A transcendental critical radius forces two split contacts whose pulled-back offsets are at
a transcendental distance. Algebraicity of these distances for a single infinite strict orbit
therefore suffices to prove algebraicity of the critical radius.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- The offsets from the seed to disk centers pulled back through limiting affine frames
at boundary contacts whose full orbits split into disjoint infinite strict orbits. -/
def splitContacts (n : ℕ) (r : ℝ) (p : ℂ) : Set ℂ :=
  {d | ∃ u : ℂ, u ^ n = 1 ∧
    ∃ x ∈ closure {x | ∃ b : ℂ, ReachableFrame n r p (u, b) ∧ u * p + b = x},
    ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      dist x c = r ∧ HasStrictSplit n r x ∧ d = (c - x) / u}

/-- All split-contact offsets have length `r`. -/
theorem splitContacts_subset_sphere {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0) :
    splitContacts n r p ⊆ sphere 0 r := by
  rintro d ⟨u, hu, x, _, c, _, hxc, _, rfl⟩
  rw [mem_sphere, dist_zero_right, norm_div, norm_eq_one_of_pow_eq_one hu hn, div_one,
    ← dist_eq_norm, dist_comm, hxc]

/-- Every open disk of radius `criticalRadius n` misses a split-contact offset if that radius
is transcendental and the seed has an infinite strict orbit there. -/
theorem exists_le_dist_splitContacts_of_not_isAlgebraic_criticalRadius {n : ℕ} {p : ℂ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) (v : ℂ) :
    let r := criticalRadius n
    ∃ d ∈ splitContacts n r p, r ≤ dist v d := by
  let r := criticalRadius n
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_iff_exists_infinite_strictOrbit.2 ⟨p, hp⟩⟩
  obtain ⟨u, hu, x, hx, c, hc, hxc, hout, hs⟩ :=
    exists_split_contact_of_not_isAlgebraic_criticalRadius hr hp v
  refine ⟨(c - x) / u, ⟨u, hu, x, hx, c, hc, hxc, hs, rfl⟩, ?_⟩
  have hnorm := norm_eq_one_of_pow_eq_one hu hn
  have hune : u ≠ 0 := norm_ne_zero_iff.1 (hnorm.trans_ne one_ne_zero)
  have heq : v - (c - x) / u = (x + u * v - c) / u := by
    apply (eq_div_iff hune).2
    rw [sub_mul, div_mul_cancel₀ _ hune]
    ring
  rwa [dist_eq_norm, heq, norm_div, hnorm, div_one, ← dist_eq_norm]

/-- At a transcendental critical radius, some pair of split-contact offsets of any seed with
an infinite strict orbit is at a transcendental distance. -/
theorem exists_not_isAlgebraic_dist_splitContacts {n : ℕ} {p : ℂ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) :
    let S := splitContacts n (criticalRadius n) p
    ∃ a ∈ S, ∃ b ∈ S, ¬ IsAlgebraic ℚ (dist a b) := by
  let r := criticalRadius n
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_iff_exists_infinite_strictOrbit.2 ⟨p, hp⟩⟩
  change ∃ a ∈ splitContacts n r p, ∃ b ∈ splitContacts n r p, ¬ IsAlgebraic ℚ (dist a b)
  by_contra! h
  exact hr (isAlgebraic_radius_of_pairwise_dist (splitContacts_subset_sphere hn)
    (exists_le_dist_splitContacts_of_not_isAlgebraic_criticalRadius hr hp) h)

/-- Pairwise algebraic distances among the split-contact offsets of a seed with an infinite
strict orbit imply algebraicity of the critical radius. -/
theorem isAlgebraic_criticalRadius_of_splitContacts {n : ℕ} {p : ℂ}
    (hp : (strictOrbit n (criticalRadius n) p).Infinite)
    (h : let S := splitContacts n (criticalRadius n) p
      ∀ a ∈ S, ∀ b ∈ S, IsAlgebraic ℚ (dist a b)) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  obtain ⟨a, ha, b, hb, hab⟩ := exists_not_isAlgebraic_dist_splitContacts hr hp
  exact hab (h a ha b hb)

/-- To prove algebraicity at every order, it suffices to find at the remaining orders an
infinite strict orbit whose split-contact offsets have pairwise algebraic distances. -/
theorem algebraicity_of_splitContacts_of_remaining_orders
    (h : ∀ n : ℕ, 7 ≤ n → n ∉ ({8, 10, 12} : Finset ℕ) →
      let r := criticalRadius n
      let g := ‖(2 : ℂ) - exp (-(2 * Real.pi * I / (n : ℂ)))‖
      (orbit n n g g 0).Finite →
      ∃ p : ℂ, (strictOrbit n r p).Infinite ∧
        ∀ a ∈ splitContacts n r p, ∀ b ∈ splitContacts n r p, IsAlgebraic ℚ (dist a b)) :
    Algebraicity := by
  refine algebraicity_iff_remaining_orders_of_finite_origin_orbit.2 fun n hn hm hfin ↦ ?_
  obtain ⟨p, hp, hdist⟩ := h n hn hm hfin
  exact isAlgebraic_criticalRadius_of_splitContacts hp hdist

end TDCSG.CriticalRadius

end
