/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DisjointLimits
public import TDCSG.CriticalRadius.SyncLimits
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.SyncCosets
import TDCSG.CriticalRadius.SyncPatch

/-!
# Disjoint limiting rays at a transcendental critical radius

Uniform synchronization passes to limits of late shifts. On a recurrent limit
of a preferred ray it gives a nonempty open patch where the matching blocks
align. The bounded changes of index on that patch force algebraicity.

Thus every preferred ray at a transcendental critical radius, and every limit
of such a ray, has two limiting continuations of the same initial state whose
positive tails are disjoint. The proof works in the full plane and under any
allowed restriction, including a finite set of parallel lines.
-/

public section

open Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r ε : ℝ} {p : ℂ} {a c b d : ℕ → ℂ} {S : Set ℂ}
  {order : LinearOrder ℂ} {M N : ℕ}

/-- Uniformly short synchronizations on a tail pass to every limit of late shifts,
with the same distance and length bounds and no discarded prefix. -/
theorem UniformRaySyncAt.of_limit (hs : UniformRaySyncAt a c ε M N)
    (hn : n ≠ 0) (h : IsSwitchRay n r p a c) (hl : IsSwitchRayLimit a c b d) :
    UniformRaySyncAt b d ε M 0 := by
  intro i j _ _ hc hd
  obtain ⟨t, ht, v, -, ht'⟩ := hl.exists_block hn h 0 (max i j + M) N one_pos
  simp only [zero_add] at ht'
  obtain ⟨hi, hi'⟩ := ht' i (by omega)
  obtain ⟨hj, hj'⟩ := ht' j (by omega)
  obtain ⟨m, k, hm, hm', hk, hk', hc', he⟩ := hs (t + i) (t + j) (by omega) (by omega)
    (by rw [hi', hj', hc]) (by rwa [hi, hj, dist_add_right])
  obtain ⟨him, him'⟩ := ht' (i + m) (by omega)
  obtain ⟨hjk, hjk'⟩ := ht' (j + k) (by omega)
  rw [add_assoc, add_assoc t j, him', hjk'] at hc'
  rw [add_assoc, add_assoc t j, him, hjk, hi, hj, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub] at he
  exact ⟨m, k, hm, hm', hk, hk', hc', he⟩

/-- Synchronization on even one limit of a preferred critical ray forces algebraicity. -/
theorem IsPreferredSwitchRay.isAlgebraic_of_uniform_sync_of_limit
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hl : IsSwitchRayLimit a c b d)
    (hs : HasUniformRaySync b d) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨ε, hε, M, N, hs⟩ := hs
  have hb := hl.isSwitchRay hn h.toIsSwitchRay
  obtain ⟨e, f, he, he', hr⟩ := hb.exists_recurrent hn
  obtain ⟨η, hη, hηε, U, hU, hne, hpatch⟩ :=
    h.exists_sync_patch hn hS (hl.trans he') hε M 0
  have hsync : UniformRaySyncAt e f η M 0 :=
    fun i j hi hj hc hd ↦ hs.of_limit hn hb he' i j hi hj hc (hd.trans_le hηε)
  exact he.isAlgebraic_of_uniform_sync_patch hn hr hη hsync hpatch hU hne

/-- A preferred critical ray with uniform synchronization forces algebraicity. -/
theorem IsPreferredSwitchRay.isAlgebraic_of_uniform_sync
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hs : HasUniformRaySync a c) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨ε, hε, M, N, hs⟩ := hs
  obtain ⟨_, _, _, hl, _⟩ := h.toIsSwitchRay.exists_recurrent hn
  exact h.isAlgebraic_of_uniform_sync_of_limit hn hS hl
    ⟨ε, hε, M, 0, hs.of_limit hn h.toIsSwitchRay hl⟩

/-- Every limit of a preferred ray at a transcendental critical radius admits limiting
continuations with a common initial state and disjoint positive tails. -/
theorem IsPreferredSwitchRay.hasDisjointSwitchLimits_of_limit
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hl : IsSwitchRayLimit a c b d) : HasDisjointSwitchLimits b d := by
  exact ((hl.isSwitchRay hn h.toIsSwitchRay).uniform_sync_or_disjoint hn).resolve_left
    fun hs ↦ htr (h.isAlgebraic_of_uniform_sync_of_limit hn hS hl hs)

/-- Every preferred ray at a transcendental critical radius admits limiting
continuations with a common initial state and disjoint positive tails. -/
theorem IsPreferredSwitchRay.hasDisjointSwitchLimits
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    HasDisjointSwitchLimits a c := by
  exact (h.toIsSwitchRay.uniform_sync_or_disjoint hn).resolve_left
    fun hs ↦ htr (h.isAlgebraic_of_uniform_sync hn hS hs)

/-- At prime power orders the two continuations can be separated by their
pulled-back centers alone. -/
theorem IsPreferredSwitchRay.exists_disjoint_centers
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c) (hpow : IsPrimePow n)
    (hS : IsSwitchRayRestriction S) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ b d e : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧ b 0 = e 0 ∧
      Disjoint (range fun i : ℕ ↦ b (i + 1)) (range fun i : ℕ ↦ e (i + 1)) := by
  exact (h.hasDisjointSwitchLimits hpow.ne_zero hS htr).exists_disjoint_centers hpow
    h.toIsSwitchRay

/-- A ray on finitely many parallel lines admits a preferred replacement on the same
lines, from the same initial state, with disjoint limiting continuations. -/
theorem IsSwitchRay.exists_preferred_disjoint_limits_of_finite_heights
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (order : LinearOrder ℂ) {V : ℂ}
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ b d : ℕ → ℂ, (b 0, d 0) = (a 0, c 0) ∧
      IsPreferredSwitchRay n (criticalRadius n) p
        {z | ((z - p) / V).im ∈ range fun i ↦ ((a i - p) / V).im} order b d ∧
      HasDisjointSwitchLimits b d := by
  have hS := isSwitchRayRestriction_of_finite_heights p V hf
  obtain ⟨b, d, hstart, hb⟩ := h.exists_preferred hn order
    (S := {z | ((z - p) / V).im ∈ range fun i ↦ ((a i - p) / V).im})
    (fun i ↦ mem_range_self i)
  exact ⟨b, d, hstart, hb, hb.hasDisjointSwitchLimits hn hS htr⟩

/-- Any transcendental critical radius admits a preferred ray with disjoint limiting
continuations, for every choice of the order used to break ties. -/
theorem exists_preferred_disjoint_limits (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (order : LinearOrder ℂ) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), IsPreferredSwitchRay n (criticalRadius n) p univ order a c ∧
      HasDisjointSwitchLimits a c := by
  have hne : (infiniteRadii n).Nonempty := by
    by_contra he
    exact htr (isAlgebraic_criticalRadius_of_not_nonempty he)
  have hn := order_ne_zero_of_nonempty hne
  obtain ⟨p, a, c, hinf, hc, ha, hstep⟩ := exists_infinite_switch_walk_criticalRadius hne
  obtain ⟨b, d, -, hb⟩ := exists_preferred_switch_ray hn order hinf hc ha
    (fun _ ↦ mem_univ _) hstep
  exact ⟨p, b, d, hb, hb.hasDisjointSwitchLimits hn isSwitchRayRestriction_univ htr⟩

end TDCSG.CriticalRadius
