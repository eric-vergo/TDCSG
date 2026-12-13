/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredLimits
public import TDCSG.CriticalRadius.SyncReach
import TDCSG.CriticalRadius.SyncLift
import TDCSG.CriticalRadius.SyncStability

/-!
# Disjoint limiting continuations of every critical switch ray

Uniform synchronization passes to a recurrent limit. Near one point of its labelled
closure, small block translations preserve the closure and are realized by switch paths
with finitely many offsets per translation. This forces algebraicity. Consequently every
critical switch ray at a transcendental radius has disjoint limiting continuations.
-/

public section

open Metric Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {p : ℂ} {a c b d : ℕ → ℂ}

private theorem IsSwitchRay.isAlgebraic_of_recurrent_sync
    (h : IsSwitchRay n (criticalRadius n) p a c) (hr : IsRecurrentSwitchRay a c)
    {ε : ℝ} {M N : ℕ} (hs : UniformRaySyncAt a c ε M N) (hε : 0 < ε) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := h.order_ne_zero
  obtain ⟨x, hx, δ, hδ, hstable⟩ := h.exists_stable_sync_patch hn hr hs hε
  obtain ⟨u, ⟨hux, hu⟩, η, hη, hlift⟩ :=
    h.exists_sync_lift_patch hn hr hs hε isOpen_ball ⟨x, mem_ball_self hδ, hx⟩
  refine h.isAlgebraic_of_local_block_paths (L := M + 1) hu
    (lt_min hη (sub_pos.mpr (mem_ball.mp hux))) ?_
  intro z hz hblock
  obtain ⟨hzη, hzδ⟩ := lt_min_iff.mp hz
  obtain ⟨F, hF, hpath⟩ := hlift z hzη hblock
  refine ⟨F, hF, fun y hy hyu ↦ ?_⟩
  obtain ⟨hyη, hyδ⟩ := lt_min_iff.mp hyu
  have hyx := (dist_triangle y u x).trans_lt (lt_sub_iff_add_lt.mp hyδ)
  exact ⟨hstable y hy hyx z (hzδ.trans_le (sub_le_self _ dist_nonneg)) hblock, hpath y hy hyη⟩

/-- Uniform synchronization on any critical ray forces algebraicity. -/
theorem IsSwitchRay.isAlgebraic_of_uniform_sync (h : IsSwitchRay n (criticalRadius n) p a c)
    (hs : HasUniformRaySync a c) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨ε, hε, M, N, hs⟩ := hs
  obtain ⟨b, d, hb, hl, hr⟩ := h.exists_recurrent h.order_ne_zero
  exact hb.isAlgebraic_of_recurrent_sync hr (hs.of_limit h.order_ne_zero h hl) hε

/-- Uniform synchronization on a single limit of late shifts suffices. -/
theorem IsSwitchRay.isAlgebraic_of_uniform_sync_of_limit
    (h : IsSwitchRay n (criticalRadius n) p a c) (hl : IsSwitchRayLimit a c b d)
    (hs : HasUniformRaySync b d) : IsAlgebraic ℚ (criticalRadius n) :=
  (hl.isSwitchRay h.order_ne_zero h).isAlgebraic_of_uniform_sync hs

/-- At a transcendental critical radius, every switch ray admits two limits from the
same initial state with disjoint positive tails of labelled states. -/
theorem IsSwitchRay.hasDisjointSwitchLimits (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) : HasDisjointSwitchLimits a c :=
  (h.uniform_sync_or_disjoint h.order_ne_zero).resolve_left fun hs ↦
    htr (h.isAlgebraic_of_uniform_sync hs)

/-- The disjoint continuations can be chosen among the limits of any given limit. -/
theorem IsSwitchRay.hasDisjointSwitchLimits_of_limit
    (h : IsSwitchRay n (criticalRadius n) p a c) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hl : IsSwitchRayLimit a c b d) : HasDisjointSwitchLimits b d :=
  (hl.isSwitchRay h.order_ne_zero h).hasDisjointSwitchLimits htr

/-- At prime power orders even the pulled-back centres of the two positive tails are
disjoint. -/
theorem IsSwitchRay.exists_disjoint_centers (h : IsSwitchRay n (criticalRadius n) p a c)
    (hpow : IsPrimePow n) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ b d e : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧ b 0 = e 0 ∧
      Disjoint (range fun i : ℕ ↦ b (i + 1)) (range fun i : ℕ ↦ e (i + 1)) :=
  (h.hasDisjointSwitchLimits htr).exists_disjoint_centers hpow h

end TDCSG.CriticalRadius
