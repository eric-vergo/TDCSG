/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RejoinCount
public import TDCSG.CriticalRadius.UniformSync
import TDCSG.CriticalRadius.RayResynchronization

/-!
# Uniform synchronization or disjoint limiting continuations

Either nearby starts on a tail admit uniformly bounded synchronization or two
arbitrarily late limits have a common initial state and disjoint forward tails.
-/

public section

open Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c b d : ℕ → ℂ}

/-- Disjoint continuations in the limit of a ray also belong to the original limit set. -/
theorem HasDisjointSwitchLimits.of_limit (hl : IsSwitchRayLimit a c b d)
    (h : HasDisjointSwitchLimits b d) : HasDisjointSwitchLimits a c := by
  obtain ⟨x, y, z, hx, hz, hroot, hdisj⟩ := h
  exact ⟨x, y, z, hl.trans hx, hl.trans hz, hroot, hdisj⟩

/-- Every ray admits uniform synchronization or two limiting rays with the same initial
state and disjoint positive tails. -/
theorem IsSwitchRay.uniform_sync_or_disjoint (h : IsSwitchRay n r p a c) (hn : n ≠ 0) :
    HasUniformRaySync a c ∨ HasDisjointSwitchLimits a c := by
  by_cases hsync : HasUniformRaySync a c
  · exact Or.inl hsync
  apply Or.inr
  have hfail (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ i j, N ≤ i ∧ N ≤ j ∧ dist (a i) (a j) < ε ∧ c i = c j ∧
        ∀ m k : ℕ, 0 < m → m ≤ N → 0 < k → k ≤ N → True →
          ¬ (c (i + m) = c (j + k) ∧ a (i + m) - a i = a (j + k) - a j) := by
    have hno : ¬ UniformRaySyncAt a c ε N N := fun hs ↦ hsync ⟨ε, hε, N, N, hs⟩
    unfold UniformRaySyncAt at hno
    push Not at hno
    obtain ⟨i, j, hi, hj, hc, hd, hbad⟩ := hno
    exact ⟨i, j, hi, hj, hd, hc, fun m k hm hmN hk hkN _ he ↦
      hbad m k ⟨hm, hmN, hk, hkN, he.1, he.2⟩⟩
  obtain ⟨b, d, e, hb, he, hroot, hno⟩ := h.exists_limits_of_no_bounded_sync hn
    (fun _ _ ↦ True) hfail
  refine ⟨b, d, e, hb, he, hroot, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨k, heq⟩
  exact hno (m + 1) (k + 1) (Nat.succ_pos _) (Nat.succ_pos _) trivial heq.symm

end TDCSG.CriticalRadius
