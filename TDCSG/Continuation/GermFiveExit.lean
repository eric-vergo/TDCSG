/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermFullness
public import TDCSG.Continuation.FiveExit

/-!
# Failure of uniform extension at the outer fivefold necklace

Both endpoints of the exit turn lie in the open union. The domain of its label
accumulates on the source, yet misses it.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.Letter

namespace TDCSG.Continuation

local notation "S" => necklaceRadius 5

theorem five_exit_mem_openUnion : a.glob 5 fiveContact ∈ openUnion S := by
  by_contra h
  have he := five_exit_dense
  rw [strictOrbit_outside_openUnion (by decide) h, closure_singleton] at he
  apply not_closedUnion_subset_orbit (by linarith [two_lt_necklaceRadius_five] : 0 < S)
    5 5 (a.glob 5 fiveContact)
  exact he.ge.trans (singleton_subset_iff.mpr (mem_orbit_self _ _ _ _ _))

theorem fiveContact_mem_closure :
    fiveContact ∈ closure (strictDomain 5 S (a.glob 5)) := by
  have h : ball leftCenter S ⊆ strictDomain 5 S (a.glob 5) := by
    intro x hx
    have hx' : x ∈ closedBall a.center (dist x leftCenter) := mem_closedBall.mpr le_rfl
    exact ⟨_, mem_ball.mp hx, [a], rfl, hx', hx', trivial⟩
  apply closure_mono h
  rw [closure_ball _ (by linarith [two_lt_necklaceRadius_five] : S ≠ 0), mem_closedBall]
  exact five_exit_radius.1.le

theorem five_not_complete : ¬Complete 5 S := by
  intro h
  have he := h.closure_inter_subset (a.glob 5)
    ⟨fiveContact_mem_closure, fiveNecklace_subset_openUnion fiveContact_mem,
      five_exit_mem_openUnion⟩
  have ht := (radius_lt_iff (by linarith [two_lt_necklaceRadius_five] : 0 < S)).mpr he
  exact five_exit_radius.2.2.not_lt ht

theorem five_not_full : ¬Full 5 S := fun h ↦ five_not_complete h.complete

end TDCSG.Continuation
