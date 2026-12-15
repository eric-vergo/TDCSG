/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumTen
public import TDCSG.Physics.LiftSpan

/-! # Individual turns on the square–hexagon register -/

@[expose] public section

open Equiv

namespace TDCSG.Physics.RouteSpectrum.Hinge

open SpinMask HingeSpin
open LiftSpan.Square (Letters)

private theorem letters_sign (w : Word) (hw : Letters w) :
    ∃ p : Perm Site, run w = p ∧ Perm.sign p = (-1) ^ w.length := by
  induction w with
  | nil => exact ⟨1, rfl, by simp⟩
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    obtain ⟨p, hp, he⟩ := ih (fun c hc ↦ hw c (List.mem_cons_of_mem _ hc))
    refine ⟨turn b ^ k * p, ?_, ?_⟩
    · funext i
      simp only [run, hp, step_pow, Perm.mul_apply]
    have hturn : Perm.sign (turn b) = -1 := by
      change Perm.sign (register.turn b) = _
      rw [turn_sign]
      cases b <;> decide +kernel
    rw [Perm.sign_mul, map_zpow, hturn, he, List.length_cons, pow_succ']
    have hk : k = 1 ∨ k = -1 := hw _ List.mem_cons_self
    congr 1
    rcases hk with rfl | rfl <;> decide +kernel

/-- Every individual turn is an odd permutation. The two swaps together are even. -/
theorem twelve {w : Word} (hw : Letters w) (hp : run w = target) : 12 ≤ w.length := by
  obtain ⟨p, he, hs⟩ := letters_sign w hw
  have ht : p = swap 0 1 * swap 2 3 := by
    ext i
    rw [← he, hp]
    revert i
    decide +kernel
  rw [ht, Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)] at hs
  have hl := eleven hp
  by_contra! hn
  rw [show w.length = 11 by omega] at hs
  exact absurd hs (by decide +kernel)

/-- An optimal twelve-turn spelling. -/
def spelling : Word :=
  [(true, 1), (false, 1), (false, 1), (true, -1), (false, 1), (true, 1),
    (false, -1), (true, -1), (false, -1), (true, 1), (false, -1), (true, -1)]

theorem spelling_optimal : Letters spelling ∧ run spelling = target ∧ spelling.length = 12 := by
  refine ⟨?_, ?_, rfl⟩
  · simp [Letters, spelling]
  funext i
  revert i
  decide +kernel

end TDCSG.Physics.RouteSpectrum.Hinge
end
