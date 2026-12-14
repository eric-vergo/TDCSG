/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseSectorMixture
public import TDCSG.Physics.PhaseSectorSeries

/-!
# Primitive blocks of the periodic phase readout

`phase_rank` counts the contributing characters. Their relative squared
norms are the reduced eigenvalues in `reduced_wave`. The single-block tests
`phase_rank_one_iff_block` and `phase_rank_one_iff_product` respectively
specify the sharp index set and allow arbitrary character moduli.
-/

@[expose] public section

noncomputable section

open TDCSG.Continuation.PeriodicSeries

namespace TDCSG.Physics.PhaseSector

/-- The signed three-state reading, negative only at the identity root. -/
def signedThird (x : ZMod 3) : ℂ := if x = 0 then -1 else 1

theorem signedThird_natCast (n : ℕ) : signedThird n = control n := by
  simp [signedThird, TDCSG.Continuation.PeriodicSeries.control, ZMod.natCast_eq_zero_iff]

/-- A single primitive sector can fail the all-residue test and have a real
zero inside the critical strip, to the right of the midline. -/
theorem signedThird_control :
    (phase signedThird).rank = 1 ∧ (table signedThird).rank ≠ 1 ∧
      1 / 2 < controlPoint ∧ controlPoint < 1 ∧
      extension 3 (fun n ↦ signedThird n) controlPoint = 0 := by
  have h : signedThird 1 = 1 := by simp [signedThird]
  refine ⟨?_, ?_, controlPoint_mem.1, controlPoint_mem.2, ?_⟩
  · apply (phase_rank_one_iff_minors (r := 1) (by rw [h]; exact one_ne_zero)).mpr
    intro u n
    simp [signedThird, u.mul_right_eq_zero]
  · intro hr
    have he := (table_rank_one_iff h).mp hr 0 0
    norm_num [signedThird] at he
  · rw [show (fun n : ℕ ↦ signedThird n) = control from funext signedThird_natCast,
      extension_eq_quotient (by decide) control_periodic
        (Complex.ofReal_ne_one.mpr controlPoint_mem.2.ne), control_zero]

/-- A marker at one already gives rank two at the same modulus. -/
theorem marker_three :
    (phase (fun n : ZMod 3 ↦ if n = 1 then 1 else 0)).rank = 2 := by
  rw [phase_rank_delta, Nat.totient_prime (by decide : Nat.Prime 3)]

end TDCSG.Physics.PhaseSector
