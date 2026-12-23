/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.PrimitiveReadout

/-!
# Coherent three-label readout checks

Run with `lake env lean scripts/physics/PrimitiveReadout.lean`.
The parameter in `Period n` is one fifth of the conductor.
-/

open TDCSG.Physics.PrimitiveReadout
open TDCSG.Physics.ActionReadout

example : IsGreatest (full 5) 5 ∧ IsGreatest (restricted 5) 4 := twenty_five

example : IsGreatest (full 25) 29 := capacity 1

example : IsGreatest (restricted 25) 20 := by
  have h := projected_capacity (5 ^ (1 + 1))
  rw [fibre_count] at h
  exact h

example : IsGreatest (full 125) 149 := capacity 2

example (c : Fin 5 → Period 5) (hc : Readable c) : ∃ i, ¬Primitive (turn (c i)) := by
  by_contra! h
  have he := hc.one_bound h
  rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_five] at he
  omega

example (c : Fin 5 → Period 5) (hc : Readable c) (v : Fin 3 × Fin 5 → ℂ) :
    read (received c) (∑ z, v z • received c z) = v := hc.decode v

example : ∃ c : Fin 5 → Period 5, Readable c ∧ ∀ i, Primitive (turn (turn (c i))) :=
  attain_two_safe 0

example (c : Fin 5 → Period 5) (hp : ∀ i, Primitive (c i)) :
    ¬Joint (project ∘ received c) := by
  intro h
  have hu := twenty_five.2.2 (show 5 ∈ restricted 5 from ⟨c, hp, h⟩)
  omega

example (c : Fin 5 → Period 5) (hc : Readable c) (i j k l : Fin 5) :
    ∑ r, read (received c) (received c (1, i)) (r, k) *
      star (read (received c) (received c (1, j)) (r, l)) =
        if k = i ∧ l = j then 1 else 0 := by
  simpa using hc.2.logical 1 1 i j k l

#print axioms capacity
#print axioms projected_capacity
#print axioms twenty_five
#print axioms projected_joint_iff
#print axioms Readable.decode
#print axioms primitive_iff_fourier
#print axioms primitive_iff_modes
#print axioms modes_turn
#print axioms modes_inner
#print axioms Readable.one_bound
#print axioms attain_two_safe
#print axioms project_loss
#print axioms project_perp
#print axioms lift_phase
#print axioms Code.bound
#print axioms Isotropic.lift
#print axioms isotropic_power
#print axioms seed_line
#print axioms mix_code
