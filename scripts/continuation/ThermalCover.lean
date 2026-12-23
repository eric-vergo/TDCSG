/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.ThermalCover

/-!
# Downstream tests of thermal monodromy

Run `lake env lean scripts/continuation/ThermalCover.lean`.
-/

open Filter Topology TDCSG.Continuation TDCSG.Continuation.ThermalCover

noncomputable section

private def three : DirichletCharacter ℂ 3 where
  toFun i := PeriodicSeries.chiThree i.val
  map_one' := by simp +decide [PeriodicSeries.chiThree]
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp +decide [PeriodicSeries.chiThree]
  map_nonunit' a ha := by
    have h : a = 0 := by simpa [isUnit_iff_ne_zero] using ha
    subst a
    norm_num [PeriodicSeries.chiThree]

example (n : ℕ) : three n = PeriodicSeries.chiThree n := by
  change PeriodicSeries.chiThree (n : ZMod 3).val = _
  simp [PeriodicSeries.chiThree, ZMod.val_natCast]

private theorem primitive_three : three.IsPrimitive := by
  have h : three ≠ 1 := by
    intro he
    have hh : three 2 = -1 := by
      change PeriodicSeries.chiThree (2 : ZMod 3).val = _
      norm_num [PeriodicSeries.chiThree, show (2 : ZMod 3).val = 2 by decide]
    rw [he, MulChar.one_apply (show IsUnit (2 : ZMod 3) by decide)] at hh
    norm_num at hh
  exact ((Nat.dvd_prime Nat.prime_three).mp three.conductor_dvd_level).resolve_left
    (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)

example : (support three).card = 2 := (primitive_count primitive_three).trans (by decide)

example : residue three 0 = 0 ∧ residue three 1 ≠ 0 := by
  refine ⟨?_, residue_one_ne primitive_three⟩
  by_contra h
  exact not_isUnit_zero ((primitive_support primitive_three 0).mp ((mem_support _ _).mpr h))

example (x : ℂ) (hx : ‖x‖ < 1) : ¬ Reads three x (purePhases 3) ∧ Reads three x (purePhases 6) := by
  rw [pure_primitive primitive_three hx, pure_primitive primitive_three hx]
  decide

example {x : ℂ} (hx : ‖x‖ < 1) (r : ℂ) :
    germ 3 x (twist three 1) ≠ r • germ 3 x three := by
  rw [Ne, character_projective three hx]
  exact fun h ↦ (by decide : (1 : ZMod 3) + 1 ≠ 0) h.1

example {x : ℂ} (hx : ‖x‖ < 1) (χ : DirichletCharacter ℂ 4) :
    germ 4 x (twist χ 2) = ZMod.stdAddChar (2 : ZMod 4) • germ 4 x χ :=
  (character_projective χ hx _ _).mpr ⟨by decide, rfl⟩

example (c : ZMod 5 → ℂ) {x : ℂ} (hx : x ≠ 0) (hd : ‖x‖ < 1) :
    Transport 5 x (angle (1 : ZMod 5)) (kernel c) (view 5 hx (kernel_analytic c hd))
      (view 5 hx (kernel_analytic (twist c 1) hd)) := (loop_residues c 1 hx hd).1

example {x : ℂ} (hx : ‖x‖ < 1) (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) :
    (support χ).card = 6 ∧ Reads χ x (purePhases 14) :=
  ⟨(primitive_count hχ).trans (by decide), (pure_primitive hχ hx 14).mpr (by decide)⟩

#print axioms terminal
#print axioms exterior
#print axioms fermi_relation
#print axioms root_inverts
#print axioms view_eq_iff
#print axioms unshifted
#print axioms shifted
#print axioms loop
#print axioms loop_residues
#print axioms hasSum_kernel
#print axioms dirichlet
#print axioms exponential
#print axioms reconstruct
#print axioms recovery
#print axioms reads_iff
#print axioms linear
#print axioms count_le
#print axioms residue_primitive
#print axioms primitive_count
#print axioms pure_primitive
#print axioms pure_shift_iff
#print axioms character_path
#print axioms projective_iff
#print axioms character_projective
#print axioms orbit_dimension
#print axioms character_dimension

end
