/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.CotangentSpectrumEquation

/-!
# Downstream checks of the paired spin spectrum

Run `lake env lean scripts/continuation/CotangentSpectrum.lean` after building the imported module.
-/

open Complex Filter Finset TDCSG.Continuation.CotangentSpectrum
open TDCSG.Continuation TDCSG.Continuation.SpinGerm
open scoped Real Topology

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def weight (j : ZMod 5) : ℂ :=
  if j.val = 0 then 0 else if j.val = 1 then 1 else if j.val = 2 then I
  else if j.val = 3 then -I else -1

private def quartic : DirichletCharacter ℂ 5 where
  toFun := weight
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp +decide [weight, I_mul_I]
  map_nonunit' a ha := by
    have h : a = 0 := by simpa [isUnit_iff_ne_zero] using ha
    simp [h, weight]

private def quadratic : DirichletCharacter ℂ 5 := quartic ^ 2

private theorem primitive_of_nontrivial {χ : DirichletCharacter ℂ 5} (h : χ ≠ 1) :
    χ.IsPrimitive :=
  ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp χ.conductor_dvd_level).resolve_left
    (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)

private theorem quartic_primitive : quartic.IsPrimitive := by
  apply primitive_of_nontrivial
  intro h
  have ho : quartic (-1) = -1 := rfl
  rw [h, MulChar.one_apply isUnit_one.neg] at ho
  norm_num at ho

private theorem quadratic_at_two : quadratic 2 = -1 := by
  rw [quadratic, quartic.pow_apply' two_ne_zero, show quartic 2 = I from rfl, pow_two, I_mul_I]

private theorem quadratic_primitive : quadratic.IsPrimitive := by
  apply primitive_of_nontrivial
  intro h
  have ht := quadratic_at_two
  rw [h, MulChar.one_apply (by decide : IsUnit (2 : ZMod 5))] at ht
  norm_num at ht

private theorem quadratic_even : quadratic (-1) = 1 := by
  rw [quadratic, quartic.pow_apply' two_ne_zero, show quartic (-1) = -1 from rfl]
  norm_num

example (ε : ℝ) : readout quartic ε 2 = ε * (-I) := by
  simpa [show quartic (-2) = -I from rfl] using
    readout_int (centered (by decide) quartic_primitive) ε 2

example (ε : ℝ) : readout quadratic ε 2 = -ε := by
  have he : quadratic (-2) = -1 := by
    rw [← neg_one_mul, map_mul, quadratic_even, one_mul, quadratic_at_two]
  simpa [he] using readout_int (centered (by decide) quadratic_primitive) ε 2

example {u : ℝ} (hu : 0 < u) :
    Tendsto (fun K : ℕ ↦ (-I / π) * ∑ n ∈ range K, oddTerm quartic u n)
      atTop (𝓝 (signal quartic u)) :=
  odd_limit quartic (by decide) quartic_primitive rfl hu

example (u : ℝ) : ¬ Summable (oddTerm quartic u) := not_summable_oddTerm quartic u

example {u : ℝ} (hu : 0 < u) :
    HasSum (fun n ↦ (u / π : ℂ) * evenTerm quadratic u n) (signal quadratic u) :=
  even_hasSum quadratic (by decide) quadratic_primitive quadratic_even hu

example {s : ℂ} (hs : 0 < s.re) :
    HasMellin (signal quartic) s
      (ThermalCover.residue quartic (-1) * (decay 5 : ℂ)⁻¹ ^ s * Gamma s *
        quartic⁻¹.LFunction s) :=
  signal_mellin_exp quartic (by decide) quartic_primitive hs

example {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    ThermalCover.residue quartic (-1) * (decay 5 : ℂ)⁻¹ ^ s * Gamma s * ordinaryL quartic⁻¹ s =
      (-I / (2 * sin (π * (s / 2)))) * ordinaryL quartic (1 - s) :=
  functional_equation_odd_ordinary quartic (by decide) quartic_primitive rfl hs₀ hs₁

example (s : ℂ) :
    (2 * cos (π * (s / 2))) *
        (ThermalCover.residue quadratic (-1) * (decay 5 : ℂ)⁻¹ ^ s * quadratic⁻¹.LFunction s) =
      quadratic.LFunction (1 - s) / Gamma s :=
  functional_equation_even_entire quadratic (by decide) quadratic_primitive quadratic_even s

#print axioms finite_blocks
#print axioms boundary_bound
#print axioms cutoff_bound
#print axioms paired_limit
#print axioms even_limit
#print axioms odd_limit
#print axioms even_hasSum
#print axioms not_summable_oddTerm
#print axioms ordinary_dirichlet_limit
#print axioms ordinaryL_analyticOn
#print axioms ordinaryL_eq_LFunction
#print axioms dirichlet_limit
#print axioms signal_mellin_exp_ordinary
#print axioms signal_mellin_exp
#print axioms paired_partial_bound
#print axioms mellin_linear
#print axioms mellin_square
#print axioms signal_mellin_even_ordinary
#print axioms signal_mellin_odd_ordinary
#print axioms functional_equation_even_ordinary
#print axioms functional_equation_odd_ordinary
#print axioms functional_equation_even
#print axioms functional_equation_odd
#print axioms functional_equation_even_entire
#print axioms functional_equation_odd_entire
#print axioms quartic_primitive
#print axioms quadratic_primitive

end
