/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.SpinGermCotangent

/-!
# Downstream tests of the marked spin interpolation

Run `lake env lean scripts/continuation/SpinGerm.lean` after building the imported module.
-/

open Complex Filter Topology TDCSG.Continuation
open TDCSG.Continuation.SpinGerm TDCSG.Continuation.ThermalCover
open scoped Real

noncomputable section

/-- Quartic detector with value i at the generator 2. -/
private def weight (j : ZMod 5) : ℂ :=
  if j.val = 0 then 0 else if j.val = 1 then 1 else if j.val = 2 then I
  else if j.val = 3 then -I else -1

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def quartic : DirichletCharacter ℂ 5 where
  toFun := weight
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> simp +decide [weight, I_mul_I]
  map_nonunit' a ha := by
    have h : a = 0 := by simpa [isUnit_iff_ne_zero] using ha
    simp [h, weight]

private theorem primitive : quartic.IsPrimitive := by
  have h : quartic ≠ 1 := by
    intro he
    have ht : quartic (-1) = -1 := rfl
    rw [he, MulChar.one_apply isUnit_one.neg] at ht
    norm_num at ht
  exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp quartic.conductor_dvd_level).resolve_left
    (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)

example (t : ℝ) (j : ZMod 5) : 0 < (site (1 / 10) t j).re :=
  (positive_iff 5 _).mpr (by norm_num) t j

example : ¬∀ (t : ℝ) (j : ZMod 4), 0 < (site (1 / 3) t j).re := by
  rw [positive_iff]
  norm_num

example (t : ℝ) : (site (-1 / 5) t (2 : ZMod 4)).im = 0 := site_real ..

example (ε : ℝ) : readout quartic ε 2 = ε * (-I) := by
  have he : quartic (-2) = -I := rfl
  simpa [he] using readout_int (centered (by decide) primitive) ε 2

example (ε : ℝ) : readout quartic ε (-2) = ε * I := by
  have he : quartic 2 = I := rfl
  simpa [he] using readout_int (centered (by decide) primitive) ε (-2)

example : residue quartic (-1) ≠ residue quartic 1 := by
  have he : quartic⁻¹ (-1) = -1 := by
    rw [MulChar.inv_apply_eq_inv', show quartic (-1) = -1 from rfl]
    simp
  rw [residue_primitive primitive (-1), he, neg_one_mul]
  exact neg_ne_self.mpr (residue_one_ne primitive)

example {u : ℝ} (hu : 0 < u) :
    residue quartic (-1) * kernel (quartic⁻¹ : DirichletCharacter ℂ 5) (exp (-2 * π * u / 5)) =
      -I / (2 * 5) * ∑ j, quartic j * cot (π * (j.val + -I * u) / 5) := by
  simpa using kernel_cotangent (by decide) primitive hu

example {x y : ℂ} (γ : Path x y) (hx : 1 < x.re) :
    (PeriodicSeries.series 0 (fun m ↦ twist (dual quartic) (-2) m) : Germ (𝓝 x) ℂ) ∈
      AnalyticPath.domain γ ↔ ∀ v, γ v ≠ 1 := by
  have hc := centered (by decide) primitive
  have ht : quartic (-2) ≠ 0 := MulChar.apply_ne_zero_iff.mpr (by decide)
  have h := sample_path hc one_ne_zero 2 γ hx
  rw [readout_int hc] at h
  simpa [ht] using h

example (a : ZMod 4 → ℂ) (h : a 0 = 0) :
    ∃! F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧ ∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ ↦ dual a (↑(n + 1 : ℕ)) / ((n : ℂ) + 1) ^ s) (F s) := by
  exact continuation_unique (by rw [dual_residue, h, zero_div])

#print axioms fourier
#print axioms mass
#print axioms site_real
#print axioms positive_iff
#print axioms site_int
#print axioms readout_entire
#print axioms readout_unique
#print axioms detector_unique
#print axioms readout_int
#print axioms period_kernel
#print axioms readout_kernel
#print axioms character_kernel
#print axioms phase_surjective
#print axioms dual_residue
#print axioms character_residue
#print axioms sample_limits
#print axioms sample_path
#print axioms continuation_unique
#print axioms imaginary_kernel
#print axioms imaginary_series
#print axioms site_cotangent
#print axioms readout_cotangent
#print axioms imaginary_cotangent
#print axioms kernel_cotangent
#print axioms primitive

end
