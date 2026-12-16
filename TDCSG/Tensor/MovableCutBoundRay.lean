/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.FiniteSwitch

/-! # Four ordered opposite pairs in the finite switch orbit -/

@[expose] public noncomputable section

open Set TDCSG.Five
open scoped goldenRatio

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

private def rayPoint (i : Fin 35) : Cyc :=
  representatives.get ⟨i, by rw [show representatives.length = 35 by decide]; exact i.isLt⟩

/-- An innermost point on a ray with four sites. -/
def boundRayBase : ℂ := (representatives.get ⟨29, by decide⟩).embed

private theorem boundRayBase_eq : boundRayBase = (rayPoint 29).embed := rfl

/-- Multipliers in order from the origin along this ray. -/
def boundRayScale (i : Fin 4) : ℝ := ![1, 2 * φ, φ ^ 3, 2 * φ ^ 2] i

theorem boundRayBase_ne_zero : boundRayBase ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [boundRayBase_eq, show rayPoint 29 = ⟨-3, -2, -1, -4⟩ by decide] at hre
  norm_num [Cyc.embed, Complex.mul_re, re_zeta, re_zeta_sq, re_zeta_pow_three] at hre
  have hphi : φ = 4 / 3 := by linarith
  have hsq := Real.goldenRatio_sq
  rw [hphi] at hsq
  norm_num at hsq

theorem boundRayScale_strictMono : StrictMono boundRayScale := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [boundRayScale]
  · linarith [Real.one_lt_goldenRatio]
  · have h := Real.goldenRatio_sq
    have h₃ : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * h
    linarith
  · rw [← Real.goldenRatio_sq, pow_succ']
    exact mul_lt_mul_of_pos_right Real.goldenRatio_lt_two (sq_pos_of_pos Real.goldenRatio_pos)

theorem boundRayScale_pos (i : Fin 4) : 0 < boundRayScale i := by
  have h := boundRayScale_strictMono.monotone (Fin.zero_le i)
  exact (show 0 < boundRayScale 0 by norm_num [boundRayScale]).trans_le h

theorem boundRayScale_mem (i : Fin 4) :
    (boundRayScale i : ℂ) * boundRayBase ∈ orbit 5 5 radius radius 0 := by
  have h₁ : rayPoint 9 = (2 : ℤ) • (rayPoint 29).mulPhi := by decide
  have h₃ : rayPoint 27 = (rayPoint 9).mulPhi := by decide
  have h₂' : (2 : ℤ) • rayPoint 28 = (rayPoint 27).mulPhi := by decide
  have h₁' := congrArg Cyc.embed h₁
  have h₂'' := congrArg Cyc.embed h₂'
  have h₃' := congrArg Cyc.embed h₃
  norm_num only [Cyc.embed_smul, Cyc.embed_mulPhi, Int.cast_ofNat] at h₁' h₂'' h₃'
  have hmem (k : Fin 35) : (rayPoint k).embed ∈ orbit 5 5 radius radius 0 :=
    mem_of_representative (List.get_mem _ _)
  have he (i : Fin 4) : (boundRayScale i : ℂ) * boundRayBase =
      (rayPoint (![29, 9, 28, 27] i)).embed := by
    rw [boundRayBase_eq]
    fin_cases i
    · change ((1 : ℝ) : ℂ) * (rayPoint 29).embed = (rayPoint 29).embed
      simp
    · change ((2 * φ : ℝ) : ℂ) * (rayPoint 29).embed = (rayPoint 9).embed
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -h₁'
    · change ((φ ^ 3 : ℝ) : ℂ) * (rayPoint 29).embed = (rayPoint 28).embed
      simp only [Complex.ofReal_pow]
      linear_combination -(h₂'' + (φ : ℂ) * h₃' + (φ : ℂ) ^ 2 * h₁') / 2
    · change ((2 * φ ^ 2 : ℝ) : ℂ) * (rayPoint 29).embed = (rayPoint 27).embed
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      linear_combination -(h₃' + (φ : ℂ) * h₁')
  rw [he]
  exact hmem _

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch
