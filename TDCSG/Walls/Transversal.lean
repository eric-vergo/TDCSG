/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TDCSG.Walls.StarLowerAffine
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# A Borel transversal for the fivefold affine words

Every positive-radius disk contains a Borel copy of the plane whose points lie in
distinct unrestricted fivefold orbits and have trivial affine stabilizers.
-/

@[expose] public section

open Complex Set TDCSG.CriticalRadius

namespace TDCSG.Five

private theorem dir_eq_one_of_im_eq_zero {d : Fin 5} (hd : (dir d).im = 0) : dir d = 1 := by
  have hpow : dir d ^ 5 = 1 := by
    rw [dir, ← pow_mul, Nat.mul_comm, pow_mul, zeta_pow_five, one_pow]
  have he : (↑(dir d).re : ℂ) = dir d := Complex.ext (by simp) (by simpa using hd.symm)
  have hreal : (dir d).re ^ 5 = (1 : ℝ) ^ 5 := by
    apply ofReal_injective
    simpa only [ofReal_pow, he, one_pow, ofReal_one] using hpow
  have hre := (Odd.strictMono_pow (R := ℝ) (by decide : Odd (5 : ℕ))).injective hreal
  simpa [hre] using he.symm

private theorem not_countable_Ioo_neg_self {r : ℝ} (hr : 0 < r) : ¬ (Ioo (-r) r).Countable := by
  intro h
  let e := orderIsoIooNegOneOne ℝ
  let f : ℝ → Ioo (-r) r := fun t ↦ ⟨r * (e t : ℝ), by
    exact ⟨by simpa using mul_lt_mul_of_pos_left (e t).2.1 hr,
      by simpa using mul_lt_mul_of_pos_left (e t).2.2 hr⟩⟩
  have hf : Function.Injective f := by
    intro s t hst
    apply e.injective
    exact Subtype.ext (mul_left_cancel₀ hr.ne' (congrArg Subtype.val hst))
  have := h.to_subtype
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hf.countable

/-- Every positive-radius disk contains a Borel copy of `ℂ` on which an unrestricted fivefold
word can identify two points only when the points agree and the word acts identically. -/
theorem exists_measurableEmbedding_transversal (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℂ → ℂ, MeasurableEmbedding η ∧ (∀ u, ‖η u - c‖ ≤ ρ) ∧
      ∀ (u v : ℂ) (w : List Letter), globalWord 5 w (η u) = η v →
        u = v ∧ ∀ z, globalWord 5 w z = z := by
  let slopes : Set ℝ := range fun a : Label ↦ (Label.proj a).im / (Label.proj a).re
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α ∉ slopes := by
    by_contra! h
    exact Cardinal.not_countable_real ((countable_range _).mono (fun x _ ↦ h x))
  let v : ℂ := ⟨1, α⟩
  have hv : v ≠ 0 := by
    intro h
    simpa [v] using congrArg Complex.re h
  let line (t : ℝ) : ℂ := c + (t : ℂ) * v
  have hline : Continuous line := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hinj : Function.Injective line := by
    intro s t h
    simpa [line, mul_re, v] using congrArg Complex.re h
  let shift (d : Fin 5) (a : Label) := (dir d * c + Label.proj a - c) / v
  let crossings : Set ℝ := range fun p : Fin 5 × Label ↦ -(shift p.1 p.2).im / (dir p.1).im
  have hcrossings : crossings.Countable := countable_range _
  let r := ρ / ‖v‖
  have hr : 0 < r := div_pos hρ (norm_pos_iff.mpr hv)
  let S := Ioo (-r) r \ crossings
  have hS : MeasurableSet S := measurableSet_Ioo.diff hcrossings.measurableSet
  have hSc : ¬ Countable S := fun h ↦
    not_countable_Ioo_neg_self hr (h.to_set.of_sdiff hcrossings)
  have := hS.standardBorel
  have hℂ : ¬ Countable ℂ := fun h ↦ by
    have := h
    exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) ofReal_injective.countable
  let e : ℂ ≃ᵐ S := PolishSpace.measurableEquivOfNotCountable hℂ hSc
  refine ⟨fun u ↦ line (e u), (hline.continuousOn.measurableEmbedding hS hinj.injOn).comp
    e.measurableEmbedding, ?_, ?_⟩
  · intro u
    change ‖c + ((e u : ℝ) : ℂ) * v - c‖ ≤ ρ
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs]
    exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mp (abs_lt.mpr (e u).2.1).le
  · intro u u' w hw
    obtain ⟨d, a, _, hg, -, -⟩ := Label.globalWord_affine_bound w
    let s : ℝ := e u
    let t : ℝ := e u'
    change globalWord 5 w (line s) = line t at hw
    rw [hg] at hw
    by_cases hd : dir d = 1
    · have hp : Label.proj a = ((t - s : ℝ) : ℂ) * v := by
        simp only [hd, one_mul, line] at hw
        push_cast
        linear_combination hw
      have hst : s = t := by
        by_contra hne
        have hre : (Label.proj a).re = t - s := by
          simpa [mul_re, v] using congrArg Complex.re hp
        have him : (Label.proj a).im = (t - s) * α := by
          simpa [mul_im, v] using congrArg Complex.im hp
        apply hα
        refine ⟨a, ?_⟩
        change (Label.proj a).im / (Label.proj a).re = α
        rw [hre, him, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hne))]
      have ha : Label.proj a = 0 := by simpa [hst] using hp
      exact ⟨e.injective (Subtype.ext hst), fun z ↦ by simp [hg, hd, ha]⟩
    · exfalso
      have he : dir d * (s : ℂ) + shift d a = (t : ℂ) := by
        apply mul_right_cancel₀ hv
        change (dir d * (s : ℂ) + (dir d * c + Label.proj a - c) / v) * v = (t : ℂ) * v
        rw [add_mul, div_mul_cancel₀ _ hv]
        dsimp [line] at hw
        linear_combination hw
      have hi : (dir d).im * s + (shift d a).im = 0 := by
        simpa [mul_im, add_im] using congrArg Complex.im he
      have hdi : (dir d).im ≠ 0 := fun h ↦ hd (dir_eq_one_of_im_eq_zero h)
      apply (e u).2.2
      refine ⟨(d, a), (div_eq_iff hdi).2 ?_⟩
      linear_combination -hi

end TDCSG.Five

end
