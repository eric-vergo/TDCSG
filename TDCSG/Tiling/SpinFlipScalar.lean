/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlipBasic

/-! # Sharp square-root sum at the four-dimensional purity threshold -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

variable {ι : Type} [Fintype ι]

/-- A square-root sum at least as large as that of the tuple
`(1, 1/3, 1/3, 1/3)` forces the second moment down to its threshold. -/
theorem moment_le (hι : Fintype.card ι = 4) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 2) (hq : 1 + Real.sqrt 3 ≤ ∑ i, Real.sqrt (x i)) :
    4 / 3 ≤ ∑ i, x i ^ 2 →
      (∑ i, x i ^ 2) = 4 / 3 ∧ (∑ i, Real.sqrt (x i)) = 1 + Real.sqrt 3 := by
  intro hp
  let s := Real.sqrt 3
  let y := fun i ↦ s * Real.sqrt (x i)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg 3
  have hs₂ : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₁ : 1 < s := by nlinarith
  have hy (i : ι) : y i ^ 2 = 3 * x i := by
    rw [show y i = s * Real.sqrt (x i) from rfl, mul_pow, hs₂, Real.sq_sqrt (hx i)]
  have hsum : ∑ i, (y i - 1) ^ 2 = 10 - 2 * s * ∑ i, Real.sqrt (x i) := by
    simp only [sub_sq, hy, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul]
    simp only [y, ← Finset.mul_sum]
    ring
  have hu : ∑ i, (y i - 1) ^ 2 ≤ (s - 1) ^ 2 := by
    rw [hsum]
    change 1 + s ≤ _ at hq
    nlinarith
  have hmax (i : ι) : y i ≤ s := by
    have h := Finset.single_le_sum (f := fun j ↦ (y j - 1) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [h.trans hu]
  have hbound : 9 * (∑ i, x i ^ 2) - 8 ≤ (s + 1) ^ 2 * ∑ i, (y i - 1) ^ 2 := by
    have h (i : ι) : 9 * x i ^ 2 - 6 * x i + 1 ≤ (s + 1) ^ 2 * (y i - 1) ^ 2 := by
      calc
        _ = (y i ^ 2 - 1) ^ 2 := by rw [hy]; ring
        _ = (y i + 1) ^ 2 * (y i - 1) ^ 2 := by ring
        _ ≤ _ := by
          have hy₀ : 0 ≤ y i := mul_nonneg hs₀ (Real.sqrt_nonneg _)
          gcongr
          exact hmax i
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
      Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at ha
    norm_num at ha
    linarith
  have hprod : (s + 1) ^ 2 * (s - 1) ^ 2 = 4 := by
    rw [← mul_pow, show (s + 1) * (s - 1) = 2 by nlinarith]
    norm_num
  have he : ∑ i, (y i - 1) ^ 2 = (s - 1) ^ 2 := by
    refine le_antisymm hu ((mul_le_mul_iff_right₀ (by positivity : 0 < (s + 1) ^ 2)).mp ?_)
    linarith
  rw [he, hprod] at hbound
  refine ⟨by linarith, ?_⟩
  rw [hsum] at he
  change _ = 1 + s
  apply mul_left_cancel₀ (show s ≠ 0 by linarith)
  nlinarith

theorem sum_sqrt_le (hι : Fintype.card ι = 4) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 2) (hp : 4 / 3 ≤ ∑ i, x i ^ 2) :
    ∑ i, Real.sqrt (x i) ≤ 1 + Real.sqrt 3 := by
  rcases le_total (∑ i, Real.sqrt (x i)) (1 + Real.sqrt 3) with h | h
  · exact h
  exact (moment_le hι x hx hs h hp).2.le

end TDCSG.Tiling.SpinFlip
