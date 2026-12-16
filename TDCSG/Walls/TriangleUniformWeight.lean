/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformStep

/-!
# A weighted lattice estimate with arbitrary transverse offset
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {W d : ℝ} {P : Poly} {r : ℕ}

/-- Squared weight for a transverse derivative. -/
def weight (W x : ℝ) := 1 + x ^ 2 / W ^ 2

theorem weight_pos (W x : ℝ) : 0 < weight W x := by unfold weight; positivity

private def ramp (W x : ℝ) := x / (W + |x|)

private theorem ramp_abs (hw : 0 < W) (x : ℝ) : |ramp W x| ≤ 1 := by
  rw [ramp, abs_div, abs_of_pos (show 0 < W + |x| by positivity),
    div_le_iff₀ (by positivity)]
  linarith

private theorem ramp_step (hw : 1 ≤ W) (x : ℝ) :
    1 / weight W x ≤ 4 * W * (ramp W (x + 1) - ramp W x) := by
  have h : 0 < W := by linarith
  have h₁ : (W + |x|) * (W + |x + 1|) ≤ 4 * (W ^ 2 + x ^ 2) := by
    have ha : |x + 1| ≤ |x| + 1 := by simpa using abs_add_le x 1
    refine (mul_le_mul_of_nonneg_left (show W + |x + 1| ≤ 2 * (W + |x|) by
      linarith [abs_nonneg x]) (by positivity : 0 ≤ W + |x|)).trans ?_
    nlinarith only [sq_nonneg (W - |x|), sq_abs x]
  have h₂ : W / ((W + |x|) * (W + |x + 1|)) ≤ ramp W (x + 1) - ramp W x := by
    unfold ramp
    field_simp
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      linarith
    · rw [abs_of_nonpos hx]
      rcases le_total 0 (x + 1) with hy | hy
      · rw [abs_of_nonneg hy]
        nlinarith
      · rw [abs_of_nonpos hy]
        linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [show weight W x = (W ^ 2 + x ^ 2) / W ^ 2 by unfold weight; field_simp]
  field_simp
  linarith

/-- The reciprocal weight sum is independent of the transverse offset. -/
theorem reciprocal (hw : 1 ≤ W) (r : ℕ) (b : ℝ) :
    ∑ i ∈ Icc (-(r : ℤ)) r, 1 / weight W (i - b) ≤ 8 * W := by
  let f (j : ℕ) := ramp W (-(r : ℝ) + j - b)
  let n := ((r : ℤ) + 1 - -r).toNat
  rw [Int.Icc_eq_finset_map, sum_map]
  change (∑ j ∈ range n, 1 / weight W (((-(r : ℤ) + j : ℤ) : ℝ) - b)) ≤ _
  push_cast
  have h : 0 < W := by linarith
  calc
    _ ≤ ∑ j ∈ range n, 4 * W * (f (j + 1) - f j) := by
      refine sum_le_sum fun j _ ↦ ?_
      unfold f
      push_cast
      rw [show -(r : ℝ) + (j + 1) - b = -(r : ℝ) + j - b + 1 by ring]
      exact ramp_step hw _
    _ = 4 * W * (f n - f 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 8 * W := by
      have h₁ : f n ≤ 1 := (abs_le.mp (ramp_abs h _)).2
      have h₂ : -1 ≤ f 0 := (abs_le.mp (ramp_abs h _)).1
      nlinarith

/-- Parseval energy augmented by the transverse derivative. -/
def energy (d W : ℝ) (P : Poly) :=
  ∑ i ∈ P.coeff.support, weight W (height d i) * ‖P.coeff i‖ ^ 2

theorem energy_nonneg (d W : ℝ) (P : Poly) : 0 ≤ energy d W P :=
  sum_nonneg fun _ _ ↦ mul_nonneg (weight_pos _ _).le (sq_nonneg _)

theorem weighted_parseval {L : ℕ} (hL : 0 < L) (h : 2 * r < L) (hp : Inside P r) :
    energy d W P * (L : ℝ) ^ 2 =
      ∑ j ∈ grid L, (‖sample hL j P‖ ^ 2 + ‖sample hL j (diff d P)‖ ^ 2 / W ^ 2) := by
  have hs : (diff d P).coeff.support ⊆ P.coeff.support := by
    intro i hi
    simp only [Finsupp.mem_support_iff, diff_coeff] at hi ⊢
    exact right_ne_zero_of_mul hi
  simp only [div_eq_mul_inv]
  rw [sum_add_distrib, ← sum_mul, parseval hL h hp,
    parseval hL h (P := diff d P) (hs.trans hp), sum_subset hs
      (f := fun i ↦ ‖(diff d P).coeff i‖ ^ 2) (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, norm_zero]
        norm_num), energy, sum_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [diff_coeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, weight]
  ring

private theorem weighted_pair {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * x * y ≤ a * x ^ 2 * (1 / b) + b * y ^ 2 * (1 / a) := by
  field_simp
  linarith only [sq_nonneg (a * x - b * y)]

/-- A symmetric kernel is controlled by one reciprocal-weighted row sum.
The constant kernel controls coefficient mass and translated kernels give
a pointwise estimate for the square of a filter. -/
theorem weighted_sum (F : Index → Index → ℝ) (hf : ∀ i j, 0 ≤ F i j)
    (hs : ∀ i j, F i j = F j i) {B : ℝ}
    (hb : ∀ i, ∑ j ∈ P.coeff.support, 1 / weight W (height d j) * F i j ≤ B) :
    ∑ i ∈ P.coeff.support, ∑ j ∈ P.coeff.support,
      ‖P.coeff i‖ * ‖P.coeff j‖ * F i j ≤ energy d W P * B := by
  let s := P.coeff.support
  let g (i j : Index) :=
    weight W (height d i) * ‖P.coeff i‖ ^ 2 * (1 / weight W (height d j) * F i j)
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, g i j ≤ energy d W P * B := by
    rw [energy, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    unfold g
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (weight_pos _ _).le (sq_nonneg _))
  have h₂ : ∑ i ∈ s, ∑ j ∈ s, g j i ≤ energy d W P * B := by rw [sum_comm]; exact h₁
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [two_mul (energy _ _ _ * B), mul_sum]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  unfold g
  rw [hs j i]
  linarith only [mul_le_mul_of_nonneg_right
    (weighted_pair (x := ‖P.coeff i‖) (y := ‖P.coeff j‖) (weight_pos W (height d i))
      (weight_pos W (height d j))) (hf i j)]
end

end TDCSG.Walls.TriangleUniform
