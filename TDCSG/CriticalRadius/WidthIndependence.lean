/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TDCSG.CriticalRadius.WidthDerivative
import TDCSG.CriticalRadius.WidthProduct
import TDCSG.ForMathlib.InverseWidths
import Mathlib.Tactic.LinearCombination

/-!
# Linear independence of translated widths

At a transcendental radius, one positive algebraic sum of widths forces
linear independence of all positive widths at distinct algebraic translates
of one height over the field of real algebraic numbers. Every algebraic
sum is then a scalar multiple of the given one.
-/

public section

namespace TDCSG.CriticalRadius

open IntermediateField

local notation "K" => (algebraicClosure ℚ ℝ)

variable {ι : Type*} [Fintype ι] {R y : ℝ} {h w q c : ι → ℝ}

omit [Fintype ι] in
private theorem isAlgebraic_of_two_translated_widths
    (hinj : Function.Injective h) (ha : ∀ i, IsAlgebraic ℚ (h i))
    (hsq : ∀ i, w i ^ 2 + (y + h i) ^ 2 = R ^ 2) {i j : ι} (hij : i ≠ j)
    (hi : IsAlgebraic ℚ (w i)) (hj : IsAlgebraic ℚ (w j)) : IsAlgebraic ℚ R := by
  have hy : IsAlgebraic ℚ y := by
    have he : y = (w i ^ 2 + h i ^ 2 - (w j ^ 2 + h j ^ 2)) / (2 * (h j - h i)) := by
      apply (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hinj.ne hij.symm)))).mpr
      linear_combination hsq j - hsq i
    rw [he, div_eq_mul_inv]
    have htwo : IsAlgebraic ℚ (2 : ℝ) := mem_algebraicClosure_iff.mp (ofNat_mem K 2)
    exact (((hi.pow 2).add ((ha i).pow 2)).sub ((hj.pow 2).add ((ha j).pow 2))).mul
      (htwo.mul ((ha j).sub (ha i))).inv
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← hsq i]
  exact (hi.pow 2).add ((hy.add (ha i)).pow 2)

variable (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R) (hinj : Function.Injective h)
  (ha : ∀ i, IsAlgebraic ℚ (h i)) (hw : ∀ i, 0 < w i)
  (hsq : ∀ i, w i ^ 2 + (y + h i) ^ 2 = R ^ 2)
  (hqa : ∀ i, IsAlgebraic ℚ (q i)) (hq : ∀ i, 0 ≤ q i)
  (hpos : 0 < ∑ i, q i * w i) (halg : IsAlgebraic ℚ (∑ i, q i * w i))

include hR htr hinj ha hw hsq hqa hq hpos halg

/-- A vanishing algebraic combination of positive widths at distinct translated
heights has only zero coefficients. -/
theorem width_coeff_eq_zero (hca : ∀ i, IsAlgebraic ℚ (c i))
    (hsum : ∑ i, c i * w i = 0) : ∀ i, c i = 0 := by
  classical
  obtain ⟨h₀, h₁⟩ :=
    inverse_width_sums_eq_zero hR htr ha hw hsq hqa hca hq hpos halg hsum
      (isAlgebraic_width_product ha hqa hca halg hpos.ne' hsq rfl hsum hR.ne')
  let a (i : ι) : K := ⟨h i, mem_algebraicClosure_iff.mpr (ha i)⟩
  let b (i : ι) : K := ⟨c i, mem_algebraicClosure_iff.mpr (hca i)⟩
  have ha' : Function.Injective a := fun _ _ he ↦ hinj (congrArg Subtype.val he)
  have hw' (i : ι) (hi : c i ≠ 0) : IsAlgebraic ℚ (w i) := by
    refine IsAlgebraic.restrictScalars ℚ
      (isAlgebraic_of_inverse_widths (w := w) (y := y) (s := R ^ 2) (q := b)
        ha' hsq h₀ h₁ i ?_)
    exact fun he ↦ hi (congrArg Subtype.val he)
  intro i
  by_contra hi
  have hz (j : ι) (hji : j ≠ i) : c j = 0 := by
    by_contra hj
    exact htr (isAlgebraic_of_two_translated_widths hinj ha hsq hji (hw' j hj) (hw' i hi))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji ↦ by rw [hz j hji,
    zero_mul])] at hsum
  exact mul_ne_zero hi (hw i).ne' hsum

/-- Positive widths at distinct translated heights are linearly independent over
the real algebraic numbers. -/
theorem linearIndependent_widths : LinearIndependent K w := by
  refine Fintype.linearIndependent_iff.mpr fun b hb i ↦ ?_
  apply Subtype.ext
  exact width_coeff_eq_zero hR htr hinj ha hw hsq hqa hq hpos halg
    (fun j ↦ mem_algebraicClosure_iff.mp (b j).property) hb i

/-- Any algebraic combination of widths with algebraic value is proportional to the
given positive relation, including at heights omitted from that relation. -/
theorem width_coeff_eq_mul (hca : ∀ i, IsAlgebraic ℚ (c i))
    (hsum : IsAlgebraic ℚ (∑ i, c i * w i)) :
    ∀ i, c i = ((∑ j, c j * w j) / (∑ j, q j * w j)) * q i := by
  let t := (∑ i, c i * w i) / (∑ i, q i * w i)
  have ht : IsAlgebraic ℚ t := by
    unfold t
    rw [div_eq_mul_inv]
    exact hsum.mul halg.inv
  have hz : ∑ i, (c i - t * q i) * w i = 0 := by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
  intro i
  exact sub_eq_zero.mp (width_coeff_eq_zero hR htr hinj ha hw hsq hqa hq hpos halg
    (fun j ↦ (hca j).sub (ht.mul (hqa j))) hz i)

end TDCSG.CriticalRadius
