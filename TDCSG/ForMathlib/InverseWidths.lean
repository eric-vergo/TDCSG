/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.ForMathlib.CirclePlace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two relations on reciprocal widths

At most two distinct translated heights on a common circle can have widths vanishing
at a given place. Two linear relations on the reciprocals, with weights differing by the
height, therefore force every width in their support to be algebraic.
-/

public section

namespace TDCSG

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  {s y : L} {w : ι → L} {a q : ι → K} {V : ValuationSubring L}

-- The divided difference at three heights eliminates both the radius and the common height.
private theorem inv_width_mem_of_two_poles (hV : ∀ b : K, algebraMap K L b ∈ V)
    (ha : Function.Injective a)
    (hw : ∀ i, w i ^ 2 + (y + algebraMap K L (a i)) ^ 2 = s)
    {i j k : ι} (hi : (w i)⁻¹ ∉ V) (hj : (w j)⁻¹ ∉ V)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : (w k)⁻¹ ∈ V := by
  by_contra hk
  have hm (b : K) (l : ι) (hl : (w l)⁻¹ ∉ V) :
      algebraMap K L b * w l ^ 2 ∈ V.nonunits := by
    have hw' := V.mem_nonunits_iff_or.mpr (Or.inr hl)
    rw [sq]
    exact mul_mem_nonunits (hV b) (mul_mem_nonunits (ValuationSubring.nonunits_subset hw') hw')
  apply algebraMap_notMem_nonunits hV (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (ha.ne hij)) (sub_ne_zero.mpr (ha.ne hjk))) (sub_ne_zero.mpr (ha.ne hki)))
  convert add_mem (add_mem (hm (a j - a k) i hi) (hm (a k - a i) j hj))
    (hm (a i - a j) k hk) using 1
  simp only [map_mul, map_sub]
  linear_combination
    (algebraMap K L (a k) - algebraMap K L (a j)) * hw i +
    (algebraMap K L (a i) - algebraMap K L (a k)) * hw j +
    (algebraMap K L (a j) - algebraMap K L (a i)) * hw k

variable [Fintype ι]

private theorem exists_other_pole (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hsum : ∑ i, algebraMap K L (q i) / w i = 0)
    {i : ι} (hi : q i ≠ 0) (hp : (w i)⁻¹ ∉ V) :
    ∃ j, j ≠ i ∧ q j ≠ 0 ∧ (w j)⁻¹ ∉ V := by
  classical
  by_contra h
  have hm : algebraMap K L (q i) / w i ∈ V := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    refine neg_mem (sum_mem fun j hj ↦ ?_)
    by_cases hq : q j = 0
    · rw [hq, map_zero, zero_div]
      exact V.zero_mem
    have hw : (w j)⁻¹ ∈ V :=
      by_contra fun hn ↦ h ⟨j, (Finset.mem_erase.mp hj).1, hq, hn⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hV _) hw
  have hinv := mul_mem (hV (q i)⁻¹) hm
  rw [div_eq_mul_inv, map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).mpr hi)] at hinv
  exact hp hinv

/-- Two vanishing weighted sums of reciprocal widths, with and without the corresponding
height offsets, force every width with nonzero coefficient to be algebraic. -/
theorem isAlgebraic_of_inverse_widths
    (ha : Function.Injective a)
    (hw : ∀ i, w i ^ 2 + (y + algebraMap K L (a i)) ^ 2 = s)
    (h₀ : ∑ i, algebraMap K L (q i) / w i = 0)
    (h₁ : ∑ i, algebraMap K L (q i * a i) / w i = 0)
    (i : ι) (hi : q i ≠ 0) : IsAlgebraic K (w i) := by
  by_contra htr
  obtain ⟨V, hV, hp⟩ := exists_valuationSubring_of_transcendental htr
  obtain ⟨j, hji, _, hj⟩ := exists_other_pole hV h₀ hi hp
  -- Eliminate the second pole by taking a linear combination of the two sums.
  have hsub : ∑ k, algebraMap K L (q k * (a k - a j)) / w k = 0 := by
    simp only [mul_sub, map_sub, sub_div, Finset.sum_sub_distrib, h₁]
    simp only [map_mul, ← div_mul_eq_mul_div, ← Finset.sum_mul, h₀, zero_mul, sub_zero]
  obtain ⟨k, hki, hq, hk⟩ := exists_other_pole hV hsub
    (mul_ne_zero hi (sub_ne_zero.mpr (ha.ne hji.symm))) hp
  have hjk : j ≠ k := by rintro rfl; simp at hq
  exact hk (inv_width_mem_of_two_poles hV ha hw hp hj hji.symm hjk hki)

end TDCSG
