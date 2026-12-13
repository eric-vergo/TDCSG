/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.RingTheory.Algebraic.Defs
import TDCSG.ForMathlib.HeightValuation
import TDCSG.ForMathlib.WidthProductPlace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Algebraic products of normalized circle factors

A relation among the widths at algebraic translates of a common height restricts the
signs appearing in valuations where the radius vanishes. Integer exponents annihilating
all the resulting sign relations give algebraic products of normalized circle factors.
-/

public section

open Complex IntermediateField
open scoped BigOperators

namespace TDCSG.CriticalRadius

private theorem zpow_mem_of_inv_mem {V : ValuationSubring ℂ} {z : ℂ}
    (hz : z ∈ V) (hzi : z⁻¹ ∈ V) (p : ℤ) : z ^ p ∈ V := by
  cases p with
  | ofNat n => exact pow_mem hz n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hzi _

private theorem inv_width_product_mem_of_mem_inv {ι : Type*} [Fintype ι]
    {V : ValuationSubring ℂ} {r y C : ℝ} {w a q : ι → ℝ}
    (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hq : ∀ i, IsAlgebraic ℚ (q i))
    (hC : IsAlgebraic ℚ C) (hC₀ : C ≠ 0)
    (hw : ∀ i, w i ^ 2 + (y + a i) ^ 2 = r ^ 2)
    (hsum : ∑ i, q i * w i = C) (hr : r ≠ 0) (hinv : (r : ℂ)⁻¹ ∈ V) (p : ι → ℤ) :
    (∏ i, (((w i : ℂ) + I * ↑(y + a i)) / (r : ℂ)) ^ p i)⁻¹ ∈ V := by
  let K := algebraicClosure ℚ ℂ
  let lift (x : ℝ) (hx : IsAlgebraic ℚ x) : K :=
    ⟨(x : ℂ), mem_algebraicClosure_iff.mpr
      ((isAlgebraic_algebraMap_iff (R := ℚ) (A := ℂ) ofReal_injective).mpr hx)⟩
  let A (i : ι) := lift (a i) (ha i)
  let Q (i : ι) := lift (q i) (hq i)
  let C' := lift C hC
  let j : K := ⟨I, mem_algebraicClosure_iff.mpr (isIntegral_I ℚ).isAlgebraic⟩
  have hVK (b : K) : algebraMap K ℂ b ∈ V :=
    hV b (mem_algebraicClosure_iff.mp b.property)
  have hj : j ^ 2 = -1 := by
    apply Subtype.ext
    exact I_sq
  have hw' (i : ι) : (w i : ℂ) ^ 2 + ((y : ℂ) + algebraMap K ℂ (A i)) ^ 2 = (r : ℂ) ^ 2 := by
    change (w i : ℂ) ^ 2 + ((y : ℂ) + (a i : ℂ)) ^ 2 = (r : ℂ) ^ 2
    exact_mod_cast hw i
  have hsum' : ∑ i, algebraMap K ℂ (Q i) * (w i : ℂ) = algebraMap K ℂ C' := by
    change ∑ i, (q i : ℂ) * (w i : ℂ) = (C : ℂ)
    exact_mod_cast hsum
  have hsep (e : ι → K) (he : ∀ i, e i = j ∨ e i = -j) : ∑ i, Q i * e i * A i ≠ C' := by
    intro heq
    have hre := congrArg (fun b : K ↦ (algebraMap K ℂ b).re) heq
    change (algebraMap K ℂ (∑ i, Q i * e i * A i)).re = C at hre
    rw [map_sum, Complex.re_sum] at hre
    apply hC₀
    rw [← hre]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, map_mul]
    rcases he i with h | h
    · rw [h]
      change ((q i : ℂ) * I * (a i : ℂ)).re = 0
      simp [Complex.mul_re, Complex.mul_im]
    · rw [h, map_neg]
      change ((q i : ℂ) * -I * (a i : ℂ)).re = 0
      simp [Complex.mul_re, Complex.mul_im]
  have hC' : C' ≠ 0 := by
    intro hc
    exact ofReal_ne_zero.mpr hC₀ (congrArg Subtype.val hc)
  rw [← Finset.prod_inv_distrib]
  refine prod_mem fun i _ ↦ ?_
  let u := ((w i : ℂ) + I * ↑(y + a i)) / (r : ℂ)
  obtain ⟨hu, hui⟩ : u ∈ V ∧ u⁻¹ ∈ V := by
    let u' := ((w i : ℂ) + I * ((y : ℂ) + (a i : ℂ))) / (r : ℂ)
    have hu := width_ratio_units_of_circle_relation hVK hj hw' hsum' hsep
      hC' (ofReal_ne_zero.mpr hr) hinv (hw' i)
    change u' ∈ V ∧ (u')⁻¹ ∈ V at hu
    simpa only [u, u', ofReal_add] using hu
  change (u ^ p i)⁻¹ ∈ V
  rw [← zpow_neg]
  exact zpow_mem_of_inv_mem hu hui _

/-- If an algebraic linear relation among the widths vanishes, then every integer
exponent vector annihilating its integer sign relations gives an algebraic product
of normalized circle factors. -/
theorem isAlgebraic_width_product {ι : Type*} [Fintype ι] {r y C : ℝ}
    {w a q c : ι → ℝ} (ha : ∀ i, IsAlgebraic ℚ (a i)) (hq : ∀ i, IsAlgebraic ℚ (q i))
    (hc : ∀ i, IsAlgebraic ℚ (c i)) (hC : IsAlgebraic ℚ C) (hC₀ : C ≠ 0)
    (hw : ∀ i, w i ^ 2 + (y + a i) ^ 2 = r ^ 2) (hsum : ∑ i, q i * w i = C)
    (hrel : ∑ i, c i * w i = 0) (hr : r ≠ 0) (p : ι → ℤ)
    (hp : ∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0) :
    IsAlgebraic ℚ (∏ i, (((w i : ℂ) + I * ↑(y + a i)) / (r : ℂ)) ^ p i) := by
  by_contra htr
  obtain ⟨V, hV, hPole⟩ :=
    exists_valuationSubring_of_transcendental (Transcendental.algebraicClosure htr)
  have hValg (z : ℂ) (hz : IsAlgebraic ℚ z) : z ∈ V :=
    hV ⟨z, mem_algebraicClosure_iff.mpr hz⟩
  apply hPole
  by_cases hinv : (r : ℂ)⁻¹ ∈ V
  · exact inv_width_product_mem_of_mem_inv hValg ha hq hC hC₀ hw hsum hr hinv p
  · exact (width_product_units_of_notMem_inv hValg ha hq hc hC hC₀ hw hsum hrel hinv p hp).2

end TDCSG.CriticalRadius

end
