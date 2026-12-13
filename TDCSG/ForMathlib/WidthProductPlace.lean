/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.ForMathlib.CirclePlace
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Products of translated circle factors at a zero of the radius

At a valuation where the radius vanishes, the two factors of each circle equation
determine a sign. A weighted sum equal to a nonzero real algebraic constant ensures
that the complementary factors are units. A vanishing sum with real algebraic weights
then forces the corresponding weighted sum of signs to vanish as well.
-/

public section

namespace TDCSG

open Complex

variable {ι : Type*} [Fintype ι] {V : ValuationSubring ℂ} {r y C : ℝ} {w a q c : ι → ℝ}

private theorem algebraic_ofReal {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) :=
  (isAlgebraic_algebraMap_iff (R := ℚ) (A := ℂ) ofReal_injective).mpr h

private theorem zero_of_algebraic_mem_nonunits (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    {z : ℂ} (hz : IsAlgebraic ℚ z) (hm : z ∈ V.nonunits) : z = 0 :=
  (V.mem_nonunits_iff_or.mp hm).resolve_right (fun h ↦ h (hV _ hz.inv))

private theorem unit_of_mul_congr (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    {z A B : ℂ} (hA : IsAlgebraic ℚ A) (hB : IsAlgebraic ℚ B) (hB₀ : B ≠ 0)
    (hm : A * z - B ∈ V.nonunits) : z ∈ V ∧ z⁻¹ ∈ V := by
  have hAz : A * z ∉ V.nonunits := by
    intro h
    apply hB₀
    apply zero_of_algebraic_mem_nonunits hV hB
    simpa using sub_mem h hm
  rw [V.mem_nonunits_iff_or, not_or, not_not] at hAz
  have hA₀ := left_ne_zero_of_mul hAz.1
  have h := add_mem (ValuationSubring.nonunits_subset hm) (hV _ hB)
  rw [sub_add_cancel] at h
  have hz := mul_mem (hV _ hA.inv) h
  rw [inv_mul_cancel_left₀ hA₀] at hz
  have hzi := mul_mem (hV _ hA) hAz.2
  rw [mul_inv, mul_inv_cancel_left₀ hA₀] at hzi
  exact ⟨hz, hzi⟩

private theorem weighted_approx (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    {e : ι → ℤ} (hq : ∀ i, IsAlgebraic ℚ (q i)) (hsum : ∑ i, q i * w i = C)
    (hm : ∀ i, (w i : ℂ) - I * (e i : ℂ) * ↑(y + a i) ∈ V.nonunits) :
    (C : ℂ) - I * ((↑(∑ i, q i * (e i : ℝ)) : ℂ) * y +
      ↑(∑ i, q i * (e i : ℝ) * a i)) ∈ V.nonunits := by
  rw [← hsum]
  simp only [ofReal_sum, ofReal_mul, ofReal_intCast, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ ↦ ?_
  convert mul_mem_nonunits (hV _ (algebraic_ofReal (hq i))) (hm i) using 1
  rw [ofReal_add]
  ring

private theorem signed_alg (a : ι → ℝ) (e : ι → ℤ) (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    IsAlgebraic ℚ (↑(∑ i, a i * (e i : ℝ)) : ℂ) := by
  apply algebraic_ofReal
  exact (IsIntegral.sum _ (fun i _ ↦ ((ha i).mul (isAlgebraic_intCast _)).isIntegral)).isAlgebraic

private theorem offset_alg (q a : ι → ℝ) (e : ι → ℤ)
    (hq : ∀ i, IsAlgebraic ℚ (q i)) (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    IsAlgebraic ℚ (↑(∑ i, q i * (e i : ℝ) * a i) : ℂ) := by
  apply algebraic_ofReal
  exact (IsIntegral.sum _ (fun i _ ↦ (((hq i).mul
    (isAlgebraic_intCast _)).mul (ha i)).isIntegral)).isAlgebraic

private theorem sign_sum_zero (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hq : ∀ i, IsAlgebraic ℚ (q i))
    (hc : ∀ i, IsAlgebraic ℚ (c i)) (hC : IsAlgebraic ℚ C) (hC₀ : C ≠ 0)
    (hsum : ∑ i, q i * w i = C) (hrel : ∑ i, c i * w i = 0)
    {e : ι → ℤ} (hm : ∀ i, (w i : ℂ) - I * (e i : ℂ) * ↑(y + a i) ∈ V.nonunits) :
    ∑ i, c i * (e i : ℝ) = 0 := by
  let Q := ∑ i, q i * (e i : ℝ)
  let B := ∑ i, c i * (e i : ℝ)
  let T := ∑ i, q i * (e i : ℝ) * a i
  let U := ∑ i, c i * (e i : ℝ) * a i
  have hQ := signed_alg q e hq
  have hB := signed_alg c e hc
  have hT := offset_alg q a e hq ha
  have hU := offset_alg c a e hc ha
  -- Eliminating the common height gives an algebraic element in the maximal ideal.
  have h : (B : ℂ) * C - I * ((B : ℂ) * T - (Q : ℂ) * U) ∈ V.nonunits := by
    convert sub_mem (mul_mem_nonunits (hV _ hB) (weighted_approx hV hq hsum hm))
      (mul_mem_nonunits (hV _ hQ) (weighted_approx hV hc hrel hm)) using 1
    rw [ofReal_zero]
    dsimp only [B, Q, T, U]
    ring
  have he := zero_of_algebraic_mem_nonunits hV
    ((hB.mul (algebraic_ofReal hC)).sub ((isIntegral_I ℚ).isAlgebraic.mul
      ((hB.mul hT).sub (hQ.mul hU)))) h
  have hBC : B * C = 0 := by
    simpa [mul_re, mul_im] using congrArg Complex.re he
  exact (mul_eq_zero.mp hBC).resolve_right hC₀

private theorem complementary_unit (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hq : ∀ i, IsAlgebraic ℚ (q i))
    (hC : IsAlgebraic ℚ C) (hC₀ : C ≠ 0) (hsum : ∑ i, q i * w i = C)
    {e : ι → ℤ} (hm : ∀ i, (w i : ℂ) - I * (e i : ℂ) * ↑(y + a i) ∈ V.nonunits)
    (i : ι) (hi : e i = 1 ∨ e i = -1) :
    let d := (w i : ℂ) + I * (e i : ℂ) * ↑(y + a i)
    d ∈ V ∧ d⁻¹ ∈ V := by
  let Q := ∑ j, q j * (e j : ℝ)
  let T := ∑ j, q j * (e j : ℝ) * a j
  have hQ := signed_alg q e hq
  have hT := offset_alg q a e hq ha
  have hE : IsAlgebraic ℚ (2 * (e i : ℂ)) := by
    rw [two_mul]
    exact (isAlgebraic_intCast _).add (isAlgebraic_intCast _)
  -- The product by Q reduces to an algebraic number with real part ±2C.
  let B := 2 * (e i : ℂ) * ((C : ℂ) - I * ((T : ℂ) - (Q : ℂ) * a i))
  have hB : IsAlgebraic ℚ B := hE.mul ((algebraic_ofReal hC).sub
    ((isIntegral_I ℚ).isAlgebraic.mul (hT.sub (hQ.mul (algebraic_ofReal (ha i))))))
  have hB₀ : B ≠ 0 := by
    intro h
    rcases hi with h' | h' <;> simpa [B, h', mul_re, mul_im, hC₀] using congrArg Complex.re h
  apply unit_of_mul_congr hV hQ hB hB₀
  convert sub_mem (mul_mem_nonunits (hV _ hQ) (hm i))
    (mul_mem_nonunits (hV _ hE) (weighted_approx hV hq hsum hm)) using 1
  rw [ofReal_add]
  dsimp only [B, Q, T]
  ring

private theorem prod_zpow_cancel {z : ℂ} (hz : z ≠ 0) (e p : ι → ℤ)
    (hp : ∑ i, p i * e i = 0) (u : ι → ℂ) :
    ∏ i, (u i * z ^ e i) ^ p i = ∏ i, u i ^ p i := by
  classical
  have heq (S : Finset ι) : ∏ i ∈ S, z ^ (p i * e i) = z ^ (∑ i ∈ S, p i * e i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hz]
  simp only [mul_zpow, Finset.prod_mul_distrib, ← zpow_mul, mul_comm (e _), heq, hp,
    zpow_zero, mul_one]

private theorem prod_zpow_mem {u : ι → ℂ} (hu : ∀ i, u i ∈ V ∧ (u i)⁻¹ ∈ V) (p : ι → ℤ) :
    ∏ i, u i ^ p i ∈ V := by
  refine prod_mem fun i _ ↦ ?_
  cases p i with
  | ofNat n => exact pow_mem (hu i).1 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem (hu i).2 _

/-- At a zero of the radius, integer powers annihilating the sign relations of a
vanishing width sum give a unit product of normalized circle factors. -/
theorem width_product_units_of_notMem_inv
    (hV : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ V)
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hq : ∀ i, IsAlgebraic ℚ (q i))
    (hc : ∀ i, IsAlgebraic ℚ (c i)) (hC : IsAlgebraic ℚ C) (hC₀ : C ≠ 0)
    (hw : ∀ i, w i ^ 2 + (y + a i) ^ 2 = r ^ 2) (hsum : ∑ i, q i * w i = C)
    (hrel : ∑ i, c i * w i = 0) (hinv : (r : ℂ)⁻¹ ∉ V) (p : ι → ℤ)
    (hp : ∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0) :
    let z := ∏ i, (((w i : ℂ) + I * ↑(y + a i)) / (r : ℂ)) ^ p i
    z ∈ V ∧ z⁻¹ ∈ V := by
  have hr : (r : ℂ) ≠ 0 := fun h ↦ hinv (by rw [h, inv_zero]; exact V.zero_mem)
  have hs : ((r : ℂ) ^ 2)⁻¹ ∉ V := by
    intro hs
    have hm := mul_mem ((V.mem_or_inv_mem _).resolve_right hinv) hs
    rw [sq, mul_inv, mul_inv_cancel_left₀ hr] at hm
    exact hinv hm
  have hf (i : ι) :
      ((w i : ℂ) - I * ↑(y + a i)) * ((w i : ℂ) + I * ↑(y + a i)) = (r : ℂ) ^ 2 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, I_sq, neg_one_mul, sub_neg_eq_add,
      ← ofReal_pow, ← ofReal_pow, ← ofReal_add, hw, ofReal_pow]
  have hsign (i : ι) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (w i : ℂ) - I * (e : ℂ) * ↑(y + a i) ∈ V.nonunits := by
    by_cases hi : (w i : ℂ) - I * ↑(y + a i) ∈ V.nonunits
    · exact ⟨1, Or.inl rfl, by simpa using hi⟩
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [Int.cast_neg, Int.cast_one, mul_neg_one, neg_mul, sub_neg_eq_add]
    apply V.mem_nonunits_iff_or.mpr
    right
    intro h
    apply hs
    rw [← hf i, mul_inv]
    rw [V.mem_nonunits_iff_or, not_or, not_not] at hi
    exact mul_mem hi.2 h
  choose e he hm using hsign
  have hp' := hp e (sign_sum_zero hV ha hq hc hC hC₀ hsum hrel hm)
  let u (i : ι) := ((w i : ℂ) + I * ↑(y + a i)) / (r : ℂ)
  -- Correct each factor by the signed radius. The corrections cancel in the product.
  have hu (i : ι) : u i * (r : ℂ) ^ e i ∈ V ∧ (u i * (r : ℂ) ^ e i)⁻¹ ∈ V := by
    have hd := complementary_unit hV ha hq hC hC₀ hsum hm i (he i)
    dsimp only at hd
    dsimp only [u]
    rcases he i with hi | hi
    · rw [hi, zpow_one, div_mul_cancel₀ _ hr]
      simpa only [hi, Int.cast_one, mul_one] using hd
    · rw [hi, zpow_neg, zpow_one, ← div_eq_mul_inv, div_div]
      have heq : ((w i : ℂ) + I * ↑(y + a i)) / ((r : ℂ) * r) =
          ((w i : ℂ) - I * ↑(y + a i))⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← mul_div_assoc, hf, ← sq, div_self (pow_ne_zero 2 hr)]
      rw [heq, inv_inv]
      simpa only [hi, Int.cast_neg, Int.cast_one, mul_neg_one, neg_mul,
        ← sub_eq_add_neg] using hd.symm
  change ∏ i, u i ^ p i ∈ V ∧ (∏ i, u i ^ p i)⁻¹ ∈ V
  rw [← prod_zpow_cancel hr e p hp' u, ← Finset.prod_inv_distrib]
  refine ⟨prod_zpow_mem hu p, ?_⟩
  simp only [← zpow_neg]
  exact prod_zpow_mem hu (fun i ↦ -p i)

end TDCSG
