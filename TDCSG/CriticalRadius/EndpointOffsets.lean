/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.EndpointBalance

/-!
# Offsets of balanced endpoints

A recurrent endpoint gives a limit of physical offsets. Balanced rational weights on the
two sides of a normalized support give two barycentres whose difference is algebraic:
the common height cancels and the longitudinal difference is twice the weighted width.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Metric Set
open scoped Real

/-- Physical offset `p - a` corresponding to a slice endpoint in the chart `(a - p) / V`. -/
@[expose] noncomputable def sliceEndpointOffset (r : ℝ) (V : ℂ) (y : ℝ) (right : Bool) : ℂ :=
  -V * linePoint (if right then √(r ^ 2 - y ^ 2) else -√(r ^ 2 - y ^ 2)) y

variable {r s y : ℝ} {p V : ℂ} {right : Bool}

/-- The offset of an endpoint of a nonempty slice lies on the boundary. -/
theorem norm_sliceEndpointOffset (hV : ‖V‖ = 1) (hr : 0 ≤ r) (hy : y ^ 2 ≤ r ^ 2) :
    ‖sliceEndpointOffset r V y right‖ = r := by
  rw [sliceEndpointOffset, norm_mul, norm_neg, hV, one_mul, ← sq_eq_sq₀ (norm_nonneg _) hr,
    ← dist_zero_right, dist_linePoint_sq, zero_re, zero_im, sub_zero, sub_zero]
  split <;> simp only [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hy), sub_add_cancel]

/-- If every visit outside a smaller disk has offset in `U`, all recurrent endpoints
belong to its closure. -/
theorem RecurrentSliceEndpoint.mem_closure {a : ℕ → ℂ} {U : Set ℂ}
    (he : RecurrentSliceEndpoint r p V a y right) (hV : ‖V‖ = 1)
    (ha : ∀ i, dist p (a i) ≤ r) (hs : s < r)
    (hU : ∀ i, s < dist p (a i) → p - a i ∈ U) :
    sliceEndpointOffset r V y right ∈ closure U := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min ε (r - s)
  obtain ⟨i, hi, hnear⟩ := (he δ (lt_min hε (sub_pos.mpr hs))).exists
  have hbound := abs_re_div_le_slice_halfWidth hV (ha i)
  have hy : y ^ 2 ≤ r ^ 2 := by
    rw [← hi]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      (sq_re_add_sq_im_div_le_of_dist_le hV (ha i))
  rw [hi] at hbound
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hcoord : -V * linePoint ((a i - p) / V).re y = p - a i := by
    rw [← hi, show linePoint _ _ = _ from re_add_im ((a i - p) / V), neg_mul,
      mul_div_cancel₀ _ hV₀, neg_sub]
  have hd : dist (sliceEndpointOffset r V y right) (p - a i) < δ := by
    rw [← hcoord, sliceEndpointOffset, dist_eq_norm, ← mul_sub, norm_mul, norm_neg, hV, one_mul,
      ← dist_eq_norm, (isometry_linePoint y).dist_eq, Real.dist_eq]
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr hs)
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnear ⊢ <;>
      exact abs_lt.mpr ⟨by linarith only [hnear, hδ, (abs_le.mp hbound).2],
        by linarith only [hnear, hδ, (abs_le.mp hbound).1]⟩
  refine ⟨p - a i, hU i ?_, hd.trans_le (min_le_left _ _)⟩
  have h := norm_sub_norm_le (sliceEndpointOffset r V y right) (p - a i)
  rw [norm_sliceEndpointOffset hV (dist_nonneg.trans (ha i)) hy,
    ← dist_eq_norm, ← dist_eq_norm] at h
  linarith only [h, hd.trans_le (min_le_right ε (r - s))]

variable {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ}

/-- The coordinate difference of the two endpoint barycentres in the unit chart. -/
private theorem barycentre_difference {l u : ℝ → ℚ}
    (hl : ∑ z ∈ S, l z = 1) (hu : ∑ z ∈ S, u z = 1)
    (hq : ∀ z ∈ S, l z + u z = 2 * q z) (r Y : ℝ) (V : ℂ) :
    (∑ z ∈ S, (l z : ℂ) * sliceEndpointOffset r V z false) -
      (∑ z ∈ S, (u z : ℂ) * sliceEndpointOffset r V z true) =
    V * linePoint (2 * ∑ z ∈ S, (q z : ℝ) * √(r ^ 2 - z ^ 2))
      (∑ z ∈ S, ((u z : ℝ) - l z) * (z - Y)) := by
  have hzero : (∑ z ∈ S, ((u z : ℝ) - l z) * Y) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Rat.cast_sum, ← Rat.cast_sum, hl, hu,
      sub_self, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
  rw [← Finset.sum_sub_distrib, linePoint]
  simp only [ofReal_mul, ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : (l z : ℂ) + u z = 2 * q z := by exact_mod_cast hq z hz
  simp only [sliceEndpointOffset, linePoint, Bool.false_eq_true, ↓reduceIte, ofReal_neg,
    ofReal_sub, ofReal_ratCast, ofReal_ofNat]
  linear_combination V * (↑(√(r ^ 2 - z ^ 2)) : ℂ) * hz'

/-- Balanced weights on eligible endpoints give rational barycentres on the two sides.
Their difference is a nonzero algebraic vector with prescribed longitudinal coordinate. -/
theorem IsNormalizedWidthSupport.exists_endpoint_barycentres
    (hs : IsNormalizedWidthSupport r Y S q) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V)
    {P : ℝ → Bool → Prop} (hbal : HasBalancedEndpointWeights S q P) :
    ∃ l u : ℝ → ℚ, (∑ z ∈ S, l z) = 1 ∧ (∑ z ∈ S, u z) = 1 ∧
      (∀ z ∈ S, 0 ≤ l z ∧ 0 ≤ u z ∧ l z + u z = 2 * q z ∧
        (0 < l z → P z false) ∧ (0 < u z → P z true)) ∧
      let v := (∑ z ∈ S, (l z : ℂ) * sliceEndpointOffset r V z false) -
        ∑ z ∈ S, (u z : ℂ) * sliceEndpointOffset r V z true
      IsAlgebraic ℚ v ∧ v ≠ 0 ∧
        (v / V).re = 2 * ∑ z ∈ S, (q z : ℝ) * √(r ^ 2 - z ^ 2) := by
  obtain ⟨a, b, ha, hb, hw⟩ := hbal
  let l (z : ℝ) := 2 * a z
  let u (z : ℝ) := 2 * b z
  have hl : ∑ z ∈ S, l z = 1 := by simp only [l, ← Finset.mul_sum, ha]; norm_num
  have hu : ∑ z ∈ S, u z = 1 := by simp only [u, ← Finset.mul_sum, hb]; norm_num
  have hq (z : ℝ) (hz : z ∈ S) : l z + u z = 2 * q z := by
    rw [← (hw z hz).2.2.1, mul_add]
  refine ⟨l, u, hl, hu, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨ha₀, hb₀, -, he, hf⟩ := hw z hz
    exact ⟨mul_nonneg zero_le_two ha₀, mul_nonneg zero_le_two hb₀, hq z hz,
      fun h ↦ he (pos_of_mul_pos_right h zero_le_two),
      fun h ↦ hf (pos_of_mul_pos_right h zero_le_two)⟩
  · let x := 2 * ∑ z ∈ S, (q z : ℝ) * √(r ^ 2 - z ^ 2)
    let y := ∑ z ∈ S, ((u z : ℝ) - l z) * (z - Y)
    have hx : 0 < x := mul_pos zero_lt_two hs.sum_pos
    have hxa : IsAlgebraic ℚ x := by simpa only [x, two_mul] using hs.alg.add hs.alg
    have hya : IsAlgebraic ℚ y := by
      apply mem_algebraicClosure_iff.mp
      refine (algebraicClosure ℚ ℝ).sum_mem fun z hz ↦ mem_algebraicClosure_iff.mpr ?_
      exact ((isAlgebraic_ratCast ℚ (u z)).sub (isAlgebraic_ratCast ℚ (l z))).mul (hs.height z hz)
    have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
    have he : (V * linePoint x y / V).re = x := by rw [mul_div_cancel_left₀ _ hV₀, linePoint_re]
    dsimp only
    rw [barycentre_difference hl hu hq r Y V]
    refine ⟨hVa.mul ?_, fun hv ↦ hx.ne ?_, he⟩
    · have hI : IsAlgebraic ℚ I :=
        IsAlgebraic.of_pow (n := 2) (by decide) (I_sq ▸ isAlgebraic_one.neg)
      exact ((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr hxa).add
        (((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr hya).mul hI)
    · rwa [hv, zero_div, zero_re] at he

end TDCSG.CriticalRadius
