/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameChord
public import TDCSG.Family.ApproximateSpinReturn
import Mathlib.RingTheory.Polynomial.RationalRoot
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SliceChord
import TDCSG.Family.FrameReturn

/-!
# Chords from approximate spin returns

An approximate return whose frame factor has irrational real part produces collinear
shifts with irrational ratio at every larger radius. These give algebraic chords
and split chords with one word for each translation.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R r : ℝ} {p α s : ℂ}

/-- A root of unity whose order does not divide twelve has irrational real part. -/
theorem irrational_two_mul_re_of_pow_eq_one_of_pow_twelve_ne_one (hn : n ≠ 0)
    (ha : α ^ n = 1) (h : α ^ 12 ≠ 1) : Irrational (2 * α.re) := by
  by_contra hirr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
  have hq' : ((2 * α.re : ℝ) : ℂ) = (q : ℂ) := by exact_mod_cast hq
  have hnorm : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one ha hn
  have ha₀ : α ≠ 0 := norm_ne_zero_iff.1 (hnorm.trans_ne one_ne_zero)
  have htrace : ((2 * α.re : ℝ) : ℂ) = α + α⁻¹ := by
    rw [inv_eq_conj hnorm, add_conj]
  have hI : IsIntegral ℤ (q : ℂ) := by
    rw [← hq', htrace]
    exact (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (ha ▸ isIntegral_one)).add
      (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by
        rw [inv_pow, ha, inv_one]
        exact isIntegral_one))
  obtain ⟨k, hk⟩ := hI.mem_range_ratCast_iff.1 ⟨q, rfl⟩
  have htracek : ((2 * α.re : ℝ) : ℂ) = (k : ℂ) := hq'.trans hk.symm
  have hreal : 2 * α.re = (k : ℝ) := by exact_mod_cast htracek
  have hre : |α.re| ≤ 1 := (abs_re_le_norm α).trans_eq hnorm
  obtain ⟨hlo, hhi⟩ := abs_le.1 hre
  have hklo : -2 ≤ k := by exact_mod_cast (show (-2 : ℝ) ≤ (k : ℝ) by linarith)
  have hkhi : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ (2 : ℝ) by linarith)
  have he : α ^ 2 - (k : ℂ) * α + 1 = 0 := by
    rw [← htracek, htrace, add_mul, inv_mul_cancel₀ ha₀]
    ring
  apply h
  rcases (show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> norm_num at he
  · have hzero : (α + 1) ^ 2 = 0 := by linear_combination he
    have hneg : α = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.1 hzero)
    norm_num [hneg]
  · have hcube : α ^ 3 = 1 := by linear_combination (α - 1) * he
    rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, hcube, one_pow]
  · have hsq : α ^ 2 = -1 := by linear_combination he
    rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, hsq]
    norm_num
  · have hcube : α ^ 3 = -1 := by linear_combination (α + 1) * he
    rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, hcube]
    norm_num
  · have hzero : (α - 1) ^ 2 = 0 := by linear_combination he
    rw [sub_eq_zero.1 (sq_eq_zero_iff.1 hzero), one_pow]

/-- If an infinite orbit has a near-return factor whose real part is irrational, every
larger radius has an algebraic chord and a split chord with one word per translation. -/
theorem hasAlgebraicChord_and_exists_hasSplitChord_of_mem_closure_frameEndpoints
    (hp : (orbit n n R R p).Infinite) (h : p ∈ closure (frameEndpoints n R p α))
    (hα : Irrational (2 * α.re)) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨t, hRt, htr⟩ := exists_between hr
  obtain ⟨u, hRu, hut⟩ := exists_between hRt
  obtain ⟨z, hz, -⟩ := Metric.mem_closure_iff.1 h 1 one_pos
  have hnorm : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one
    (((mem_frameEndpoints_iff_reachableFrame hn).1 hz).pow_fst_eq_one hn) hn
  have ha₀ : α ≠ 0 := norm_ne_zero_iff.1 (hnorm.trans_ne one_ne_zero)
  obtain ⟨d, hd, hd₀, hdsmall⟩ := exists_nonzero_frameShift_norm_lt hn hp
    (ε := (r - t) / 16) (by positivity)
  have hpow := mem_closure_frameEndpoints_pow_of_lt hn h hRu 2
  let v : Fin 4 → ℂ := ![d, α⁻¹ * d, (α ^ 2)⁻¹ * d, d]
  have hv (i : Fin 4) : FrameShift n t p (v i) := by
    fin_cases i
    · exact hd.mono hRt.le
    · exact hd.inv_mul_of_mem_closure_frameEndpoints hn h hRt
    · exact (hd.mono hRu.le).inv_mul_of_mem_closure_frameEndpoints hn hpow hut
    · exact hd.mono hRt.le
  have hsmall (i : Fin 4) : ‖v i‖ < (r - t) / 16 := by
    fin_cases i <;> simpa [v, norm_mul, norm_inv, norm_pow, hnorm] using hdsmall
  have hratio : (2 * α.re) • (α⁻¹ * d) = d + (α ^ 2)⁻¹ * d := by
    rw [real_smul, ← add_conj, ← inv_eq_conj hnorm]
    simp only [add_mul, ← mul_assoc, mul_inv_cancel₀ ha₀, one_mul, ← pow_two, inv_pow]
  have h₁ : α⁻¹ * d ∈ AddSubgroup.closure (range v) :=
    AddSubgroup.subset_closure ⟨1, rfl⟩
  have h₂ : (2 * α.re) • (α⁻¹ * d) ∈ AddSubgroup.closure (range v) := by
    rw [hratio]
    exact (AddSubgroup.closure (range v)).add_mem
      (AddSubgroup.subset_closure ⟨0, rfl⟩) (AddSubgroup.subset_closure ⟨2, rfl⟩)
  have hne := mul_ne_zero (inv_ne_zero ha₀) hd₀
  exact ⟨hasAlgebraicChord_of_small_frameShifts hn htr hv hsmall hne hα h₁ h₂,
    exists_hasSplitChord_of_small_frameShifts htr hv hsmall hne hα h₁ h₂⟩

/-- Approximate spin returns with an irrational real part of their squared phase
produce both kinds of chords at every larger radius. -/
theorem HasApproximateSpinReturn.hasAlgebraicChord_and_exists_hasSplitChord
    (h : HasApproximateSpinReturn n R p s) (hp : (orbit n n R R p).Infinite)
    (hs : Irrational (2 * (s ^ 2).re)) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  have hI : R ∈ infiniteRadii n := infinite_GG_of_infinite_orbit hp
  have hn := order_ne_zero_of_nonempty ⟨R, hI⟩
  have hR : 0 < R := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii hI)
  exact hasAlgebraicChord_and_exists_hasSplitChord_of_mem_closure_frameEndpoints hp
    (h.mem_closure_frameEndpoints hn hR) hs hr

/-- If an infinite critical orbit has a near-return factor with irrational real part
and the critical radius is transcendental, algebraic chords occur exactly above it. -/
theorem hasAlgebraicChord_iff_criticalRadius_lt_of_mem_closure_frameEndpoints
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (h : p ∈ closure (frameEndpoints n (criticalRadius n) p α))
    (hα : Irrational (2 * α.re)) (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    HasAlgebraicChord n r ↔ criticalRadius n < r := by
  refine ⟨fun hc ↦ lt_of_le_of_ne (criticalRadius_le hc.hasAlgebraicSliceWalk.infinite_GG) ?_, ?_⟩
  · rintro rfl
    exact hR hc.hasAlgebraicSliceWalk.isAlgebraic_criticalRadius
  · intro hr
    exact (hasAlgebraicChord_and_exists_hasSplitChord_of_mem_closure_frameEndpoints hp h hα hr).1

/-- The generator factor gives chords from near-returns whenever the rotation field
has degree greater than two. -/
theorem hasAlgebraicChord_and_exists_hasSplitChord_of_mem_closure_frameEndpoints_factor
    (hp : (orbit n n R R p).Infinite)
    (h : p ∈ closure (frameEndpoints n R p (Letter.factor n .a)))
    (hn : 2 < n.totient) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  exact hasAlgebraicChord_and_exists_hasSplitChord_of_mem_closure_frameEndpoints hp h
    (irrational_two_mul_re_factor hn) hr

end TDCSG.Family

end
