/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumPrime
public import TDCSG.Continuation.MultiplicativeSpectrumObserver
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Prime-period rigidity for the canonical chord weights

The prime-period estimate uses the exact grouped weights of the squared-distance table.
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset

variable {p : ℕ} {χ : DirichletCharacter ℂ p}

/-- At a root of unity the folded weight is a sum of reciprocal powers with character weights. -/
theorem chordWeight_eq_sum {D : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hD : z + z⁻¹ = 2 - (D : ℂ)) :
    chordWeight χ D = ∑ k ∈ range (p / 2), χ ((k + 1 : ℕ) : ZMod p) *
      (z ^ (k + 1) + z⁻¹ ^ (k + 1)) := by
  unfold chordWeight
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm, two_mul_chordMode hz hD]

private theorem isIntegral_character [NeZero p] (χ : DirichletCharacter ℂ p) (x : ZMod p) :
    IsIntegral ℤ (χ x) := by
  by_cases h : IsUnit x
  · have : Fintype (ZMod p)ˣ := Fintype.ofFinite _
    exact isIntegral_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Fintype.card (ZMod p)ˣ, Fintype.card_pos,
        (mem_rootsOfUnity' _ _).mp (χ.apply_mem_rootsOfUnity h.unit)⟩)
  · rw [χ.map_nonunit h]
    exact isIntegral_zero

private theorem isIntegral_weight [NeZero p] {D : ℝ} {z : ℂ} (hz : IsOfFinOrder z)
    (hD : z + z⁻¹ = 2 - (D : ℂ)) : IsIntegral ℤ (chordWeight χ D) := by
  obtain ⟨q, hq, hpow⟩ := hz.exists_pow_eq_one
  have hnz : z ≠ 0 := fun h ↦ by simp [h, hq.ne'] at hpow
  rw [chordWeight_eq_sum hnz hD]
  apply IsIntegral.sum
  intro k _
  have hi : IsIntegral ℤ z := isIntegral_of_isOfFinOrder hz
  have hv : IsIntegral ℤ z⁻¹ := by
    apply IsIntegral.of_pow hq
    simp [inv_pow, hpow, isIntegral_one]
  exact (isIntegral_character χ _).mul ((hi.pow _).add (hv.pow _))

private theorem norm_weight_le {D : ℝ} {z : ℂ} (hz : IsOfFinOrder z)
    (hD : z + z⁻¹ = 2 - (D : ℂ)) : ‖chordWeight χ D‖ ≤ 2 * (p / 2 : ℕ) := by
  obtain ⟨q, hq, hpow⟩ := hz.exists_pow_eq_one
  have hnz : z ≠ 0 := fun h ↦ by simp [h, hq.ne'] at hpow
  have hon := Complex.norm_eq_one_of_pow_eq_one hpow hq.ne'
  rw [chordWeight_eq_sum hnz hD]
  calc
    _ ≤ ∑ k ∈ range (p / 2), ‖χ ((k + 1 : ℕ) : ZMod p) *
        (z ^ (k + 1) + z⁻¹ ^ (k + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (p / 2), (2 : ℝ) := by
      refine sum_le_sum fun k _ ↦ ?_
      have hb : ‖z ^ (k + 1) + z⁻¹ ^ (k + 1)‖ ≤ 2 := by
        simpa [norm_pow, hon, ← two_mul] using norm_add_le (z ^ (k + 1)) (z⁻¹ ^ (k + 1))
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (χ.norm_le_one _) hb (norm_nonneg _) zero_le_one
    _ = _ := by simp [mul_comm]

/-- The folded weight at zero vanishes for a nonprincipal even character at odd order. -/
theorem chordWeight_zero [NeZero p] (hp1 : 1 < p) (hodd : Odd p) (hχ : χ ≠ 1)
    (heven : ∀ x, χ (-x) = χ x) : chordWeight χ 0 = 0 := by
  classical
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp1.ne'
  let m := p / 2
  have hp : p = m + m + 1 := by
    obtain ⟨k, hk⟩ := hodd
    dsimp [m]
    omega
  let f (k : ℕ) := χ (k : ZMod p)
  have hsum : ∑ k ∈ range p, f k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ x : ZMod p, χ x := by
        refine (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun k ↦ ?_)
        change χ ((k.val : ℕ) : ZMod p) = χ (ZMod.finEquiv p k)
        rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p k)]
        cases p with
        | zero => exact Fin.elim0 k
        | succ p => rfl
      _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have htail : ∑ k ∈ range m, f (m + k + 1) = ∑ k ∈ range m, f (k + 1) := by
    rw [← sum_range_reflect (fun k ↦ f (k + 1)) m]
    refine sum_congr rfl fun k hk ↦ ?_
    have hlt := mem_range.mp hk
    have he : ((m + k + 1 : ℕ) : ZMod p) = -((m - 1 - k + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show m + k + 1 + (m - 1 - k + 1) = p by omega]
      simp
    change χ ((m + k + 1 : ℕ) : ZMod p) = χ ((m - 1 - k + 1 : ℕ) : ZMod p)
    rw [he, heven]
  have hsplit : ∑ k ∈ range p, f k = 2 * ∑ k ∈ range m, f (k + 1) := by
    rw [show range p = range (m + m + 1) by rw [← hp], sum_range_succ', sum_range_add]
    rw [htail, two_mul]
    simp only [f, Nat.cast_zero, χ.map_zero, add_zero]
  have hm (n : ℕ) : chordMode 0 n = 1 := by
    simp [chordMode, Polynomial.Chebyshev.T_eval_one]
  rw [chordWeight]
  simp only [hm, mul_one]
  change 2 * (∑ k ∈ range m, f (k + 1)) = 0
  rw [← hsplit, hsum]

/-- For the canonical weights, complete multiplication forces least period `p` and
puts every visible squared distance on the `p`th root grid. -/
theorem chord_prime_period (hp : p.Prime) (hodd : Odd p) (X : Fin p → ℂ)
    (hχ : χ ≠ 1) (heven : ∀ x, χ (-x) = χ x) (hm : Complete (reading X (chordWeight χ))) :
    period (frequencies X (chordWeight χ)) = p ∧
      (∀ ij : Fin p × Fin p, chordWeight χ (pairDistance X ij) ≠ 0 →
        ∃ z : ℂ, z ^ p = 1 ∧ z + z⁻¹ = 2 - (pairDistance X ij : ℂ)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hzero := chordWeight_zero hp.one_lt hodd hχ heven
  let w := chordWeight χ
  let s := frequencies X w
  let c := coefficient X w
  obtain ⟨h₀, h₁, hcard, hc, hreading⟩ := reading_expansion X w hzero
  have hmul : Complete (moment s c) := hreading ▸ hm
  have hfin (z : ℂ) (hz : z ∈ s) := isOfFinOrder h₀ hc hmul hz
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hint (z : ℂ) (hz : z ∈ s) : IsIntegral ℤ ((p : ℂ) ^ 2 * c z) := by
    unfold c coefficient
    rw [mul_sum]
    refine IsIntegral.sum _ fun ij hij ↦ ?_
    have he := pairFrequency_add_inv X ij
    rw [(mem_filter.mp hij).2] at he
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
    exact isIntegral_weight (hfin z hz) he
  have hsat (hfull : s.card = p * (p - 1)) (z : ℂ) (hz : z ∈ s) :
      ‖c z‖ ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
    obtain ⟨ij, he, hcoeff⟩ := coefficient_eq_of_card X w hfull hz
    have hb := norm_weight_le (χ := χ) (he.symm ▸ hfin z hz) (pairFrequency_add_inv X ij)
    have hdiv : 2 * (p / 2) = p - 1 := by
      obtain ⟨m, hm⟩ := hodd
      omega
    have hreal : (2 : ℝ) * (p / 2 : ℕ) = (p : ℝ) - 1 := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) hdiv
      simpa [Nat.cast_sub hp.one_lt.le] using hcast
    rw [show c z = _ from hcoeff, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hreal ▸ hb) (by positivity)
  have hper := period_eq_prime h₀ h₁ hc hmul hp hcard hint hsat
  refine ⟨hper, fun ij hij ↦ ?_⟩
  have hine : ij.1 ≠ ij.2 := fun he ↦ hij (by simp [pairDistance, he, hzero])
  exact ⟨pairFrequency X ij, (periodic_iff h₀ hc p).mp
    ((periodic_iff_period_dvd h₀ hc p).mpr (by rw [hper])) _ (pairFrequency_mem X w _ hine hij),
    pairFrequency_add_inv X ij⟩

end TDCSG.Continuation.MultiplicativeSpectrum
