/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskPowerBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite differences obstruct small exponents

An order-`n` difference kills one summation in each of `n` box filters.
A central plateau survives all the filters, growing by the box length
at each stage. The residual remains bounded independently of this length.
-/

namespace TDCSG.Walls.MaskPower

noncomputable section

/-- The integer taps from `0` to `n` inclusive. -/
@[expose] public def taps (n : ℕ) : Finset ℂ := (Finset.range (n + 1)).image Nat.cast

/-- The order-`n` backward difference weights, evaluated on `taps n`. -/
@[expose] public def weight (n : ℕ) (z : ℂ) : ℂ := (-1) ^ ⌊z.re⌋₊ * n.choose ⌊z.re⌋₊

private theorem weight_nat (n j : ℕ) : weight n j = (-1) ^ j * n.choose j := by
  simp [weight]

/-- The difference mask has exactly `n + 1` nonzero taps, starting with weight one. -/
public theorem taps_spec (n : ℕ) :
    (taps n).card = n + 1 ∧ 0 ∈ taps n ∧ weight n 0 = 1 ∧
      ∀ z ∈ taps n, weight n z ≠ 0 := by
  refine ⟨by rw [taps, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range],
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩, by simp [weight], ?_⟩
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  rw [weight_nat]
  have hp := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr hp.ne')

private theorem difference_succ (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    mask (taps (n + 1)) (weight (n + 1)) f z =
      mask (taps n) (weight n) f z - mask (taps n) (weight n) f (z - 1) := by
  let a (k : ℕ) := weight n k * f (z - k)
  let b (k : ℕ) := weight n k * f (z - 1 - k)
  let d (k : ℕ) := weight (n + 1) k * f (z - k)
  have hs (k : ℕ) : d (k + 1) = a (k + 1) - b k := by
    simp only [a, b, d, weight_nat, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_one,
      pow_succ, show z - ((k : ℂ) + 1) = z - 1 - k by ring]
    ring
  simp only [mask, taps, Finset.sum_image (Nat.cast_injective (R := ℂ)).injOn]
  change ∑ k ∈ Finset.range (n + 1 + 1), d k =
    ∑ k ∈ Finset.range (n + 1), a k - ∑ k ∈ Finset.range (n + 1), b k
  have ha : a (n + 1) = 0 := by simp [a, weight_nat]
  have hd : d 0 = a 0 := by simp [a, d, weight_nat]
  have h := Finset.sum_range_succ' a (n + 1)
  rw [Finset.sum_range_succ, ha, add_zero] at h
  rw [Finset.sum_range_succ', h, hd]
  simp only [hs, Finset.sum_sub_distrib]
  ring

open scoped Classical in
private def boxes (N L : ℕ) : ℕ → ℂ → ℂ
  | 0 => fun z ↦ if ∃ k : ℤ, -(L : ℤ) ≤ k ∧ k ≤ 0 ∧ (k : ℂ) = z then 1 else 0
  | n + 1 => fun z ↦ ∑ j ∈ Finset.range N, boxes N L n (z - j)

private theorem boxes_bound (N L n : ℕ) (z : ℂ) : ‖boxes N L n z‖ ≤ (N : ℝ) ^ n := by
  induction n generalizing z with
  | zero =>
    simp only [boxes]
    split <;> simp
  | succ n ih =>
    rw [boxes]
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ ((N : ℝ) ^ n)
      (fun _ _ ↦ ih _)).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, pow_succ, mul_comm]

private theorem plateau (N L n : ℕ) (k : ℤ) (hk : -(L : ℤ) + ↑(n * N) ≤ k) (hk' : k ≤ 0) :
    boxes N L n k = (N : ℂ) ^ n := by
  induction n generalizing k with
  | zero =>
    simp only [boxes]
    rw [ite_eq_left (show ∃ j : ℤ, -(L : ℤ) ≤ j ∧ j ≤ 0 ∧ (j : ℂ) = k from
      ⟨k, by simpa using hk, hk', rfl⟩), pow_zero]
  | succ n ih =>
    rw [Nat.succ_mul] at hk
    rw [boxes]
    calc
      _ = ∑ _j ∈ Finset.range N, (N : ℂ) ^ n := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simpa only [Int.cast_sub, Int.cast_natCast] using ih (k - j) (by omega) (by omega)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ, mul_comm]

private theorem boxes_support (N L n : ℕ) (z : ℂ) (hz : boxes N L n z ≠ 0) :
    ∃ k : ℤ, -(L : ℤ) ≤ k ∧ k ≤ ↑(n * N) ∧ (k : ℂ) = z := by
  induction n generalizing z with
  | zero =>
    simp only [boxes] at hz
    split at hz
    · simp only [zero_mul, Nat.cast_zero]
      assumption
    · contradiction
  | succ n ih =>
    rw [boxes] at hz
    obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    rw [Finset.mem_range] at hj
    obtain ⟨k, hk, hk', he⟩ := ih _ h
    rw [Nat.succ_mul]
    exact ⟨k + j, by omega, by omega, by push_cast; rw [he, sub_add_cancel]⟩

private theorem boxes_residual (N L n : ℕ) (z : ℂ) :
    ‖mask (taps n) (weight n) (boxes N L n) z‖ ≤ 2 ^ n := by
  induction n generalizing z with
  | zero => simpa [taps, mask, weight] using boxes_bound N L 0 z
  | succ n ih =>
    let h := mask (taps n) (weight n) (boxes N L n)
    have hh (y : ℂ) : mask (taps n) (weight n) (boxes N L (n + 1)) y =
        ∑ j ∈ Finset.range N, h (y - j) := by
      simp only [mask, boxes, h, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [sub_right_comm]
    rw [difference_succ, hh, hh, ← Finset.sum_sub_distrib]
    have he : ∑ j ∈ Finset.range N, (h (z - j) - h (z - 1 - j)) = h z - h (z - N) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, sub_add_eq_sub_sub,
        show ∀ j : ℕ, z - j - 1 = z - 1 - j from fun j ↦ sub_right_comm ..] using
        Finset.sum_range_sub' (fun j ↦ h (z - j)) N
    rw [he, pow_succ, mul_two]
    exact (norm_sub_le ..).trans (add_le_add (ih _) (ih _))

private theorem boxes_mass (n N : ℕ) (hN : 1 ≤ N) :
    let f := boxes N (n * N) n
    (Function.support f).Finite ∧ Summable f ∧
      (∑' z, ‖f z‖) ≤ (2 * n + 1 : ℝ) * N ^ (n + 1) := by
  intro f
  let S := (Finset.Icc (-(n * N : ℕ) : ℤ) (n * N : ℕ)).image (Int.cast : ℤ → ℂ)
  have hs (z) (hz : f z ≠ 0) : z ∈ S := by
    obtain ⟨k, hk, hk', he⟩ := boxes_support N (n * N) n z hz
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk'⟩, he⟩
  have hz (z) (h : z ∉ S) : f z = 0 := by_contra fun h' ↦ h (hs z h')
  refine ⟨S.finite_toSet.subset (fun z h ↦ hs z h), summable_of_ne_finset_zero hz, ?_⟩
  have hcard : S.card ≤ (2 * n + 1) * N := by
    apply Finset.card_image_le.trans
    rw [Int.card_Icc, Nat.add_mul, mul_assoc, one_mul]
    omega
  rw [tsum_eq_sum (s := S) (fun z h ↦ by rw [hz z h, norm_zero])]
  apply (Finset.sum_le_card_nsmul _ _ ((N : ℝ) ^ n) (fun z _ ↦ boxes_bound N (n * N) n z)).trans
  rw [nsmul_eq_mul, pow_succ, mul_comm _ (N : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- A finite difference test with exact peak, uniform pointwise bound and
an absolute mass budget at each length. -/
public theorem box_signal (n N : ℕ) (hN : 1 ≤ N) :
    ∃ f : ℂ → ℂ, (Function.support f).Finite ∧ Summable f ∧
      (∑' z, ‖f z‖) ≤ (2 * n + 1 : ℝ) * N ^ (n + 1) ∧ ‖f 0‖ = (N : ℝ) ^ n ∧
      (∀ z, ‖f z‖ ≤ (N : ℝ) ^ n) ∧
      ∀ z, ‖mask (taps n) (weight n) f z‖ ≤ 2 ^ n := by
  obtain ⟨hs, hf, hm⟩ := boxes_mass n N hN
  refine ⟨_, hs, hf, hm, ?_, boxes_bound _ _ _, boxes_residual _ _ _⟩
  have h₀ : boxes N (n * N) n 0 = (N : ℂ) ^ n := by
    simpa only [Int.cast_zero] using plateau N (n * N) n 0 (by omega) le_rfl
  rw [h₀, norm_pow, Complex.norm_natCast]

/-- The same fixed difference mask of size `n + 1` defeats every natural
exponent at most `n`, even on finite supports with mass at most one. -/
public theorem lower {p n : ℕ} (hp : p ≤ n) {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖mask (taps n) (weight n) c z‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ p := by
  let D := (2 * n + 1 : ℝ)
  have hd : 1 ≤ D := by unfold D; simp
  have hd' : 0 < D := zero_lt_one.trans_le hd
  obtain ⟨N, hN⟩ := exists_nat_gt (K * 2 ^ n * D ^ p)
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hn)
  let M := D * (N : ℝ) ^ (n + 1)
  have hm : 0 < M := by unfold M; positivity
  let f := boxes N (n * N) n
  obtain ⟨hs, hf, hmass⟩ := boxes_mass n N hN'
  refine ⟨fun z ↦ f z / M, 2 ^ n / M, hs.subset ?_, hf.div_const _, ?_, ?_, ?_⟩
  · intro z hz
    exact fun h ↦ hz (by simp only [f, h, zero_div])
  · simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, tsum_div_const]
    exact (div_le_one hm).mpr hmass
  · intro z
    have h : mask (taps n) (weight n) (fun z ↦ f z / M) z =
        mask (taps n) (weight n) f z / M := by
      simp only [mask, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    rw [h, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    exact div_le_div_of_nonneg_right (boxes_residual N (n * N) n z) hm.le
  · have h₀ : f 0 = (N : ℂ) ^ n := by
      simpa only [Int.cast_zero] using plateau N (n * N) n 0 (by omega) le_rfl
    rw [norm_div, h₀, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hm, show (N : ℝ) ^ n / M = 1 / (D * N) by unfold M; rw [pow_succ]; field_simp,
      div_pow, one_pow, ← mul_div_assoc, div_lt_div_iff₀ hm (by positivity), one_mul, mul_pow,
      ← mul_assoc]
    apply (mul_lt_mul_of_pos_right hN (pow_pos hn p)).trans_le
    rw [← pow_succ']
    exact (pow_le_pow_right₀ (by exact_mod_cast hN') (Nat.succ_le_succ hp)).trans
      (le_mul_of_one_le_left (by positivity) hd)

end

end TDCSG.Walls.MaskPower
