/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalFour

/-!
# Base four on the odd indices

The cube at 27 tests support at three. This avoids testing arbitrary primes.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {n : ℕ} {x y c e : ℕ → ℂ}

private theorem cube {z : ℂ} (hz : Digit z) (ht : tr z = -1) : tr (z ^ 3) = 2 := by
  have h₀ : z ≠ 0 := by intro he; norm_num [he] at ht
  have hi : z * conj z = 1 := by rw [conj_inv hz, mul_inv_cancel₀ h₀]
  rw [tr] at ht
  rw [tr, map_pow]
  linear_combination ((z + conj z) ^ 2 - (z + conj z) - 2) * ht - 3 * (z + conj z) * hi

private theorem of_trace_sign {z u : ℂ} (hz : Digit z) (hu : u ^ 2 = 1)
    (ht : tr z = 2 * u) : z = u := by
  have h₀ : z ≠ 0 := by
    intro he
    rw [he, tr_zero] at ht
    have h' : u = 0 := by linear_combination -ht / 2
    norm_num [h'] at hu
  have hi : z * conj z = 1 := by rw [conj_inv hz, mul_inv_cancel₀ h₀]
  rw [tr] at ht
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination z * ht - hi + hu

namespace Mixed

variable (h : Mixed x y c e 1 4 n)
include h

private theorem odd_initial (hn : 14 ≤ n) (hx : x 4 = x 1 ^ 2) (hy : y 4 = y 1 ^ 2) :
    c 3 = 0 ∧ total x y 1 = -1 := by
  have hc : c 5 ≠ 0 := by
    intro he
    have hd := h.fwd 4 (by omega)
    rw [diff, hx, hy, he, sub_zero] at hd
    exact h.second_sq (by omega) (h.forward.trit h.bounds 4 (by omega)) hd
  have h₃ : c 3 = 0 := by
    by_contra hz
    exact hc (h.skip 3 (by omega) hz)
  exact ⟨h₃, by rw [h.rev 1 (by omega), (h.bits 2 (by omega)).mp h₃,
    mul_zero, zero_sub, show e 1 = 1 by
      have ht := h.rev 0 (by omega)
      rw [total, h.first, h.second, tr_one, h.start] at ht
      linear_combination -ht / 4]⟩

private theorem odd_nine (hn : 14 ≤ n) (hs : total x y 1 = -1)
    (hx : x 4 = x 1 ^ 2) (hy : y 4 = y 1 ^ 2)
    (hx' : x 13 = x 1 ^ 3) (hy' : y 13 = y 1 ^ 3) : total x y 4 = -3 := by
  rw [total] at hs
  have hn' := h.not_two 13 hn
  rw [diff, hx', hy'] at hn'
  have hu : x 1 ≠ 0 := by
    intro he
    rw [he, tr_zero, zero_add] at hs
    norm_num [he, cube (h.right 1) hs] at hn'
  have hv : y 1 ≠ 0 := by
    intro he
    rw [he, tr_zero, add_zero] at hs
    norm_num [he, cube (h.left 1) hs] at hn'
  have hd : (tr (x 1) - tr (y 1)) ^ 2 = 1 := by
    change diff x y 1 ^ 2 = 1
    rcases (h.second_entry (by omega)).2.1 with he | he <;> norm_num [he]
  rw [total, hx, hy, tr_sq (h.left 1) hu, tr_sq (h.right 1) hv]
  linear_combination hd / 2 + (tr (x 1) + tr (y 1) - 1) * hs / 2

private theorem odd_fifteen (hn : 14 ≤ n) (hc : c 3 = 0) (hs : total x y 1 = -1)
    (hx : x 7 = x 1 * x 2) (hy : y 7 = y 1 * y 2) : ‖diff x y 7‖ = 1 := by
  have ht : c 2 ^ 2 = 1 := by
    rcases (h.forward.trit h.bounds 2 (by omega)).resolve_left
      (h.second_entry (by omega)).1 with he | he <;> norm_num [he]
  have hd := h.fwd 2 (by omega)
  rw [hc, sub_zero] at hd
  have hh : ‖diff x y 2‖ + ‖total x y 2‖ ≤ 4 := diamond (h.left 2) (h.right 2)
  rw [hd, norm_mul, Complex.norm_ofNat, Complex.norm_eq_one_of_pow_eq_one ht (by decide)] at hh
  have hz : total x y 2 = 0 := norm_le_zero_iff.mp (by linarith)
  rw [diff] at hd
  rw [total] at hz hs
  have hu := of_trace_sign (h.left 2) ht (by linear_combination hd / 2 + hz / 2)
  have hv := of_trace_sign (h.right 2) (show (-c 2) ^ 2 = 1 by rwa [neg_sq])
    (by linear_combination -hd / 2 + hz / 2)
  rw [diff, hx, hy, hu, hv, mul_comm _ (c 2), mul_comm _ (-c 2),
    tr_sign ht, tr_sign (show (-c 2) ^ 2 = 1 by rwa [neg_sq]), neg_mul, sub_neg_eq_add,
    ← mul_add, hs, mul_neg_one, norm_neg, Complex.norm_eq_one_of_pow_eq_one ht (by decide)]

/-- On the odd indices, the square, cube and one product suffice for a contradiction. -/
theorem odd_quarter (hn : 14 ≤ n) (hx : x 4 = x 1 ^ 2) (hy : y 4 = y 1 ^ 2)
    (hx' : x 13 = x 1 ^ 3) (hy' : y 13 = y 1 ^ 3)
    (hp : x 7 = x 1 * x 2) (hq : y 7 = y 1 * y 2) : False := by
  obtain ⟨hc, hs⟩ := h.odd_initial hn hx hy
  have h₉ := h.odd_nine hn hs hx hy hx' hy'
  have h₆ : c 6 ≠ 0 := by
    intro hz
    rw [h.rev 4 (by omega), (h.bits 5 (by omega)).mp hz, mul_zero] at h₉
    rcases h.reverse_trit 4 (by omega) with he | he | he <;> norm_num [he] at h₉
  have h₈ := h.skip 6 (by omega) h₆
  have hm := h.odd_fifteen hn hc hs hp hq
  rw [h.fwd 7 (by omega), h₈, sub_zero] at hm
  rcases h.forward.trit h.bounds 7 (by omega) with he | he | he <;> norm_num [he] at hm

end Mixed

end

end TDCSG.Continuation.RealThermal
