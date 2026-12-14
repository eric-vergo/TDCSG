/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalRows

/-!
# The numerator three at denominator four

For opposite parities, index two forces a difference of three up to sign.
Its square at index four makes the intervening carry divisible by three.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {a n : ℕ} {x y c e : ℕ → ℂ}

/-- One half is too small to be a nonzero algebraic integer. -/
theorem no_half (h : IsIntegral ℤ (1 / 2 : ℂ)) : False := by
  have he := small h (by intro σ; norm_num [map_ofNat])
  norm_num at he

/-- The reversed first step forces a nonzero second forward carry. -/
theorem Mixed.initial (h : Mixed x y c e a 4 n) (hn : 2 ≤ n) (ha : a = 1 ∨ a = 3) :
    diff x y 1 = -(a * c 2) ∧ total x y 1 = 4 * e 2 - a ∧ c 2 ≠ 0 := by
  have hc := h.forward.step 0 (by omega)
  have he := h.backward 0 (by omega)
  rw [diff, h.first, h.second, sub_self, h.forward.start, mul_zero, zero_sub] at hc
  rw [total, h.first, h.second, tr_one, h.start, mul_zero, sub_zero] at he
  have hc' : c 1 = 0 := by
    rcases ha with rfl | rfl <;> norm_num at hc <;> exact hc
  have he' : e 1 = 1 := by push_cast at he; linear_combination -he / 4
  have h₁ := h.forward.step 1 hn
  have h₂ := h.backward 1 hn
  rw [hc', mul_zero, zero_sub] at h₁
  rw [he', mul_one] at h₂
  push_cast at h₂
  refine ⟨h₁, h₂, fun hz ↦ ?_⟩
  have ht := tr_integral (h.left 1)
  have hi : IsIntegral ℤ (2 * e 2) := by
    rw [two_mul]; exact (h.integral 2 hn).add (h.integral 2 hn)
  rw [diff, hz, mul_zero, neg_zero] at h₁
  rw [total] at h₂
  apply no_half
  rcases ha with rfl | rfl <;> push_cast at h₂
  · convert hi.sub ht using 1
    linear_combination h₁ / 2 + h₂ / 2
  · convert (hi.sub ht).sub isIntegral_one using 1
    linear_combination h₁ / 2 + h₂ / 2

private theorem three_second (h : Mixed x y c e 3 4 n) (hn : 4 ≤ n) :
    c 2 ^ 2 = 1 ∧ diff x y 1 = -(3 * c 2) ∧ total x y 1 = 1 ∧ e 2 = 1 := by
  obtain ⟨hd, hs, hc⟩ := h.initial (by omega) (by decide)
  push_cast at hd hs
  have hi := h.forward.integral h.bounds (by decide) 2 (by omega)
  have ht := trit hi (fun σ ↦ h.forward.real h.bounds (by decide) σ 2 (by omega))
    fun σ ↦ by
      have hh := h.bounds.norm σ 1
      rw [hd, map_neg, map_mul, map_ofNat, norm_neg, norm_mul, Complex.norm_ofNat] at hh
      linarith
  have he : c 2 ^ 2 = 1 := by
    rcases ht.resolve_left hc with he | he <;> rw [he] <;> norm_num
  have hz : e 2 - 1 = 0 := by
    apply small ((h.integral 2 (by omega)).sub isIntegral_one)
    intro σ
    have hd' : ‖σ (diff x y 1)‖ = 3 := by
      have hn' := Complex.norm_eq_one_of_pow_eq_one
        (show (σ (c 2)) ^ 2 = 1 by rw [← map_pow, he, map_one]) (by decide)
      rw [hd, map_neg, map_mul, map_ofNat, norm_neg, norm_mul, hn', mul_one, Complex.norm_ofNat]
    have hm : ‖σ (diff x y 1)‖ + ‖σ (total x y 1)‖ ≤ 4 := by
      rw [diff, total, map_sub, map_add, tr_map σ (h.left 1), tr_map σ (h.right 1)]
      exact diamond (digit_map σ (h.left 1)) (digit_map σ (h.right 1))
    have hh : 4 * ‖σ (e 2 - 1)‖ ≤ ‖σ (total x y 1)‖ + 1 := by
      rw [← Complex.norm_ofNat (n := 4), ← norm_mul,
        show (4 : ℂ) * σ (e 2 - 1) = σ (total x y 1) - 1 by
          rw [hs]; simp only [map_sub, map_mul, map_ofNat, map_one]; ring]
      simpa using norm_sub_le (σ (total x y 1)) 1
    linarith
  rw [sub_eq_zero.mp hz] at hs
  exact ⟨he, hd, by linear_combination hs, sub_eq_zero.mp hz⟩

private theorem three_square {u v : ℂ} (hu : Digit u) (hv : Digit v)
    (hd : (tr u - tr v) ^ 2 = 9) (hs : tr u + tr v = 1) :
    tr (u ^ 2) - tr (v ^ 2) = tr u - tr v := by
  have hu' : u ≠ 0 := by
    intro hz
    rw [hz, tr_zero, zero_add] at hs
    norm_num [hz, hs] at hd
  have hv' : v ≠ 0 := by
    intro hz
    rw [hz, tr_zero, add_zero] at hs
    norm_num [hz, hs] at hd
  rw [tr_sq hu hu', tr_sq hv hv']
  linear_combination (tr u - tr v) * hs

/-- Three quarters is impossible with opposite reflection signs. Only the square
at four, the first values and the digit bounds enter. -/
theorem three_fourths (h : Mixed x y c e 3 4 n) (hn : 4 ≤ n)
    (hx : x 3 = x 1 ^ 2) (hy : y 3 = y 1 ^ 2) : False := by
  obtain ⟨hc, hd, hs, he⟩ := three_second h hn
  have h₄ : diff x y 3 = diff x y 1 := by
    rw [diff, hx, hy]
    apply three_square (h.left 1) (h.right 1) _ hs
    change diff x y 1 ^ 2 = 9
    rw [hd, neg_sq, mul_pow, hc]; norm_num
  have hi := h.forward.integral h.bounds (by decide)
  have h₃ := h.forward.step 2 (by omega)
  have h₅ := h.forward.step 3 hn
  push_cast at h₃ h₅
  have hz : c 3 = 0 := by
    have hj : IsIntegral ℤ (c 3 / 3) := by
      rw [h₄, hd] at h₅
      rw [show c 3 / 3 = c 4 - c 2 - c 3 by linear_combination -h₅ / 3]
      exact ((hi 4 hn).sub (hi 2 (by omega))).sub (hi 3 (by omega))
    have hm := small hj fun σ ↦ by
      have ht := h.bounds.norm σ 2
      have hc' := Complex.norm_eq_one_of_pow_eq_one
        (show (σ (c 2)) ^ 2 = 1 by rw [← map_pow, hc, map_one]) (by decide)
      rw [show c 3 / 3 = (4 * c 2 - diff x y 2) / 9 by linear_combination h₃ / 9,
        map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, norm_div, Complex.norm_ofNat]
      have hu := norm_sub_le (4 * σ (c 2)) (σ (diff x y 2))
      rw [norm_mul, Complex.norm_ofNat, hc'] at hu
      linarith
    simpa using hm
  have hn' := diamond (h.left 2) (h.right 2)
  change ‖diff x y 2‖ + ‖total x y 2‖ ≤ 4 at hn'
  rw [h₃, hz, mul_zero, sub_zero, norm_mul, Complex.norm_ofNat,
    Complex.norm_eq_one_of_pow_eq_one hc (by decide)] at hn'
  have ht : total x y 2 = 0 := norm_le_zero_iff.mp (by linarith)
  rw [h.backward 2 (by omega), he] at ht
  push_cast at ht
  have hf : e 3 = 3 / 4 := by linear_combination ht / 4
  have hw := small (h.integral 3 (by omega)) (by intro σ; rw [hf]; norm_num [map_ofNat])
  norm_num [hw] at hf

end

end TDCSG.Continuation.RealThermal
