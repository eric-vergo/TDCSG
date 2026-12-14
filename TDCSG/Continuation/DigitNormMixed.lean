/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.DigitNorm

/-!
# Opposite parities at a binary argument

The binary character comparison supplies a congruence from the reversed block and
a strict norm bound from the original block. These two conditions on four digits
are incompatible. The proof uses signed sums and distances in the complex plane.
-/

@[expose] public section

namespace TDCSG.Continuation.DigitNorm

variable {a b c d u : ℂ}

private theorem half_shift (hu : Digit u) (hc : Digit c) (hd : Digit d)
    (hi : IsIntegral ℤ ((u + c + d) / 2)) : Digit ((u + c - d) / 2) := by
  rw [sub_eq_add_neg]
  apply digit_of_integral_half hu hc hd.neg
  convert hi.sub hd.isIntegral using 1
  ring

private theorem unit_sum (ha : Digit a) (ha₀ : a ≠ 0) (hs : a + b = 1)
    (hc : Digit c) (hd : Digit d) (hi : IsIntegral ℤ ((1 + c + d) / 2))
    (ht : ‖(a - b) * (4 + (a + b)) + 2 * (c - d)‖ < 3) : False := by
  let w := (1 + d - c) / 2
  have hw : Digit w := half_shift Digit.one hd hc (by rwa [add_right_comm])
  rw [hs, show (a - b) * (4 + 1) + 2 * (c - d) = (10 * a - 3) - 4 * w by
    unfold w; linear_combination -5 * hs] at ht
  have h := norm_sub_norm_le (10 * a) 3
  have h' := norm_sub_norm_le (10 * a - 3) (4 * w)
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, ha.norm_eq_one ha₀] at h
  rw [norm_mul, Complex.norm_ofNat] at h'
  linarith [hw.norm_le_one]

open scoped ComplexConjugate

private theorem projection {z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (h : ‖z - a‖ ≤ 1) :
    1 / 2 ≤ (z * conj a).re := by
  have he := Complex.normSq_sub z a
  simp only [Complex.normSq_eq_norm_sq, ha, hz] at he
  nlinarith [norm_nonneg (z - a)]

private theorem unit_difference (ha : Digit a) (hb : Digit b) (ha₀ : a ≠ 0)
    (he : a - b = 1) (hc : Digit c) (hd : Digit d) (hi : IsIntegral ℤ ((a + c + d) / 2))
    (ht : ‖(a - b) * (4 + (a + b)) + 2 * (c - d)‖ < 3) : False := by
  let z := (a + c - d) / 2
  have hz : Digit z := half_shift ha hc hd hi
  have hw : Digit (a - z) := by
    rw [show a - z = (a + d - c) / 2 by unfold z; ring]
    exact half_shift ha hd hc (by rwa [add_right_comm])
  rw [he, show 1 * (4 + (a + b)) + 2 * (c - d) = 3 + 4 * z by
    unfold z; linear_combination -he] at ht
  by_cases hz₀ : z = 0
  · norm_num [hz₀] at ht
  have ha' := ha.norm_eq_one ha₀
  have h₁ := projection ha' (norm_one (α := ℂ)) (by
    rw [norm_sub_rev, show a - 1 = b by linear_combination he]
    exact hb.norm_le_one)
  have h₂ := projection ha' (hz.norm_eq_one hz₀) (by rw [norm_sub_rev]; exact hw.norm_le_one)
  have hl := Complex.re_le_norm ((3 + 4 * z) * conj a)
  rw [norm_mul, Complex.norm_conj, ha', mul_one,
    show (3 + 4 * z) * conj a = 3 * (1 * conj a) + 4 * (z * conj a) by ring] at hl
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hl h₁ h₂
  linarith

private theorem negative_sum (ha : Digit a) (hb : Digit b) (hc : Digit c) (hd : Digit d)
    (hs : a + b = -1) (hi : IsIntegral ℤ (((c + d) + 2 * (a ^ 2 + b ^ 2)) / 4))
    (ht : ‖(a - b) * (4 + (a + b)) + 2 * (c - d)‖ < 3) : False := by
  have h₁ : 1 ≤ ‖a - b‖ := by
    by_cases ha₀ : a = 0
    · rw [ha₀, zero_add] at hs
      simp [ha₀, hs]
    have h := norm_sub_norm_le (2 * a) (a + b)
    rw [show 2 * a - (a + b) = a - b by ring, norm_mul, Complex.norm_ofNat, hs,
      norm_neg, norm_one, ha.norm_eq_one ha₀] at h
    linarith
  have hi' : IsIntegral ℤ ((c - -d) / 2) := by
    rw [show (c - -d) / 2 =
        (((c + d) + 2 * (a ^ 2 + b ^ 2)) / 4 + ((c + d) + 2 * (a ^ 2 + b ^ 2)) / 4) -
        (a ^ 2 + b ^ 2) by ring]
    exact (hi.add hi).sub (((ha.pow 2).isIntegral).add ((hb.pow 2).isIntegral))
  rcases eq_or_neg_of_integral_half hc hd.neg hi' with he | ⟨he, _⟩
  · rw [he, neg_add_cancel, zero_add, show 2 * (a ^ 2 + b ^ 2) / 4 =
        (a - b) / 2 + a ^ 2 by linear_combination (b - a) / 2 * hs] at hi
    have hi'' : IsIntegral ℤ ((a - b) / 2) := by
      simpa using hi.sub ((ha.pow 2).isIntegral)
    rcases eq_or_neg_of_integral_half ha hb hi'' with e | ⟨e, _⟩
    · norm_num [e] at h₁
    · rw [e, neg_add_cancel] at hs
      norm_num at hs
  · rw [neg_neg] at he
    rw [hs, he, sub_self, mul_zero, add_zero, norm_mul, show (4 : ℂ) + -1 = 3 by norm_num,
      Complex.norm_ofNat] at ht
    linarith

/-- The reversed binary congruence forces a sharp lower bound on the forward prefix. -/
theorem mixed_lower_bound (ha : Digit a) (hb : Digit b) (hc : Digit c) (hd : Digit d)
    (hi : IsIntegral ℤ ((1 + (a + b) + 2 * (c + d) + 4 * (a ^ 2 + b ^ 2)) / 8))
    : 3 / 4 ≤ ‖a - b + (c - d) / 2 + (a ^ 2 - b ^ 2) / 4‖ := by
  by_contra! ht
  let u := (1 + (a + b)) / 2
  let X := (a - b) * (4 + (a + b))
  have ht' : ‖X + 2 * (c - d)‖ < 3 := by
    rw [show X + 2 * (c - d) =
        4 * (a - b + (c - d) / 2 + (a ^ 2 - b ^ 2) / 4) by unfold X; ring,
      norm_mul, Complex.norm_ofNat]
    linarith
  rw [show (1 + (a + b) + 2 * (c + d) + 4 * (a ^ 2 + b ^ 2)) / 8 =
    (u + (c + d) + 2 * (a ^ 2 + b ^ 2)) / 4 by unfold u; ring] at hi
  by_cases hs : a + b = -1
  · have hu : u = 0 := by simp [u, hs]
    rw [hu, zero_add] at hi
    exact negative_sum ha hb hc hd hs hi ht'
  have h₂ : IsIntegral ℤ ((u + c + d) / 2) := by
    convert (hi.add hi).sub (((ha.pow 2).isIntegral).add ((hb.pow 2).isIntegral)) using 1
    ring
  have h₁ : IsIntegral ℤ ((1 + a + b) / 2) := by
    convert (h₂.add h₂).sub (hc.isIntegral.add hd.isIntegral) using 1
    unfold u
    ring
  have ht'' : ‖(b - a) * (4 + (b + a)) + 2 * (d - c)‖ < 3 := by
    rw [show (b - a) * (4 + (b + a)) + 2 * (d - c) =
      -(X + 2 * (c - d)) by unfold X; ring, norm_neg]
    exact ht'
  rcases four_signs ha hb h₁ with h | h | h | h
  · exact hs (by linear_combination h)
  · have hb₀ : b ≠ 0 := fun e ↦ hs (by linear_combination h + 2 * e)
    have hu : u = b := by unfold u; linear_combination h / 2
    rw [hu, add_right_comm b c d] at h₂
    exact unit_difference hb ha hb₀ (by linear_combination -h) hd hc h₂ ht''
  · have ha₀ : a ≠ 0 := fun e ↦ hs (by linear_combination h + 2 * e)
    have hu : u = a := by unfold u; linear_combination h / 2
    rw [hu] at h₂
    exact unit_difference ha hb ha₀ (by linear_combination -h) hc hd h₂ ht'
  · have hu : u = 1 := by unfold u; linear_combination -h / 2
    rw [hu] at h₂
    by_cases ha₀ : a = 0
    · have hb₀ : b ≠ 0 := by intro e; norm_num [e, ha₀] at h
      exact unit_sum hb hb₀ (by linear_combination -h) hd hc (by rwa [add_right_comm]) ht''
    exact unit_sum ha ha₀ (by linear_combination -h) hc hd h₂ ht'

/-- Opposite parity would force an integral reversed prefix together with a forward
tail too small to accommodate it. The four entries are the two rows at two and at three. -/
theorem mixed_contradiction (ha : Digit a) (hb : Digit b) (hc : Digit c) (hd : Digit d)
    (hi : IsIntegral ℤ ((1 + (a + b) + 2 * (c + d) + 4 * (a ^ 2 + b ^ 2)) / 8))
    (ht : ‖a - b + (c - d) / 2 + (a ^ 2 - b ^ 2) / 4‖ < 1 / 2) : False := by
  linarith [mixed_lower_bound ha hb hc hd hi]

/-- The sharp bound is attained for the local congruence, without a periodicity assumption. -/
theorem mixed_attained :
    ∃ a b c d : ℂ, Digit a ∧ Digit b ∧ Digit c ∧ Digit d ∧
      IsIntegral ℤ ((1 + (a + b) + 2 * (c + d) + 4 * (a ^ 2 + b ^ 2)) / 8) ∧
      ‖a - b + (c - d) / 2 + (a ^ 2 - b ^ 2) / 4‖ = 3 / 4 := by
  refine ⟨-1, 0, 1, 1, Digit.one.neg, Digit.zero, Digit.one, Digit.one, ?_, ?_⟩
  · convert Digit.one.isIntegral using 1
    ring
  · rw [show (-1 : ℂ) - 0 + (1 - 1) / 2 + ((-1) ^ 2 - 0 ^ 2) / 4 = -(3 / 4) by ring,
      norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]

end TDCSG.Continuation.DigitNorm
