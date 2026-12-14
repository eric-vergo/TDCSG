/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PulsePrime
public import TDCSG.Physics.BlindSpectrum

/-!
# Translated pulse determinants as mass detectors

The calibrated shifts of the determinant recover every prime-order
probability law. One shift can miss a full-spectrum ambiguity at five.
-/

@[expose] public section

open Finset

namespace TDCSG.Physics.Pulse

noncomputable section

variable {p : ℕ} [Fact p.Prime] {s : ZMod p → Prop}

/-- Mean response to the determinant translated by a known additive offset. -/
def response {p : ℕ} [NeZero p] (s : ZMod p → Prop) (w : ZMod p → ℝ) (a : ZMod p) : ℝ :=
  ∑ j, (table s (a + j)).det * w j

private lemma correlation (hp : 2 < p) (c : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x + c) * quadraticChar (ZMod p) x =
      (if c = 0 then (p : ℤ) else 0) - 1 := by
  let D := quadraticChar (ZMod p)
  by_cases hc : c = 0
  · have he (x : ZMod p) : D (x + c) * D x = 1 - (if x = 0 then 1 else 0) := by
      by_cases hx : x = 0
      · simp [D, hx, hc]
      simpa [hc, hx, sq, D] using quadraticChar_sq_one hx
    simp only [show quadraticChar (ZMod p) = D from rfl, he, sum_sub_distrib]
    simp [hc, ZMod.card]
  let e := (Equiv.divLeft₀ c hc).trans (Equiv.addLeft 1)
  have he (x : ZMod p) : D (x + c) * D x = D (e x) - (if x = 0 then 1 else 0) := by
    change _ = D (1 + c / x) - _
    by_cases hx : x = 0
    · simp [D, hx]
    have heq : x + c = (1 + c / x) * x := by field_simp
    rw [heq, map_mul, mul_assoc, ← sq, quadraticChar_sq_one hx, mul_one,
      ite_eq_right hx, sub_zero]
  have hz : ∑ x, D x = 0 :=
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  simp [show quadraticChar (ZMod p) = D from rfl, he, sum_sub_distrib, e.sum_comp, hz, hc]

/-- The Gram matrix of the additive translates has constant off-diagonal entry minus one. -/
theorem Single.gram (h : Single s) (hp : 2 < p) (i j : ZMod p) :
    ∑ a : ZMod p, (table s (a + i)).det * (table s (a + j)).det =
      (if i = j then (p : ℤ) else 0) - 1 := by
  have hc := correlation hp (i - j)
  rw [← Equiv.sum_comp (Equiv.addRight j)
    (fun x ↦ quadraticChar (ZMod p) (x + (i - j)) * quadraticChar (ZMod p) x)] at hc
  simpa [h.quadratic hp, sub_eq_zero,
    show ∀ x : ZMod p, x + j + (i - j) = x + i by intro x; abel] using hc

/-- The complete translated detector and total mass recover each weight. -/
theorem Single.inverse (h : Single s) (hp : 2 < p) (w : ZMod p → ℝ) (i : ZMod p) :
    (∑ a, (table s (a + i)).det * response s w a) = p * w i - ∑ j, w j := by
  simp only [response, mul_sum, ← mul_assoc]
  rw [sum_comm]
  have he (j : ZMod p) : (∑ a, ((table s (a + i)).det : ℝ) * (table s (a + j)).det) =
      (if i = j then (p : ℝ) else 0) - 1 := by
    exact_mod_cast h.gram hp i j
  simp_rw [← sum_mul, he, sub_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib]
  simp

open BlindSpectrum
private lemma pair (j : ZMod 5) : BlindSpectrum.p j + BlindSpectrum.p (-j) = 2 / 5 := by
  let w := fun x ↦ (BlindSpectrum.p x : ℂ)
  have hb (k : ZMod 5) : band k + band (-k) = if k = 0 then 2 else 0 := by
    by_cases hk : k = 0
    · simp [band, hk]; norm_num
    have hv := (by decide : ∀ x : ZMod 5, x ≠ 0 → (-x).val + x.val = 5) k hk
    have hneg : (-1 : ℂ) ^ (-k).val = -(-1 : ℂ) ^ k.val := by
      apply mul_right_cancel₀ (pow_ne_zero k.val (by norm_num : (-1 : ℂ) ≠ 0))
      rw [← pow_add, hv, neg_mul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    simp [band, hk, hneg]
  have hd : ZMod.dft (w + (fun x ↦ w (-x))) = fun k ↦ if k = 0 then 2 else 0 := by
    rw [map_add, ZMod.dft_comp_neg, show ZMod.dft w = band from dft_p]
    exact funext hb
  have hv := congrFun (ZMod.dft.symm_apply_apply (w + (fun x ↦ w (-x)))) j
  rw [hd, ZMod.invDFT_apply] at hv
  simp only [Nat.cast_ofNat, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, zero_mul, AddChar.map_zero_eq_one, one_mul, Pi.add_apply, w] at hv
  apply Complex.ofReal_injective
  push_cast
  rw [← hv]
  norm_num

/-- Without the additive offset, the determinant misses both laws at the same zero. -/
theorem Single.blind {t : ZMod 5 → Prop} (h : Single t) :
    response t BlindSpectrum.p 0 = 0 ∧ response t q 0 = 0 := by
  have hn : ∀ j : ZMod 5, double.symm (-j) = -double.symm j := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hm : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two hc (by norm_num), ZMod.card]
    norm_num
  have he (i : ZMod 5) : quadraticChar (ZMod 5) (-i) = quadraticChar (ZMod 5) i := by
    rw [← neg_one_mul i, map_mul, hm, one_mul]
  have hz (w : ZMod 5 → ℝ) (hw : ∀ i, w i + w (-i) = 2 / 5) : response t w 0 = 0 := by
    let f (j : ZMod 5) := (quadraticChar (ZMod 5) j : ℝ) * w j
    have hf : ∑ j, f j = 0 := by
      have h₁ : ∑ j, f (-j) = ∑ j, f j := Equiv.sum_comp (Equiv.neg _) f
      have h₂ : ∑ j, (f j + f (-j)) = 0 := by
        simp_rw [f, he, ← mul_add, hw, ← sum_mul, ← Int.cast_sum, quadraticChar_sum_zero hc]
        simp
      rw [sum_add_distrib, h₁] at h₂
      linarith
    simpa [response, h.quadratic (by decide), f] using hf
  exact ⟨hz _ pair, hz _ fun i ↦ by rw [q, q, hn]; exact pair _⟩

/-- A spectral collision at five is visible to at least one translated detector. -/
theorem Single.separates {t : ZMod 5 → Prop} (h : Single t) :
    (∀ d, (weightedFourierGram BlindSpectrum.p d).charpoly =
      (weightedFourierGram q d).charpoly) ∧
    ∃ a, response t BlindSpectrum.p a ≠ response t q a := by
  have hneq : double.symm 1 ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨charpoly_eq, ?_⟩
  by_contra! hf
  have he := h.inverse (by decide) BlindSpectrum.p 1
  simp_rw [hf] at he
  rw [h.inverse (by decide), sum_p, five.2.2.2.1, sub_left_inj] at he
  have he' : q 1 = BlindSpectrum.p 1 := mul_left_cancel₀ (by norm_num) he
  exact hneq (p_injective he')

end

end TDCSG.Physics.Pulse
