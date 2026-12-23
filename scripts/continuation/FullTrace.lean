/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation
import Mathlib.NumberTheory.MulChar.Lemmas

open ComplexConjugate TDCSG.Continuation TDCSG.Continuation.ThermalCover
open TDCSG.Continuation.RealThermal TDCSG.Continuation.RealThermal.Half
open TDCSG.Continuation.RealThermal.Half.FullTrace

noncomputable section

private theorem fifth_trace {x : ℂ} (hx : IsPrimitiveRoot x 5) :
    x + conj x + (x ^ 2 + conj (x ^ 2)) = -1 := by
  have hd : DigitNorm.Digit x := .inr ⟨5, by decide, hx.pow_eq_one⟩
  have h₄ : conj x = x ^ 4 := by
    rw [conj_inv hd]
    apply mul_right_cancel₀ (hx.ne_zero (by decide))
    rw [inv_mul_cancel₀ (hx.ne_zero (by decide)), ← pow_succ, hx.pow_eq_one]
  have h₃ : conj (x ^ 2) = x ^ 3 := by
    rw [map_pow, h₄, ← pow_mul, show 4 * 2 = 5 + 3 by decide, pow_add, hx.pow_eq_one, one_mul]
  have hz := geom_sum_mul x 5
  rw [hx.pow_eq_one, sub_self] at hz
  have hs := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hx.ne_one (by decide)))
  rw [h₃, h₄]
  norm_num [Finset.sum_range_succ] at hs
  linear_combination hs

/-- The projected readings of two individual phases can coincide for
every good test, even though the phases have distinct orders. -/
private theorem projected {x : ℂ} (hx : IsPrimitiveRoot x 5) :
    Same 60 x (-(x ^ 2)) := by
  intro f hf
  obtain ⟨ι, s, c, k, hk, he⟩ := hf.expansion
  have h₁ : x ^ 60 = 1 := (hx.pow_eq_one_iff_dvd _).mpr (by decide)
  have h₂ : (-(x ^ 2)) ^ 60 = 1 := by
    rw [(by decide : Even 60).neg_pow, ← pow_mul, mul_comm, pow_mul, h₁, one_pow]
  have h₃ : conj x ^ 60 = 1 := by rw [← map_pow, h₁, map_one]
  have h₄ : conj (-(x ^ 2)) ^ 60 = 1 := by rw [← map_pow, h₂, map_one]
  have h₅ : (f 1 : ℂ) = 0 := by rw [hf.vanish 1 (.inr (one_pow _)), Int.cast_zero]
  rw [OddTrace.obs, OddTrace.obs, ← add_zero ((f x : ℂ) + _), ← h₅,
    he _ (.inr h₁), he _ (.inr h₂), he _ (.inr h₃), he _ (.inr h₄), he 1 (.inr (one_pow _)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  have h := (hk i hi hc).2
  have ho := Nat.coprime_two_right.mp (h.of_dvd_right (by decide : 2 ∣ 60))
  have ht := fifth_trace (hx.pow_of_coprime _ (h.of_dvd_right (by decide : 5 ∣ 60)))
  rw [← map_pow, ← map_pow, ho.neg_pow, map_neg, one_pow, ← pow_mul, mul_comm 2 (k i), pow_mul]
  linear_combination c i * ht

private theorem power_needed {x : ℂ} (hx : IsPrimitiveRoot x 5) :
    Same 60 x (-(x ^ 2)) ∧ ¬Same 60 (x ^ 4) ((-(x ^ 2)) ^ 4) ∧
      ¬ IsIntegral ℤ ((tr x - tr (-(x ^ 2))) / 2) := by
  have s : FullTrace.Split 4 15 := ⟨⟨1, rfl⟩, by decide, by decide, by decide⟩
  have h₁ : x ^ (4 * 15) = 1 := (hx.pow_eq_one_iff_dvd _).mpr (by decide)
  have h₂ : (-(x ^ 2)) ^ 5 = -1 := by
    rw [(by decide : Odd 5).neg_pow, ← pow_mul, mul_comm, pow_mul, hx.pow_eq_one, one_pow]
  have h₃ : (-(x ^ 2)) ^ (4 * 15) = 1 := by
    rw [show 4 * 15 = 5 * 12 by decide, pow_mul, h₂]; norm_num
  have hn : ¬Small x := by
    rintro (he | he)
    · exact hx.ne_zero (by decide) he
    exact (by decide : ¬ 5 ∣ 12) ((hx.pow_eq_one_iff_dvd 12).mp he)
  have h : ¬ (-(x ^ 2) = x ∨ conj (-(x ^ 2)) = x) := by
    rintro (he | he)
    · rw [he, hx.pow_eq_one] at h₂
      norm_num at h₂
    have hh := congrArg (· ^ 5) he
    rw [← map_pow, h₂, map_neg, map_one, hx.pow_eq_one] at hh
    norm_num at hh
  have hp := projected hx
  have he := mt (hp.resolve_iff s h₁ hn (.inr h₃)).mp h
  exact ⟨hp, fun ha ↦ he (.inl ha), fun ha ↦ he (.inr ha)⟩

example : ∃ x : ℂ, IsPrimitiveRoot x 5 ∧ Same 60 x (-(x ^ 2)) ∧
    ¬Same 60 (x ^ 4) ((-(x ^ 2)) ^ 4) ∧ ¬ IsIntegral ℤ ((tr x - tr (-(x ^ 2))) / 2) :=
  let h := Complex.isPrimitiveRoot_exp 5 (by decide)
  ⟨_, h, power_needed h⟩

private def reading {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :=
  (kernel χ (1 / 2)).re

private theorem controls (p m : ℕ) [NeZero p] (hp : p.Prime) (hd : m ∣ p - 1) (hh : 3 < m) :
    ∃ χ : DirichletCharacter ℂ p, orderOf χ = m ∧ χ ≠ χ⁻¹ ∧
      reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := m)
    (by rwa [ZMod.card]) (Complex.isPrimitiveRoot_exp _ (by omega))
  have he (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3) : χ ^ k ≠ 1 := by
    intro h
    have := Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one h)
    omega
  refine ⟨χ, hχ, ?_, ?_, ?_⟩
  · intro h
    apply he 2 (by decide) (by decide)
    rw [sq]
    exact (congrArg (χ * ·) h).trans (mul_inv_cancel _)
  · apply (FullTrace.kernel_eq_iff _ _).mpr
    right
    intro i
    rw [MulChar.inv_apply_eq_inv', ← conj_inv (DigitNorm.Digit.mulChar χ _),
      starRingEnd_self_apply]
  intro h
  rcases (FullTrace.kernel_eq_iff χ (χ ^ 2)).mp h with h | h
  · have ht : χ = χ ^ 2 := MulChar.ext fun u ↦ by
      simpa only [ZMod.natCast_zmod_val] using h (u : ZMod p).val
    apply he 1 (by decide) (by decide)
    rw [pow_one]
    exact mul_left_cancel (by rw [mul_one, ← sq, ← ht] : χ * χ = χ * 1)
  have ht : χ = (χ ^ 2)⁻¹ := by
    apply MulChar.ext
    intro u
    rw [MulChar.inv_apply_eq_inv', ← conj_inv (DigitNorm.Digit.mulChar _ _)]
    simpa only [ZMod.natCast_zmod_val] using h (u : ZMod p).val
  apply he 3 (by decide) (by decide)
  rw [pow_succ, ← mul_inv_cancel (χ ^ 2)]
  exact congrArg (χ ^ 2 * ·) ht

example : ∃ χ : DirichletCharacter ℂ 17, orderOf χ = 16 ∧ χ ≠ χ⁻¹ ∧
    reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) :=
  controls 17 16 (by decide) (by decide) (by decide)

example : ∃ χ : DirichletCharacter ℂ 61, orderOf χ = 60 ∧ χ ≠ χ⁻¹ ∧
    reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) :=
  controls 61 60 (by decide) (by decide) (by decide)

private theorem opposite :
    ∃ χ : DirichletCharacter ℂ 11, orderOf χ = 10 ∧
      χ (-1) ≠ (χ ^ 2) (-1) ∧ reading χ ≠ reading (χ ^ 2) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨χ, hχ, _⟩ := controls 11 10 (by decide) (by decide) (by decide)
  have hs : χ (-1) ≠ (χ ^ 2) (-1) := by
    intro hs
    rw [MulChar.pow_apply' χ (by decide : 2 ≠ 0), ← map_pow, neg_one_sq, map_one] at hs
    have he : χ ^ 5 = 1 := by
      apply MulChar.ext
      intro u
      have ht : ((u : ZMod 11) ^ 5) ^ 2 = 1 := by
        rw [← pow_mul, show 5 * 2 = Nat.totient 11 by decide, ← Units.val_pow_eq_pow_val,
          ZMod.pow_totient, Units.val_one]
      rw [MulChar.pow_apply' χ (by decide : 5 ≠ 0), ← map_pow, MulChar.one_apply_coe]
      rcases sq_eq_one_iff.mp ht with ha | ha
      · rw [ha, map_one]
      rwa [ha]
    have := orderOf_dvd_of_pow_eq_one he
    rw [hχ] at this
    exact (by decide : ¬ 10 ∣ 5) this
  exact ⟨χ, hχ, hs, fun he ↦ hs (FullTrace.sign_eq χ (χ ^ 2) he)⟩

variable {N M : ℕ} [NeZero N] [NeZero M]

example (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) :=
  FullTrace.series_eq_iff χ ψ

example (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) (r : ℚ)
    (hr : 0 < r) (hlt : r < 1) :
    (kernel χ r).re = (kernel ψ r).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) :=
  FullTrace.rational_eq_iff χ ψ hr hlt

#print axioms FullTrace.detected
#print axioms FullTrace.Same.of_power
#print axioms FullTrace.Same.resolve_iff
#print axioms FullTrace.prefixes
#print axioms FullTrace.Carries.vanish
#print axioms FullTrace.mixed_four
#print axioms FullTrace.mixed_small
#print axioms FullTrace.all_traces
#print axioms FullTrace.kernel_eq_iff
#print axioms FullTrace.series_eq_iff
#print axioms FullTrace.rational_eq_iff
#print axioms FullTrace.rational_series_eq_iff
#print axioms FullTrace.sign_eq
#print axioms FullTrace.reading_gap
#print axioms projected
#print axioms power_needed
#print axioms controls
#print axioms opposite
