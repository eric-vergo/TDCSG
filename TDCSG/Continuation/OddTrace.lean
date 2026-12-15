/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.OddTraceCarry
public import TDCSG.Continuation.HalfCertificate

/-!
# A real half-weight reading for all odd-order characters

A non-cubic value fixes the traces even on the cubic part of the row via
two product tests. An entirely cubic alphabet has integral traces.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.OddTrace

open DigitNorm ThermalCover

variable {m N M : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M}

private theorem conjugate (hm : Odd m) (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) {i : ℕ}
    (h₀ : χ i ≠ 0) (h₃ : χ i ^ 3 ≠ 1) : ψ i = χ i ∨ conj (ψ i) = χ i := by
  obtain ⟨f, hf, ho, hx, hy, hi⟩ := exists_test hm ((hχ i).resolve_left h₀) h₃ (ψ i)
  have he := obs_eq hm hf ho hχ hψ h i
  rw [obs, obs, conj_inv (Digit.mulChar χ _), conj_inv (Digit.mulChar ψ _), hx,
    ho _ (ne_zero_of_eq_one hx), Int.cast_zero, add_zero] at he
  by_cases h' : f (ψ i) = 0
  · rw [h', Int.cast_zero, zero_add] at he
    exact .inr (by rw [conj_inv (Digit.mulChar ψ _), hi (Int.cast_injective he.symm)])
  rw [ho _ h', Int.cast_zero, add_zero] at he
  exact .inl (hy (Int.cast_injective he.symm))

private theorem noncubic {x y : ℂ} (h : y = x ∨ conj y = x) (hx : x ≠ 0) (hx' : x ^ 3 ≠ 1) :
    y ≠ 0 ∧ y ^ 3 ≠ 1 := by
  rcases h with he | he
  · rwa [he, and_iff_right hx]
  rw [← he] at hx hx'
  exact ⟨fun e ↦ hx (by rw [e, map_zero]), fun e ↦ hx' (by rw [← map_pow, e, map_one])⟩

private theorem trace_eq {x y : ℂ} (h : y = x ∨ conj y = x) : tr x = tr y := by
  rcases h with rfl | rfl
  · rfl
  simp [tr, add_comm]

private theorem trace_product {z : ℂ} (hz : Digit z) (hz₀ : z ≠ 0) (x : ℂ) :
    tr z * tr (z * x) = tr (z ^ 2 * x) + tr x := by
  have he : z * conj z = 1 := by rw [conj_inv hz, mul_inv_cancel₀ hz₀]
  simp only [tr, map_mul, map_pow]
  linear_combination (x + conj x) * he

private theorem cubic (hm : Odd m) (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) {g i : ℕ}
    (hg : χ g ≠ 0) (hg₃ : χ g ^ 3 ≠ 1) (hi : χ i ^ 3 = 1) :
    tr (χ i) = tr (ψ i) := by
  have hs : (χ g ^ 2) ^ 3 ≠ 1 := by
    intro he
    have h₁ : (χ g ^ 3) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, he]
    have h₂ : (χ g ^ 3) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (hχ g).resolve_left hg, one_pow]
    apply hg₃
    simpa [(Nat.coprime_two_left.mpr hm).gcd_eq_one] using pow_gcd_eq_one.mpr ⟨h₁, h₂⟩
  have eq (k : ℕ) (hk : (χ g ^ k) ^ 3 ≠ 1) :
      tr (χ g ^ k * χ i) = tr (ψ g ^ k * ψ i) := by
    rw [← map_pow, ← map_mul, ← Nat.cast_pow, ← Nat.cast_mul, ← map_pow, ← map_mul,
      ← Nat.cast_pow, ← Nat.cast_mul]
    apply trace_eq (conjugate hm hχ hψ h ?_ ?_)
    · rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ hg) (ne_zero (by decide : 0 < 3) hi)
    rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, mul_pow, hi, mul_one]
    exact hk
  have eg := conjugate hm hχ hψ h hg hg₃
  have hg' := (noncubic eg hg hg₃).1
  have h₁ := eq 1 (by simpa using hg₃)
  rw [pow_one, pow_one] at h₁
  have ht := trace_product (Digit.mulChar χ _) hg (χ i)
  rw [trace_eq eg, h₁, eq 2 hs, trace_product (Digit.mulChar ψ _) hg'] at ht
  exact (add_left_cancel ht).symm

private theorem traces (hm : Odd m) (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) {g : ℕ}
    (hg : χ g ≠ 0) (hg₃ : χ g ^ 3 ≠ 1) (i : ℕ) : tr (χ i) = tr (ψ i) := by
  by_cases hi : χ i ^ 3 = 1
  · exact cubic hm hχ hψ h hg hg₃ hi
  by_cases hz : χ i = 0
  · by_cases hz' : ψ i = 0
    · rw [hz, hz']
    by_cases hi' : ψ i ^ 3 = 1
    · have eg := conjugate hm hχ hψ h hg hg₃
      have h' := noncubic eg hg hg₃
      exact (cubic hm hψ hχ h.symm h'.1 h'.2 hi').symm
    exact (trace_eq (conjugate hm hψ hχ h.symm hz' hi')).symm
  exact trace_eq (conjugate hm hχ hψ h hz hi)

omit [NeZero N] in
private theorem integral (h : ¬∃ i : ℕ, χ i ≠ 0 ∧ χ i ^ 3 ≠ 1) :
    Alphabet false (fun i : ℕ ↦ χ i) := by
  intro i
  by_cases he : χ i = 0
  · exact .inl he
  have h₃ : χ i ^ 3 = 1 := by by_contra hn; exact h ⟨i, he, hn⟩
  right
  change χ i ^ (3 * 2) = 1
  rw [pow_mul, h₃, one_pow]

/-- At half weight, real readings on any common odd-order alphabet classify
the rows up to one global conjugation. The positive levels can differ. -/
theorem kernel_eq_iff (hm : Odd m) (hχ : Allowed m χ) (hψ : Allowed m ψ) :
    (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  constructor
  · intro h
    by_cases h₁ : ∃ g : ℕ, χ g ≠ 0 ∧ χ g ^ 3 ≠ 1
    · obtain ⟨g, hg, hg₃⟩ := h₁
      have he := traces hm hχ hψ h hg hg₃
      apply orientation (x := fun i ↦ χ i) (y := fun i ↦ ψ i) he
      intro i j
      rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, he]
    by_cases h₂ : ∃ g : ℕ, ψ g ≠ 0 ∧ ψ g ^ 3 ≠ 1
    · obtain ⟨g, hg, hg₃⟩ := h₂
      have eg := conjugate hm hψ hχ h.symm hg hg₃
      exact (h₁ ⟨g, noncubic eg hg hg₃⟩).elim
    exact (Half.kernel_eq_iff (integral h₁) (integral h₂)).mp h
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [← (hasSum_kernel χ hh).tsum_eq, ← (hasSum_kernel ψ hh).tsum_eq]
  rintro (he | he)
  · simp only [he]
  conv_rhs => rw [← Complex.conj_re, Complex.conj_tsum]
  simp only [he, map_mul, map_pow, map_div₀, map_one, map_ofNat]

omit [NeZero N] in
/-- Character order gives the alphabet condition on all natural indices. -/
theorem allowed_of_dvd (hm : 0 < m) (hd : orderOf χ ∣ m) : Allowed m χ := by
  intro i
  by_cases hu : IsUnit (i : ZMod N)
  · right
    rw [← MulChar.pow_apply' χ hm.ne', orderOf_dvd_iff_pow_eq_one.mp hd, MulChar.one_apply hu]
  exact .inl (χ.map_nonunit hu)

/-- The two character orders can be unrelated odd numbers. -/
theorem odd_order_iff (hχ : Odd (orderOf χ)) (hψ : Odd (orderOf ψ)) :
    (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) :=
  kernel_eq_iff (hχ.mul hψ) (allowed_of_dvd (hχ.mul hψ).pos (dvd_mul_right _ _))
    (allowed_of_dvd (hχ.mul hψ).pos (dvd_mul_left _ _))

/-- Series form, with the first term at index one. -/
theorem series_eq_iff (hm : Odd m) (hχ : Allowed m χ) (hψ : Allowed m ψ) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [(hasSum_kernel χ hh).tsum_eq, (hasSum_kernel ψ hh).tsum_eq, kernel_eq_iff hm hχ hψ]

end TDCSG.Continuation.RealThermal.Half.OddTrace
