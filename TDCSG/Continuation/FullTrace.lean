/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FullTraceMixed
public import TDCSG.Continuation.ReadingNorm

/-!
# Recovery of unrestricted character rows from one real rational reading

At half weight, equal reflection signs recover each non-small value
up to conjugation. One such value supplies the two products that recover
the remaining traces. Opposite signs force the twelfth-root alphabet.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.FullTrace

open DigitNorm OddTrace ThermalCover

variable {m q b N M : ℕ} {x z : ℂ}

/-- A trace product compares two values with opposite choices of orientation. -/
theorem trace_product (z x : ℂ) : tr z * tr x = tr (z * x) + tr (conj z * x) := by
  simp only [tr, map_mul, starRingEnd_self_apply]
  ring

private theorem trace_ne_zero (hz : Digit z) (hn : ¬ Small z) : tr z ≠ 0 := by
  intro he
  have hz₀ : z ≠ 0 := fun h ↦ hn (.inl h)
  have hi : z * conj z = 1 := by rw [conj_inv hz, mul_inv_cancel₀ hz₀]
  have hs : z ^ 2 = -1 := by unfold tr at he; linear_combination z * he - hi
  apply hn
  right
  rw [show 12 = 2 * 6 by decide, pow_mul, hs]
  norm_num

private theorem large_product (hn : ¬ Small z) (hx : x ^ 12 = 1) : ¬ Small (z * x) := by
  rintro (h | h)
  · exact hn (.inl ((mul_eq_zero.mp h).resolve_right (ne_zero (by decide : 0 < 12) hx)))
  exact hn (.inr (by simpa [mul_pow, hx] using h))

private theorem inverse_power (hm : 0 < m) (hz : z ^ m = 1) : z ^ (m - 1) = conj z := by
  rw [conj_inv (.inr ⟨m, hm, hz⟩ : Digit z)]
  apply mul_right_cancel₀ (ne_zero hm hz)
  rw [← pow_succ, Nat.sub_add_cancel hm, hz, inv_mul_cancel₀ (ne_zero hm hz)]

variable [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}

omit [NeZero N] [NeZero M] in
private theorem outside (s : Split q b) (hχ : Allowed (q * b) χ) (hψ : Allowed (q * b) ψ)
    (he : ∀ i : ℕ, Same (q * b) (χ i) (ψ i)) {i : ℕ} (hi : ¬ Small (χ i)) :
    tr (χ i) = tr (ψ i) := by
  have hp := he (i ^ q)
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow] at hp
  have ht := (he i).of_power s ((hχ i).resolve_left (fun h ↦ hi (.inl h))) hi (hψ i) hp
  rcases ht with h | h
  · rw [h]
  rw [← h]
  simp [tr, add_comm]

omit [NeZero N] [NeZero M] in
private theorem inside (s : Split q b) (hχ : Allowed (q * b) χ) (hψ : Allowed (q * b) ψ)
    (he : ∀ i : ℕ, Same (q * b) (χ i) (ψ i)) {g i : ℕ} (hg : ¬ Small (χ g))
    (hi : χ i ^ 12 = 1) : tr (χ i) = tr (ψ i) := by
  have hm := Nat.mul_pos s.pos s.odd.pos
  have hu := (hχ g).resolve_left (fun h ↦ hg (.inl h))
  have hv := (hψ g).resolve_left (fun h ↦ (he g).not_small s hu hg (.inl h))
  have eq (k : ℕ) (hk : ¬ Small (χ k)) : tr (χ k * χ i) = tr (ψ k * ψ i) := by
    rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul]
    apply outside s hχ hψ he
    rw [Nat.cast_mul, map_mul]
    exact large_product hk hi
  have h₁ := eq g hg
  have h₂ := eq (g ^ (q * b - 1)) (by
    rw [Nat.cast_pow, map_pow, inverse_power hm hu]
    exact fun h ↦ hg (by simpa using h.conj))
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, inverse_power hm hu, inverse_power hm hv] at h₂
  apply mul_left_cancel₀ (trace_ne_zero (.inr ⟨_, hm, hu⟩) hg)
  conv_rhs => rw [outside s hχ hψ he hg]
  rw [trace_product, trace_product, h₁, h₂]

omit [NeZero N] [NeZero M] in
/-- The presence of one value outside the small alphabet recovers every
trace from the two product indices, including at a zero competitor. -/
theorem all_traces (s : Split q b) (hχ : Allowed (q * b) χ) (hψ : Allowed (q * b) ψ)
    (he : ∀ i : ℕ, Same (q * b) (χ i) (ψ i)) {g : ℕ} (hg : ¬ Small (χ g))
    (i : ℕ) : tr (χ i) = tr (ψ i) := by
  by_cases hi : Small (χ i)
  · have hv := (he g).not_small s ((hχ g).resolve_left (fun h ↦ hg (.inl h))) hg
    rcases hi with hi | hi
    · by_cases ht : Small (ψ i)
      · rcases ht with ht | ht
        · rw [hi, ht]
        exact (inside s hψ hχ (fun j ↦ (he j).symm) hv ht).symm
      exact (outside s hψ hχ (fun j ↦ (he j).symm) ht).symm
    exact inside s hχ hψ he hg hi
  exact outside s hχ hψ he hi

omit [NeZero N] [NeZero M] in
/-- Choose a common exponent with two-primary part divisible by four
and odd part divisible by three, independently of the levels. -/
theorem exists_split (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    ∃ q b, Split q b ∧ Allowed (q * b) χ ∧ Allowed (q * b) ψ := by
  obtain ⟨a, d, hd, he⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.mul_pos χ.orderOf_pos ψ.orderOf_pos).ne'
  have hs : Split (2 ^ (a + 2)) (3 * d) :=
    ⟨⟨a + 1, rfl⟩, by rw [pow_add]; exact dvd_mul_left _ _, (by decide : Odd 3).mul hd,
      dvd_mul_right _ _⟩
  have ht : orderOf χ * orderOf ψ ∣ 2 ^ (a + 2) * (3 * d) := by
    rw [he, pow_add]
    exact ⟨12, by ring⟩
  have hm := Nat.mul_pos hs.pos hs.odd.pos
  exact ⟨_, _, hs, allowed_of_dvd hm (dvd_trans (dvd_mul_right _ _) ht),
    allowed_of_dvd hm (dvd_trans (dvd_mul_left _ _) ht)⟩

private theorem recover (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) :
    (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  obtain ⟨q, b, s, hχ, hψ⟩ := exists_split χ ψ
  by_cases hs : χ (-1) = ψ (-1)
  · have he := same_sign (Nat.mul_pos s.pos s.odd.pos) s.even hχ hψ h hs
    by_cases ha : ∀ i : ℕ, Small (χ i)
    · have hb (i : ℕ) : Small (ψ i) := by
        by_contra hn
        exact (he i).symm.not_small s ((hψ i).resolve_left (fun h ↦ hn (.inl h))) hn (ha i)
      exact (Twelfth.kernel_eq_iff (χ := χ) (ψ := ψ) ha hb).mp h
    push Not at ha
    obtain ⟨g, hg⟩ := ha
    have ht := all_traces s hχ hψ he hg
    apply orientation (x := fun i ↦ χ i) (y := fun i ↦ ψ i) ht
    intro i j
    rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, ht]
  have ht := mixed_small s hχ hψ h hs
  exact (Twelfth.kernel_eq_iff (χ := χ) (ψ := ψ) (fun i ↦ (ht i).1) (fun i ↦ (ht i).2)).mp h

/-- A single real half-weight reading determines the row up to global
conjugation, for all characters at arbitrary positive levels. -/
theorem kernel_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  refine ⟨recover χ ψ, ?_⟩
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [← (hasSum_kernel χ hh).tsum_eq, ← (hasSum_kernel ψ hh).tsum_eq]
  rintro (he | he)
  · simp only [he]
  conv_rhs => rw [← Complex.conj_re, Complex.conj_tsum]
  simp only [he, map_mul, map_pow, map_div₀, map_one, map_ofNat]

/-- Series form with the first term at index one. -/
theorem series_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [(hasSum_kernel χ hh).tsum_eq, (hasSum_kernel ψ hh).tsum_eq, kernel_eq_iff]

/-- Real recovery at every rational argument strictly between zero and one. -/
theorem rational_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {r : ℚ} (hr : 0 < r) (hlt : r < 1) :
    (kernel χ r).re = (kernel ψ r).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  by_cases hm : r = 1 / 2
  · rw [hm]
    simpa using kernel_eq_iff χ ψ
  exact Twelfth.rational_eq_iff hr hlt (fun he ↦ (hm he).elim)

/-- The geometric series identifies the same rows at every rational
argument strictly between zero and one. -/
theorem rational_series_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    {r : ℚ} (hr : 0 < r) (hlt : r < 1) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (r : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (r : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hh : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_ratCast, abs_of_pos (Rat.cast_pos.mpr hr)]
    exact_mod_cast hlt
  rw [(hasSum_kernel χ hh).tsum_eq, (hasSum_kernel ψ hh).tsum_eq, rational_eq_iff χ ψ hr hlt]

/-- Opposite signs cannot give equal real readings. -/
theorem sign_eq (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) : χ (-1) = ψ (-1) := by
  have hp : 1 ≤ N * M := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
  have aux {d : ℕ} (hd : d ∣ N * M) : (↑(N * M - 1 : ℕ) : ZMod d) = -1 := by
    rw [Nat.cast_sub hp, (ZMod.natCast_eq_zero_iff _ _).mpr hd, Nat.cast_one, zero_sub]
  have hu : conj (ψ (-1)) = ψ (-1) := by
    rw [← Twelfth.cast_sign, map_intCast]
  rcases (kernel_eq_iff χ ψ).mp h with he | he
  · simpa only [aux (dvd_mul_right N M), aux (dvd_mul_left M N)] using he (N * M - 1)
  simpa only [aux (dvd_mul_right N M), aux (dvd_mul_left M N), hu] using he (N * M - 1)

/-- The actual-degree norm gap now separates any two inequivalent rows. -/
theorem reading_gap (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (h₁ : ¬∀ i : ℕ, χ i = ψ i) (h₂ : ¬∀ i : ℕ, χ i = conj (ψ i)) :
    let r := (kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re
    1 / (Nat.lcm (2 ^ N - 1) (2 ^ M - 1) : ℝ) ^ (minpoly ℚ (r : ℂ)).natDegree ≤ |r| :=
  ReadingNorm.reading_gap_minpoly χ ψ (fun he ↦ (kernel_eq_iff χ ψ |>.mp he).elim h₁ h₂)

end TDCSG.Continuation.RealThermal.Half.FullTrace
