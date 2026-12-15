/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.OddTrace

/-!
# Primitive tests outside the twelfth roots

Split an order into its two-primary and odd parts. On the first part use
a pair of opposite points. Orientation can come from either component.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half.FullTrace

open DigitNorm OddTrace

noncomputable section

variable {q b m : ℕ} {x y z : ℂ} {f g : ℂ → ℤ}

/-- A factorization of an exponent divisible by twelve. -/
structure Split (q b : ℕ) : Prop where
  two : ∃ a : ℕ, q = 2 ^ (a + 1)
  four : 4 ∣ q
  odd : Odd b
  three : 3 ∣ b

theorem Split.pos (s : Split q b) : 0 < q := by
  obtain ⟨a, rfl⟩ := s.two
  positivity

theorem Split.coprime (s : Split q b) : q.Coprime b := by
  obtain ⟨a, rfl⟩ := s.two
  exact (Nat.coprime_two_left.mpr s.odd).pow_left _

/-- Digits handled by the twelfth-root theorem. -/
def Small (z : ℂ) : Prop := z = 0 ∨ z ^ 12 = 1

theorem Small.mul (hx : Small x) (hy : Small y) : Small (x * y) := by
  rcases hx with rfl | hx
  · exact .inl (zero_mul _)
  rcases hy with rfl | hy
  · exact .inl (mul_zero _)
  exact .inr (by rw [mul_pow, hx, hy, one_mul])

theorem Small.conj (hx : Small x) : Small (conj x) := by
  rcases hx with rfl | hx
  · exact .inl (map_zero _)
  exact .inr (by rw [← map_pow, hx, map_one])

/-- A signed test whose support avoids both its inverse and the small digits. -/
structure Good (m : ℕ) (f : ℂ → ℤ) : Prop extends Test m f where
  oriented : Oriented f
  vanish : ∀ z, Small z → f z = 0

/-- Agreement of all admissible symmetrized tests at a pair of digits. -/
def Same (m : ℕ) (x y : ℂ) : Prop := ∀ f, Good m f → obs f x = obs f y

theorem Same.symm (h : Same m x y) : Same m y x :=
  fun f hf ↦ (h f hf).symm

theorem Same.conj_right (h : Same m x y) : Same m x (conj y) :=
  fun f hf ↦ by rw [h f hf]; simp [obs, add_comm]

theorem Good.obs_zero (hf : Good m f) (hz : Small z) : obs f z = 0 := by
  simp [obs, hf.vanish z hz, hf.vanish _ hz.conj]

theorem Good.obs_one (hf : Good m f) (hz : Digit z) (he : f z = 1) : obs f z = 1 := by
  rw [obs, conj_inv hz, hf.oriented _ (ne_zero_of_eq_one he)]
  simp [he]

theorem Good.eq_one (hf : Good m f) (hz : Digit z) (he : obs f z = 1) :
    f z = 1 ∨ f z⁻¹ = 1 := by
  rw [obs, conj_inv hz] at he
  by_cases h : f z = 0
  · right
    rw [h, Int.cast_zero, zero_add] at he
    exact_mod_cast he
  left
  rw [hf.oriented _ h, Int.cast_zero, add_zero] at he
  exact_mod_cast he

/-- A primitive test on the two-primary factor. -/
private def signed (x : ℂ) := pair x (-x)

private theorem signed_test (s : Split q b) (hx : x ^ q = 1) : Test q (signed x) := by
  obtain ⟨a, rfl⟩ := s.two
  have he : Even (2 ^ (a + 1) : ℕ) := Even.pow_of_ne_zero (by decide) (Nat.succ_ne_zero _)
  exact test_pair Nat.prime_two hx (by rw [he.neg_pow, hx]) (neg_sq _).symm

private theorem signed_self (hx : x ≠ 0) : signed x x = 1 := by
  have h : x ≠ -x := by
    intro he
    apply hx
    linear_combination he / 2
  simp [signed, pair, h]

private theorem signed_eq (hx : signed x z = 1) : z = x := by
  by_contra hn
  simp [signed, pair, hn] at hx
  split at hx <;> contradiction

private theorem signed_oriented (h₄ : x ^ 4 ≠ 1) : Oriented (signed x) := by
  intro z hz
  have h (u : ℂ) (hu : signed x u ≠ 0) : u ^ 2 = x ^ 2 := by
    by_cases he : u = x
    · rw [he]
    by_cases he' : u = -x
    · rw [he', neg_sq]
    simp [signed, pair, he, he'] at hu
  by_contra hi
  have hz₀ : z ≠ 0 := by
    intro he
    subst z
    by_cases hx : x = 0 <;> simp [signed, pair, hx, eq_comm] at hz
  apply h₄
  rw [show 4 = 2 + 2 by decide, pow_add, ← h z hz]
  conv_rhs => rw [← mul_inv_cancel₀ (pow_ne_zero 2 hz₀)]
  rw [← inv_pow, h _ hi, h _ hz]

/-- The signed pair supplies orientation if the two-primary component has order above four. -/
private theorem high_test (s : Split q b) (hx : x ^ q = 1) (h₄ : x ^ 4 ≠ 1)
    (hg : Test b g) : Good (q * b) (fun z ↦ signed x (z ^ b) * g (z ^ q)) := by
  refine ⟨(signed_test s hx).prod hg s.coprime s.pos s.odd.pos, ?_, ?_⟩
  · intro z hz
    simp only [inv_pow, signed_oriented h₄ _ (left_ne_zero_of_mul hz), zero_mul]
  intro z hz
  rcases hz with rfl | hz
  · simp [zero_pow s.pos.ne', hg.zero]
  have he : (z ^ b) ^ 4 = 1 := by
    obtain ⟨d, hd⟩ := s.three
    rw [← pow_mul, show b * 4 = 12 * d by omega, pow_mul, hz, one_pow]
  have h : z ^ b ≠ x := fun h ↦ h₄ (h ▸ he)
  have h' : z ^ b ≠ -x := by
    intro h'
    rw [h', show (-x) ^ 4 = x ^ 4 from (by ring)] at he
    exact h₄ he
  simp [signed, pair, h, h']

/-- Otherwise the odd factor supplies orientation and removes the twelfth roots. -/
private theorem odd_test (s : Split q b) (hx : x ^ q = 1) (hg : Test b g)
    (ho : Oriented g) (hc : ∀ z, z ^ 3 = 1 → g z = 0) :
    Good (q * b) (fun z ↦ signed x (z ^ b) * g (z ^ q)) := by
  refine ⟨(signed_test s hx).prod hg s.coprime s.pos s.odd.pos, ?_, ?_⟩
  · intro z hz
    simp only [inv_pow, ho _ (right_ne_zero_of_mul hz), mul_zero]
  intro z hz
  rcases hz with rfl | hz
  · simp [zero_pow s.pos.ne', hg.zero]
  have he : (z ^ q) ^ 3 = 1 := by
    obtain ⟨d, hd⟩ := s.four
    rw [← pow_mul, show q * 3 = 12 * d by omega, pow_mul, hz, one_pow]
  simp [hc _ he]

theorem Split.digit (s : Split q b) (hx : x ^ (q * b) = 1) : Digit x :=
  .inr ⟨_, Nat.mul_pos s.pos s.odd.pos, hx⟩

theorem Split.left (_s : Split q b) (hx : x ^ (q * b) = 1) : (x ^ b) ^ q = 1 := by
  rw [← pow_mul, mul_comm, hx]

theorem Split.right (_s : Split q b) (hx : x ^ (q * b) = 1) : (x ^ q) ^ b = 1 := by
  rw [← pow_mul, hx]

theorem Split.recover (s : Split q b) (hx : x ^ (q * b) = 1)
    (h₁ : y ^ q = x ^ q) (h₂ : y ^ b = x ^ b) : y = x := by
  have hx₀ := ne_zero (Nat.mul_pos s.pos s.odd.pos) hx
  apply (div_eq_one_iff_eq hx₀).mp
  have h : (y / x) ^ q = 1 := by rw [div_pow, h₁, div_self (pow_ne_zero _ hx₀)]
  have k : (y / x) ^ b = 1 := by rw [div_pow, h₂, div_self (pow_ne_zero _ hx₀)]
  simpa [s.coprime.gcd_eq_one] using pow_gcd_eq_one.mpr ⟨h, k⟩

theorem Split.cases (s : Split q b) (hx : ¬ Small x) :
    (x ^ b) ^ 4 ≠ 1 ∨ (x ^ q) ^ 3 ≠ 1 := by
  by_contra! h
  have h₁ : (x ^ 12) ^ b = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show 12 = 4 * 3 by decide, pow_mul, h.1, one_pow]
  have h₂ : (x ^ 12) ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show 12 = 3 * 4 by decide, pow_mul, h.2, one_pow]
  apply hx
  right
  simpa [s.coprime.gcd_eq_one] using pow_gcd_eq_one.mpr ⟨h₂, h₁⟩

private theorem implies_one (s : Split q b) (hx : x ^ (q * b) = 1)
    (h : Same (q * b) x y) (hy : Digit y) (hf : Good (q * b) f) (he : f x = 1) :
    f y = 1 ∨ f y⁻¹ = 1 :=
  hf.eq_one hy ((h f hf).symm.trans (hf.obs_one (s.digit hx) he))

/-- If the two-primary component has order above four, an odd separator
on the surviving orientation determines the remaining component. -/
private theorem high (s : Split q b) (hx : x ^ (q * b) = 1)
    (h₄ : (x ^ b) ^ 4 ≠ 1) (hy : Digit y) (h : Same (q * b) x y) :
    y = x ∨ conj y = x := by
  classical
  let w := if signed (x ^ b) (y ^ b) = 0 then y⁻¹ else y
  obtain ⟨g, hg, gx, gw⟩ := exists_separator s.odd (s.right hx) (w ^ q)
  have hw (z : ℂ) (he : signed (x ^ b) (z ^ b) * g (z ^ q) = 1) (hz : w = z) : z = x := by
    subst z
    have hu := gw (right_ne_zero_of_mul (ne_zero_of_eq_one he))
    exact s.recover hx hu (signed_eq (by simpa only [hu, gx, mul_one] using he))
  have hf := high_test s (s.left hx) h₄ hg
  have he := implies_one s hx h hy hf (by simp [gx, signed_self (ne_zero s.pos (s.left hx))])
  rw [conj_inv hy]
  rcases he with ha | ha
  · exact .inl (hw _ ha (by simp [w, left_ne_zero_of_mul (ne_zero_of_eq_one ha)]))
  right
  apply hw _ ha
  have ht : signed (x ^ b) (y ^ b) = 0 := by
    by_contra ht
    simp [inv_pow, signed_oriented h₄ _ ht] at ha
  simp [w, ht]

/-- Once the odd components agree, the signed pair resolves the remaining
two-primary sign and orientation. -/
private theorem aligned (s : Split q b) (hx : x ^ (q * b) = 1)
    (h₃ : (x ^ q) ^ 3 ≠ 1) (hy : Digit y) (h : Same (q * b) x y)
    (he : y ^ q = x ^ q) : y = x := by
  obtain ⟨g, hg, ho, hc, gx, _⟩ := exists_test_avoids s.odd (s.right hx) h₃ 0
  have hf := odd_test s (s.left hx) hg ho hc
  have hh := implies_one s hx h hy hf (by simp [gx, signed_self (ne_zero s.pos (s.left hx))])
  rcases hh with ha | ha
  · exact s.recover hx he (signed_eq (by simpa only [he, gx, mul_one] using ha))
  simp [inv_pow, he, ho _ (ne_zero_of_eq_one gx)] at ha

/-- Every digit outside the twelfth roots and zero is detected. -/
theorem detected (s : Split q b) (hx : x ^ (q * b) = 1) (hn : ¬ Small x) :
    ∃ f, Good (q * b) f ∧ obs f x = 1 := by
  suffices ∃ f, Good (q * b) f ∧ f x = 1 by
    obtain ⟨f, hf, he⟩ := this
    exact ⟨f, hf, hf.obs_one (s.digit hx) he⟩
  rcases s.cases hn with h₄ | h₃
  · obtain ⟨g, hg, gx, _⟩ := exists_separator s.odd (s.right hx) 0
    exact ⟨_, high_test s (s.left hx) h₄ hg, by simp [gx, signed_self (ne_zero s.pos (s.left hx))]⟩
  obtain ⟨g, hg, ho, hc, gx, _⟩ := exists_test_avoids s.odd (s.right hx) h₃ 0
  exact ⟨_, odd_test s (s.left hx) hg ho hc, by simp [gx, signed_self (ne_zero s.pos (s.left hx))]⟩

theorem Same.not_small (h : Same (q * b) x y) (s : Split q b)
    (hx : x ^ (q * b) = 1) (hn : ¬ Small x) : ¬ Small y := by
  obtain ⟨f, hf, he⟩ := detected s hx hn
  intro hy
  exact one_ne_zero (he.symm.trans ((h f hf).trans (hf.obs_zero hy)))

/-- Separation given the orientation class of the odd component whenever
the latter is non-cubic. -/
theorem Same.resolve (h : Same (q * b) x y) (s : Split q b) (hx : x ^ (q * b) = 1)
    (hn : ¬ Small x) (hy : Digit y)
    (hodd : (x ^ q) ^ 3 ≠ 1 → y ^ q = x ^ q ∨ conj (y ^ q) = x ^ q) :
    y = x ∨ conj y = x := by
  rcases s.cases hn with h₄ | h₃
  · exact high s hx h₄ hy h
  rcases hodd h₃ with he | he
  · exact .inl (aligned s hx h₃ hy h he)
  rw [map_pow] at he
  have hd : Digit (conj y) := digit_map _ hy
  exact .inr (aligned s hx h₃ hd h.conj_right he)

/-- At the power index the two-primary component is trivial. -/
private theorem pure_odd (s : Split q b) (hx : x ^ b = 1) (hy : y ^ b = 1)
    (h₃ : x ^ 3 ≠ 1) (h : Same (q * b) x y) : y = x ∨ conj y = x := by
  have hm : x ^ (q * b) = 1 := by rw [mul_comm, pow_mul, hx, one_pow]
  have hn : (x ^ q) ^ 3 ≠ 1 := by
    intro he
    have ha : (x ^ 3) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, he]
    have hb : (x ^ 3) ^ b = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    exact h₃ (by simpa [s.coprime.gcd_eq_one] using pow_gcd_eq_one.mpr ⟨ha, hb⟩)
  obtain ⟨g, hg, ho, hc, gx, gy, gi⟩ := exists_test_avoids s.odd (s.right hm) hn (y ^ q)
  have hf := odd_test s (show (1 : ℂ) ^ q = 1 by simp) hg ho hc
  have hd : Digit y := .inr ⟨b, s.odd.pos, hy⟩
  have he := implies_one s hm h hd hf (by simp [hx, signed_self one_ne_zero, gx])
  rw [conj_inv hd]
  rcases he with ha | ha
  · exact .inl (s.recover hm (gy (by simpa only [hy, signed_self one_ne_zero, one_mul] using ha))
      (hy.trans hx.symm))
  right
  apply s.recover hm
  · rw [inv_pow]
    exact gi (by simpa only [inv_pow, hy, inv_one, signed_self one_ne_zero, one_mul] using ha)
  rw [inv_pow, hy, inv_one, hx]

/-- Two test readings at the original and power indices separate a non-small digit. -/
theorem Same.of_power (h : Same (q * b) x y) (s : Split q b) (hx : x ^ (q * b) = 1)
    (hn : ¬ Small x) (hy : y = 0 ∨ y ^ (q * b) = 1)
    (he : Same (q * b) (x ^ q) (y ^ q)) : y = x ∨ conj y = x := by
  have ht := hy.resolve_left (fun hz ↦ h.not_small s hx hn (.inl hz))
  exact h.resolve s hx hn (s.digit ht) fun h₃ ↦ pure_odd s (s.right hx) (s.right ht) h₃ he

end

end TDCSG.Continuation.RealThermal.Half.FullTrace
