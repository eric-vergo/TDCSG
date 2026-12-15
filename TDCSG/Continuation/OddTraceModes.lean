/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.HalfCertificateCarry

/-!
# Bounded integer tests of odd-order phases

The Fourier expansion of the difference of two point masses on the same
prime cycle uses only primitive frequencies. Products on coprime factors
preserve this property.
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.OddTrace

noncomputable section


variable {m n p : ℕ} {x y z : ℂ} {f g : ℂ → ℤ}

/-- A test bounded by one with only primitive frequencies. Positive exponents
give the same formula at the extra digit zero. -/
structure Test (m : ℕ) (f : ℂ → ℤ) : Prop where
  bound : ∀ z, |f z| ≤ 1
  expansion : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (k : ι → ℕ),
    (∀ i ∈ s, c i ≠ 0 → 0 < k i ∧ (k i).Coprime m) ∧
    ∀ z : ℂ, z = 0 ∨ z ^ m = 1 → (f z : ℂ) = ∑ i ∈ s, c i * z ^ k i

theorem Test.zero (hf : Test m f) : f 0 = 0 := by
  obtain ⟨ι, s, c, k, hk, he⟩ := hf.expansion
  apply Int.cast_injective (α := ℂ)
  rw [he _ (.inl rfl), Int.cast_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  by_cases h : c i = 0
  · rw [h, zero_mul]
  rw [zero_pow (hk i hi h).1.ne', mul_zero]

theorem Test.prod (hf : Test m f) (hg : Test n g) (hmn : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    Test (m * n) (fun z ↦ f (z ^ n) * g (z ^ m)) := by
  constructor
  · intro z
    rw [abs_mul]
    exact (mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
  obtain ⟨ι, s, c, k, hk, he⟩ := hf.expansion
  obtain ⟨κ, t, d, l, hl, ha⟩ := hg.expansion
  refine ⟨ι × κ, s ×ˢ t, fun i ↦ c i.1 * d i.2, fun i ↦ n * k i.1 + m * l i.2, ?_, ?_⟩
  · rintro ⟨i, j⟩ hij h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hk₁, hk₂⟩ := hk i hi (left_ne_zero_of_mul h)
    obtain ⟨_, hl₂⟩ := hl j hj (right_ne_zero_of_mul h)
    dsimp only
    refine ⟨?_, Nat.Coprime.mul_right ?_ ?_⟩
    · exact Nat.add_pos_left (Nat.mul_pos hn hk₁) _
    · exact (Nat.coprime_add_mul_left_left ..).mpr (hmn.symm.mul_left hk₂)
    · rw [add_comm]
      exact (Nat.coprime_add_mul_left_left ..).mpr (hmn.mul_left hl₂)
  intro z hz
  have hr : z ^ n = 0 ∨ (z ^ n) ^ m = 1 := by
    rcases hz with rfl | hz
    · exact .inl (zero_pow hn.ne')
    exact .inr (by rw [← pow_mul, mul_comm, hz])
  have hs : z ^ m = 0 ∨ (z ^ m) ^ n = 1 := by
    rcases hz with rfl | hz
    · exact .inl (zero_pow hm.ne')
    exact .inr (by rw [← pow_mul, hz])
  rw [Int.cast_mul, he _ hr, ha _ hs, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    dsimp; rw [pow_add, pow_mul, pow_mul]; ring

/-- Difference of two point masses. -/
def pair (x y z : ℂ) : ℤ := (if z = x then 1 else 0) - (if z = y then 1 else 0)

theorem ne_zero (hm : 0 < m) (hx : x ^ m = 1) : x ≠ 0 := by
  intro h
  simp [h, zero_pow hm.ne'] at hx

private theorem delta (hm : 0 < m) (hx : x ^ m = 1) (hz : z = 0 ∨ z ^ m = 1) :
    ((if z = x then 1 else 0 : ℤ) : ℂ) =
      ∑ i ∈ Finset.range m, (x⁻¹ ^ (i + 1) / (m : ℂ)) * z ^ (i + 1) := by
  have hx₀ := ne_zero hm hx
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h (i : ℕ) : x⁻¹ ^ (i + 1) / (m : ℂ) * z ^ (i + 1) =
      (z / x) ^ i * (z / x) / (m : ℂ) := by
    rw [← pow_succ, div_eq_mul_inv z, mul_pow]
    ring
  simp_rw [h]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  by_cases he : z = x
  · simp [he, div_self hx₀, div_self hm₀]
  rw [ite_eq_right he, Int.cast_zero]
  rcases hz with rfl | hz
  · simp
  have hu : z / x ≠ 1 := mt (div_eq_one_iff_eq hx₀).mp he
  have ht := geom_sum_mul (z / x) m
  rw [div_pow, hz, hx, div_one, sub_self] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hu), zero_mul, zero_div]

/-- Two phases in a single prime cycle give a test on the prime-power factor. -/
theorem test_pair {e : ℕ} (hp : p.Prime) (hx : x ^ (p ^ (e + 1)) = 1)
    (hy : y ^ (p ^ (e + 1)) = 1) (he : x ^ p = y ^ p) :
    Test (p ^ (e + 1)) (pair x y) := by
  have hm := pow_pos hp.pos (e + 1)
  constructor
  · intro z
    unfold pair
    split_ifs <;> decide
  refine ⟨ℕ, Finset.range (p ^ (e + 1)), fun i ↦
    x⁻¹ ^ (i + 1) / ((p ^ (e + 1) : ℕ) : ℂ) - y⁻¹ ^ (i + 1) / ((p ^ (e + 1) : ℕ) : ℂ),
    fun i ↦ i + 1, ?_, ?_⟩
  · intro i _ hc
    dsimp only at hc ⊢
    refine ⟨Nat.succ_pos _, Nat.Coprime.pow_right _ (Nat.Coprime.symm
      (hp.coprime_iff_not_dvd.mpr ?_))⟩
    rintro ⟨l, hl⟩
    apply hc
    rw [hl, inv_pow, inv_pow, pow_mul, pow_mul y, he, sub_self]
  intro z hz
  simp only [pair, Int.cast_sub, delta hm hx hz, delta hm hy hz, sub_mul, Finset.sum_sub_distrib]

end

end TDCSG.Continuation.RealThermal.Half.OddTrace
