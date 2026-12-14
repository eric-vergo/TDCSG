/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumPeriod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The denominator of a finite multiplicative spectrum

Every prime divisor of the period divides a common algebraic-integer denominator of the
spectral coefficients. The reduction works in the ring of complex algebraic integers.
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset

variable {s : Finset ℂ} {c : ℂ → ℂ}

/-- A finite-order complex frequency is an algebraic integer. -/
theorem isIntegral_of_isOfFinOrder {z : ℂ} (hz : IsOfFinOrder z) : IsIntegral ℤ z := by
  obtain ⟨n, hn, he⟩ := hz.exists_pow_eq_one
  exact IsIntegral.of_pow hn (he ▸ isIntegral_one)

/-- Every prime in the least period divides the fixed denominator of the spectral weights. -/
theorem prime_dvd_denominator (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (h : Complete (moment s c)) {D ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ period s)
    (hD : ∀ z ∈ s, IsIntegral ℤ ((D : ℂ) * c z)) : ℓ ∣ D := by
  classical
  let q := period s
  have hfin (z : ℂ) (hz : z ∈ s) := isOfFinOrder hs hc h hz
  have hq : 0 < q := period_pos hfin
  have hroot := (periodic_iff hs hc q).mp ((periodic_iff_period_dvd hs hc q).mpr dvd_rfl)
  let R := integralClosure ℤ ℂ
  let : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  let P : Ideal ℤ := RingHom.ker (Int.castRingHom (ZMod ℓ))
  let : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨J, hJ, hJP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := R) P (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ R)]
      exact bot_le)
  let : J.IsPrime := hJ
  let π := Ideal.Quotient.mk J
  have hcast (n : ℕ) : (n : R ⧸ J) = 0 ↔ ℓ ∣ n := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
    have he := SetLike.ext_iff.mp hJP (n : ℤ)
    change (algebraMap ℤ R (n : ℤ) ∈ J ↔ (n : ℤ) ∈ P) at he
    rw [map_natCast] at he
    rw [he]
    simp [P, RingHom.mem_ker, ZMod.natCast_eq_zero_iff]
  have : CharP (R ⧸ J) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr ((hcast ℓ).mpr dvd_rfl)
  let r := ordCompl[ℓ] q
  have hcop : ℓ.Coprime r := Nat.coprime_ordCompl hℓ hq.ne'
  have hr : 0 < r := Nat.ordCompl_pos ℓ hq.ne'
  let v (z : s) : R := ⟨z, isIntegral_of_isOfFinOrder (hfin z z.prop)⟩
  let w (z : s) : R := ⟨(D : ℂ) * c z, hD z z.prop⟩
  have hsmall (z : s) : π (v z) ^ r = 1 := by
    have hq' : v z ^ q = 1 := Subtype.ext (hroot z z.prop)
    have he : π (v z) ^ (r * ℓ ^ q.factorization ℓ) = 1 := by
      rw [mul_comm, show ℓ ^ q.factorization ℓ * r = q from Nat.ordProj_mul_ordCompl_eq_self q ℓ,
        ← map_pow, hq', map_one]
    have hzero : (π (v z) ^ r - 1) ^ (ℓ ^ q.factorization ℓ) = 0 := by
      rw [sub_pow_char_pow (p := ℓ), one_pow, ← pow_mul, he, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff'.mp hzero).1)
  let a (n : ℕ) : R := ∑ z : s, w z * v z ^ n
  have ha (n : ℕ) : (a n : ℂ) = (D : ℂ) * moment s c n := by
    rw [moment, ← Finset.sum_coe_sort s, mul_sum]
    exact (map_sum R.val _ _).trans <| sum_congr rfl fun z _ ↦ by simp [w, v, mul_assoc]
  have hper : Function.Periodic (π ∘ a) r := fun n ↦ by
    simp only [Function.comp_apply, a, map_sum, map_mul, map_pow, pow_add, hsmall, mul_one]
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop hr.ne'
  have hzero : a (ℓ * k) = 0 := Subtype.ext <| by
    rw [ha, h.mul hq ((periodic_iff_period_dvd hs hc q).mpr dvd_rfl),
      moment_eq_zero_of_dvd_period hs hc h hd hℓ.one_lt, zero_mul, mul_zero]
    rfl
  have hone : a 1 = D := Subtype.ext <| by rw [ha, h.1, mul_one]; rfl
  have he := congrArg (π ∘ a) hk
  rw [hper.map_mod_nat, hper.map_mod_nat] at he
  have hz : (D : R ⧸ J) = 0 := by
    simpa [Function.comp_apply, hzero, hone] using he.symm
  exact (hcast D).mp hz

/-- A power of a prime as denominator forces a power of that prime as period. -/
theorem period_eq_prime_pow (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (h : Complete (moment s c)) {p k : ℕ} (hp : p.Prime)
    (hD : ∀ z ∈ s, IsIntegral ℤ ((p : ℂ) ^ k * c z)) : ∃ e, period s = p ^ e := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
    (period_pos fun z hz ↦ isOfFinOrder hs hc h hz).ne' ?_⟩
  intro ℓ hℓ hd
  have he := prime_dvd_denominator hs hc h (D := p ^ k) hℓ hd (by simpa only [Nat.cast_pow])
  exact (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow he)

end TDCSG.Continuation.MultiplicativeSpectrum
