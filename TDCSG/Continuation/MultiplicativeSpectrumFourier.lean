/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumPeriod
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Orthogonality and frequency counts for finite multiplicative spectra
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset
open scoped ComplexConjugate

variable {s : Finset ℂ} {c : ℂ → ℂ} {a : ℕ → ℂ} {q : ℕ}

/-- A normalized periodic completely multiplicative sequence takes values of norm zero or one. -/
theorem Complete.norm_eq_zero_or_one (h : Complete a) (hq : 0 < q)
    (hp : Function.Periodic a q) (n : ℕ) : ‖a n‖ = 0 ∨ ‖a n‖ = 1 := by
  have he (k : ℕ) : a (n ^ k) = a n ^ k := by
    induction k with
    | zero => simpa using h.1
    | succ k ih => rw [pow_succ, h.mul hq hp, ih, pow_succ]
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (n ^ k : ZMod q))
  have hmod : n ^ i % q = n ^ j % q := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using heq)
  have hpow := congrArg (fun x : ℕ ↦ ‖a x‖) hmod
  rw [hp.map_mod_nat, hp.map_mod_nat, he, he, norm_pow, norm_pow] at hpow
  by_contra! hn
  exact hij (pow_right_injective₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn.1)) hn.2 hpow)

/-- Orthogonality for two complex frequencies whose orders divide `q`. -/
theorem sum_pow_conj {z w : ℂ} (hz : z ^ q = 1) (hw : w ^ q = 1) (hq : 0 < q) :
    ∑ n ∈ range q, (z * conj w) ^ n = if z = w then (q : ℂ) else 0 := by
  classical
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hw hq.ne'
  have hww : w * conj w = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  split_ifs with he
  · simp [he, hww]
  · have hne : z * conj w - 1 ≠ 0 := by
      intro heq
      apply he
      have hw' : conj w ≠ 0 := right_ne_zero_of_mul (show w * conj w ≠ 0 by simp [hww])
      exact mul_right_cancel₀ hw' ((sub_eq_zero.mp heq).trans hww.symm)
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, mul_pow, hz, ← map_pow, hw]
    simp

/-- Fourier inversion for an occupied frequency. -/
theorem sum_moment_mul_conj (hq : 0 < q) (hroot : ∀ z ∈ s, z ^ q = 1)
    {w : ℂ} (hw : w ∈ s) :
    ∑ n ∈ range q, moment s c n * conj w ^ n = (q : ℂ) * c w := by
  classical
  unfold moment
  simp_rw [sum_mul, mul_assoc, ← mul_pow]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr rfl (fun z hz ↦ by rw [sum_pow_conj (hroot z hz) (hroot w hw) hq])]
  simp [mul_ite, hw, mul_comm]

/-- Parseval on the least period or any positive multiple of it. -/
theorem parseval (hq : 0 < q) (hroot : ∀ z ∈ s, z ^ q = 1) :
    ∑ n ∈ range q, ‖moment s c n‖ ^ 2 = (q : ℝ) * ∑ z ∈ s, ‖c z‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  conv_lhs =>
    enter [2, n]
    rw [show conj (moment s c n) = ∑ w ∈ s, conj (c w) * conj w ^ n from by simp [moment]]
  simp_rw [mul_sum, mul_left_comm (moment s c _)]
  rw [sum_comm]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [← mul_sum, sum_moment_mul_conj hq hroot hz]
  ring

/-- Coefficients of a normalized periodic multiplicative table have norm at most one. -/
theorem norm_coeff_le_one (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hq : 0 < q) (hp : Function.Periodic (moment s c) q)
    {z : ℂ} (hz : z ∈ s) : ‖c z‖ ≤ 1 := by
  have hroot := (periodic_iff hs hc q).mp hp
  have hz' := Complex.norm_eq_one_of_pow_eq_one (hroot z hz) hq.ne'
  have hbound (n : ℕ) : ‖moment s c n‖ ≤ 1 := by
    rcases hm.norm_eq_zero_or_one hq hp n with he | he <;> simp [he]
  have hb := norm_sum_le (range q) (fun n ↦ moment s c n * conj z ^ n)
  rw [sum_moment_mul_conj hq hroot hz, norm_mul, Complex.norm_natCast] at hb
  have hle := calc
    (q : ℝ) * ‖c z‖ ≤ ∑ n ∈ range q, ‖moment s c n * conj z ^ n‖ := hb
    _ ≤ ∑ _ ∈ range q, (1 : ℝ) := sum_le_sum fun n _ ↦ by
      simpa [norm_mul, norm_pow, hz'] using hbound n
    _ = (q : ℝ) := by simp
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq)).mp (by simpa using hle)

private theorem injOn_pow_of_coprime (hs : 0 ∉ s) (hroot : ∀ z ∈ s, z ^ q = 1)
    {b : ℕ} (hb : b.Coprime q) : Set.InjOn (fun x : ℂ ↦ x ^ b) s := by
  intro x hx y hy he
  change x ^ b = y ^ b at he
  have hy' : y ≠ 0 := fun h ↦ hs (h ▸ hy)
  have hd (n : ℕ) (hh : x ^ n = y ^ n) : orderOf (x / y) ∣ n :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [div_pow, hh, div_self (pow_ne_zero _ hy')])
  have ho := Nat.dvd_gcd (hd b he) (hd q ((hroot x hx).trans (hroot y hy).symm))
  rw [hb.gcd_eq_one, Nat.dvd_one] at ho
  exact (div_eq_one_iff_eq hy').mp (orderOf_eq_one_iff.mp ho)

/-- Powering by a unit modulo a period sends occupied frequencies to occupied frequencies. -/
theorem pow_mem_of_coprime (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hp : Function.Periodic (moment s c) q)
    {z : ℂ} (hz : z ∈ s) {b : ℕ} (hb : b.Coprime q) (hb' : 0 < b) : z ^ b ∈ s := by
  have hinj := injOn_pow_of_coprime hs ((periodic_iff hs hc q).mp hp) hb
  rw [← pow_image_eq hs hc hm hb' hinj]
  exact mem_image_of_mem _ hz

/-- The Fourier coefficient modulus is invariant under unit powers of the frequency. -/
theorem norm_coeff_pow_eq_of_coprime (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hq : 0 < q) (hp : Function.Periodic (moment s c) q)
    {z : ℂ} (hz : z ∈ s) {b : ℕ} (hb : b.Coprime q) (hb' : 0 < b) : ‖c (z ^ b)‖ = ‖c z‖ := by
  have hinj := injOn_pow_of_coprime hs ((periodic_iff hs hc q).mp hp) hb
  have hv : ‖moment s c b‖ = 1 := (hm.norm_eq_zero_or_one hq hp b).resolve_left
    (fun h ↦ hm.ne_zero_of_coprime hq hp hb (norm_eq_zero.mp h))
  conv_rhs => rw [coeff_pow_eq hs hc hm hb' hinj hz, norm_mul, hv, one_mul]

/-- A positive prime power least period gives every primitive frequency of that order. -/
theorem primitiveRoots_subset_of_period_eq (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : period s = p ^ e) : primitiveRoots (p ^ e) ℂ ⊆ s := by
  classical
  have hpos : 0 < p ^ e := pow_pos hp.pos _
  have : NeZero (p ^ e) := ⟨hpos.ne'⟩
  have hper := (periodic_iff_period_dvd hs hc (p ^ e)).mpr (by rw [hq])
  have hroot := (periodic_iff hs hc _).mp hper
  obtain ⟨z, hz, horder⟩ : ∃ z ∈ s, orderOf z = p ^ e := by
    by_contra! hn
    have hdiv : period s ∣ p ^ (e - 1) := (periodic_iff_period_dvd hs hc _).mp <|
      (periodic_iff hs hc _).mpr fun z hz ↦ orderOf_dvd_iff_pow_eq_one.mp <| by
        obtain ⟨k, hk, hze⟩ := (Nat.dvd_prime_pow hp).mp
          (orderOf_dvd_iff_pow_eq_one.mpr (hroot z hz))
        have hke : k ≠ e := fun h ↦ hn z hz (h ▸ hze)
        rw [hze]
        exact pow_dvd_pow _ (by omega)
    rw [hq] at hdiv
    exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (by omega)))
      (Nat.le_of_dvd (pow_pos hp.pos _) hdiv)
  intro w hw
  have hz' : IsPrimitiveRoot z (p ^ e) := horder ▸ IsPrimitiveRoot.orderOf z
  have hw' := (mem_primitiveRoots hpos).mp hw
  obtain ⟨b, -, hb, rfl⟩ := hz'.isPrimitiveRoot_iff.mp hw'
  have hb' : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.coprime_zero_left] at hb
    exact (ne_of_gt (one_lt_pow₀ hp.one_lt he.ne')) hb
  exact pow_mem_of_coprime hs hc hm hper hz hb hb'

/-- A positive prime power period needs at least its totient many frequencies. -/
theorem totient_le_card (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : period s = p ^ e) : (p ^ e).totient ≤ s.card := by
  rw [← Complex.card_primitiveRoots]
  exact card_le_card (primitiveRoots_subset_of_period_eq hs hc hm hp he hq)

end TDCSG.Continuation.MultiplicativeSpectrum
