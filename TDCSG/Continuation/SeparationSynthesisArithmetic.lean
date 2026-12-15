/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ExceptionalReading
public import TDCSG.Continuation.OpeningSynthesis
public import TDCSG.CriticalRadius.SpellingReductionKernel

/-!
# Affine residues at fixed level and fixed principal reading

A principal reading at one rational weight determines which prime factors can occur
in the number of signed residues. Even with that number fixed, the field degree can
grow arbitrarily large. Knowing the degree as well as the reading recovers the level.
All residues here concern unrestricted affine maps.
-/

@[expose] public section

namespace TDCSG.Continuation.SeparationSynthesis

open CriticalRadius CriticalRadius.Sturmian CriticalRadius.Sturmian.SpellingReduction
open ExceptionalReading OpeningSynthesis

local notation "μ" => SpellingReduction.multiplicity

variable {l k m n d : ℕ} {r : ℚ}

private theorem split_level (hl : 1 < l) (h : ¬ IsPrimePow l) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m.lcm n = l ∧ m.Coprime n := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hl.ne'
  have hl₀ : l ≠ 0 := by omega
  have hm := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.ordProj_pos l p) (Nat.dvd_ordProj_of_dvd hl₀ hp hd))
  have hn : 1 < ordCompl[p] l := by
    refine lt_of_le_of_ne (Nat.ordCompl_pos p hl₀) fun e ↦ h ?_
    exact (exists_ordCompl_eq_one_iff_isPrimePow hl.ne').mpr ⟨p, hp, e.symm⟩
  have hc := (Nat.coprime_ordCompl hp hl₀).pow_left (l.factorization p)
  exact ⟨_, _, hm, hn, hc.lcm_eq_mul.trans (Nat.ordProj_mul_ordCompl_eq_self ..), hc⟩

/-- The diagonal orders realize the largest multiplicity at this level in divisibility order. -/
theorem multiplicity_dvd_diagonal (hm : 1 < m) (hn : 1 < n) (he : m.lcm n = l) :
    μ m n ∣ μ l l := by
  have hd : m.gcd n ∣ l := (Nat.gcd_dvd_left ..).trans (he ▸ Nat.dvd_lcm_left m n)
  by_cases h : IsPrimePow l
  · obtain ⟨p, j, hp, hj, hq⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hN := he.trans hq.symm
    have hg : p ∣ m.gcd n := Nat.dvd_gcd
      (prime_dvd_order hp hm (hN ▸ Nat.dvd_lcm_left m n : m ∣ p ^ (i + 1)))
      (prime_dvd_order hp hn (hN ▸ Nat.dvd_lcm_right m n : n ∣ p ^ (i + 1)))
    rw [multiplicity_prime_power hp hN,
      multiplicity_prime_power hp ((Nat.lcm_self l).trans hq.symm), Nat.gcd_self]
    exact (Nat.div_dvd_div_iff_right hg (hg.trans hd)).mpr hd
  have hl : 1 < l := he ▸ hm.trans_le (Nat.le_of_dvd
    (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left m n))
  rw [multiplicity_of_not_prime_power (he.symm ▸ hl) (he.symm ▸ h),
    multiplicity_of_not_prime_power (by rwa [Nat.lcm_self]) (by rwa [Nat.lcm_self]),
    Nat.gcd_self]
  exact hd

/-- The divisors of the diagonal multiplicity are all realized with both orders above one. -/
theorem multiplicity_level_iff (hl : 1 < l) :
    (∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m.lcm n = l ∧ μ m n = d) ↔ d ∣ μ l l := by
  constructor
  · rintro ⟨m, n, hm, hn, he, rfl⟩
    exact multiplicity_dvd_diagonal hm hn he
  intro hd
  have hd₀ := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (multiplicity_ne_zero hl hl))
  by_cases h : IsPrimePow l
  · obtain ⟨p, j, hp, hj, hq⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hp' : p ∣ l := hq ▸ dvd_pow_self p (by omega : i + 1 ≠ 0)
    rw [multiplicity_prime_power hp ((Nat.lcm_self l).trans hq.symm), Nat.gcd_self,
      Nat.dvd_div_iff_mul_dvd hp'] at hd
    have he := Nat.lcm_eq_left hd
    refine ⟨l, p * d, hl, hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hd₀), he, ?_⟩
    rw [multiplicity_prime_power hp (he.trans hq.symm), Nat.gcd_eq_right hd,
      Nat.mul_div_cancel_left _ hp.pos]
  have aux {m n : ℕ} (he : m.lcm n = l) : μ m n = m.gcd n :=
    multiplicity_of_not_prime_power (he.symm ▸ hl) (he.symm ▸ h)
  rw [aux (Nat.lcm_self l), Nat.gcd_self] at hd
  rcases eq_or_lt_of_le (show 1 ≤ d from hd₀) with rfl | hd'
  · obtain ⟨m, n, hm, hn, he, hc⟩ := split_level hl h
    exact ⟨m, n, hm, hn, he, (aux he).trans hc.gcd_eq_one⟩
  · have he := Nat.lcm_eq_left hd
    exact ⟨l, d, hl, hd', he, (aux he).trans (Nat.gcd_eq_right hd)⟩

private theorem diagonal_dvd (hl : 1 < l) : μ l l ∣ l := by
  by_cases h : IsPrimePow l
  · obtain ⟨p, j, hp, hj, hq⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [multiplicity_prime_power hp ((Nat.lcm_self l).trans hq.symm), Nat.gcd_self]
    exact Nat.div_dvd_of_dvd (hq ▸ dvd_pow_self p (by omega : i + 1 ≠ 0))
  rw [multiplicity_of_not_prime_power (by rwa [Nat.lcm_self]) (by rwa [Nat.lcm_self]),
    Nat.gcd_self]

/-- Every prime dividing the residue count divides the level. -/
theorem multiplicity_dvd_level (hm : 1 < m) (hn : 1 < n) : μ m n ∣ m.lcm n := by
  have hk := Nat.lcm_pos (show 0 < m by omega) (show 0 < n by omega)
  exact (multiplicity_dvd_diagonal hm hn rfl).trans
    (diagonal_dvd (hm.trans_le (Nat.le_of_dvd hk (Nat.dvd_lcm_left ..))))

private theorem dvd_diagonal_mul (hl : 1 < l) (hd : d ≠ 0) : d ∣ μ (l * d) (l * d) := by
  have hld := hl.trans_le (Nat.le_mul_of_pos_right l (Nat.pos_of_ne_zero hd))
  by_cases h : IsPrimePow (l * d)
  · obtain ⟨p, j, hp, hj, hq⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hp' : p ∣ l := prime_dvd_order hp hl (hq.symm ▸ Nat.dvd_mul_right l d : l ∣ p ^ (i + 1))
    rw [multiplicity_prime_power hp ((Nat.lcm_self _).trans hq.symm), Nat.gcd_self,
      Nat.dvd_div_iff_mul_dvd (hp'.trans (Nat.dvd_mul_right ..))]
    exact mul_dvd_mul_right hp' d
  rw [multiplicity_of_not_prime_power (by rwa [Nat.lcm_self]) (by rwa [Nat.lcm_self]),
    Nat.gcd_self]
  exact Nat.dvd_mul_left ..

/-- The principal series at a rational weight detects exactly the prime support. -/
theorem principal_iff (hk : k ≠ 0) (hl : l ≠ 0) (hr : 0 < r) (hr' : r < 1) :
    principal k r = principal l r ↔ k.primeFactors = l.primeFactors := by
  let : NeZero k := ⟨hk⟩
  let : NeZero l := ⟨hl⟩
  have ht : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hr, by exact_mod_cast hr'⟩
  rw [principal, principal, reading_eq _ ht, reading_eq _ ht, Complex.ofReal_ratCast]
  exact principal_eq_iff hr hr'

/-- With the reading fixed, every compatible multiplicity occurs at arbitrarily high degree. -/
theorem exists_high_degree (hl : 1 < l) (hr : 0 < r) (hr' : r < 1)
    (hd : d ≠ 0) (hs : d.primeFactors ⊆ l.primeFactors) (B : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ principal (m.lcm n) r = principal l r ∧ μ m n = d ∧
      B < Module.finrank ℚ (cyclotomicField (m.lcm n)) := by
  have hk : 1 < l ^ (B + 1) := one_lt_pow₀ hl (by omega)
  have hk₀ : l ^ (B + 1) ≠ 0 := by omega
  have hL := hk.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd))
  have hL₀ := mul_ne_zero hk₀ hd
  obtain ⟨m, n, hm, hn, he, hd'⟩ :=
    (multiplicity_level_iff hL).mpr (dvd_diagonal_mul hk hd)
  refine ⟨m, n, hm, hn, ?_, hd', ?_⟩
  · rw [he, principal_iff hL₀ (by omega) hr hr', Nat.primeFactors_mul hk₀ hd,
      Nat.primeFactors_pow _ (by omega), Finset.union_eq_left]
    exact hs
  rw [he, finrank_cyclotomicField_of_ne_zero hL₀]
  obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd hl.ne'
  have hpL := (pow_dvd_pow_of_dvd hp' (B + 1)).trans (Nat.dvd_mul_right _ d)
  refine lt_of_lt_of_le ?_ (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hL₀))
    (Nat.totient_dvd_of_dvd hpL))
  rw [Nat.totient_prime_pow_succ hp]
  exact (Nat.lt_pow_self hp.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt))

/-- All and only positive counts supported on the primes seen in the reading occur. -/
theorem multiplicity_reading_iff (hl : 1 < l) (hr : 0 < r) (hr' : r < 1) :
    (∃ m n : ℕ, 1 < m ∧ 1 < n ∧ principal (m.lcm n) r = principal l r ∧ μ m n = d) ↔
      d ≠ 0 ∧ d.primeFactors ⊆ l.primeFactors := by
  constructor
  · rintro ⟨m, n, hm, hn, he, rfl⟩
    have hk := Nat.lcm_pos (show 0 < m by omega) (show 0 < n by omega)
    rw [← (principal_iff hk.ne' (by omega) hr hr').mp he]
    exact ⟨multiplicity_ne_zero hm hn, Nat.primeFactors_mono
      (multiplicity_dvd_level hm hn) hk.ne'⟩
  rintro ⟨hd, hs⟩
  obtain ⟨m, n, hm, hn, he, hd', _⟩ := exists_high_degree hl hr hr' hd hs 0
  exact ⟨m, n, hm, hn, he, hd'⟩

/-- Knowing the field degree in addition to the principal reading determines the level. -/
theorem degree_eq_iff (hk : k ≠ 0) (hl : l ≠ 0) (hr : 0 < r) (hr' : r < 1)
    (he : principal k r = principal l r) :
    Module.finrank ℚ (cyclotomicField k) = Module.finrank ℚ (cyclotomicField l) ↔ k = l := by
  rw [finrank_cyclotomicField_of_ne_zero hk, finrank_cyclotomicField_of_ne_zero hl]
  refine ⟨fun h ↦ ?_, congrArg Nat.totient⟩
  have ht := Nat.totient_mul_prod_primeFactors k
  rw [(principal_iff hk hl hr hr').mp he, h, Nat.totient_mul_prod_primeFactors] at ht
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun p hp ↦
    Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt) ht.symm

end TDCSG.Continuation.SeparationSynthesis
