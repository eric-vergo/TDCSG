/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SpellingReductionPrime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exact signed residue multiplicity of an affine frame

A loop with trivial affine map can carry nontrivial turn residues.
Their number is the gcd divided by the value at one of the cyclotomic
polynomial of the lcm. The count concerns unrestricted affine maps.
It does not impose a common active radius on the realizing words.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.SpellingReduction

open Physics.SpinMask Walls.MixedSpelling

variable {m n p : ℕ} {w u v : Word} {d z : ℂ}

open Polynomial

/-- Left slope factors of affine identity words. -/
def Kernel (m n : ℕ) (z : ℂ) : Prop :=
  ∃ u : Word, point m n u = id ∧ root m ^ turns u false = z

/-- Exact number of possible left residues for a given affine frame. -/
def multiplicity (m n : ℕ) : ℕ :=
  m.gcd n / ((cyclotomic (m.lcm n) ℤ).eval 1).natAbs

theorem Kernel.mul {y : ℂ} (hx : Kernel m n z) (hy : Kernel m n y) : Kernel m n (z * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u ++ v, ?_, ?_⟩
  · funext t
    rw [point_append, hu, hv, id_eq]
  · rw [turns_append, Pi.add_apply, zpow_add₀ (root_ne _)]

theorem Kernel.inv (h : Kernel m n z) : Kernel m n z⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨undo u, ?_, by rw [turns_undo, Pi.neg_apply, zpow_neg]⟩
  funext t
  simpa only [hu, id_eq] using (point_undo (m := m) (n := n) u t)

theorem Kernel.pow (h : Kernel m n z) (j : ℕ) : Kernel m n (z ^ j) := by
  induction j with
  | zero => exact ⟨[], rfl, by simp [turns]⟩
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem Kernel.zpow (h : Kernel m n z) (j : ℤ) : Kernel m n (z ^ j) := by
  cases j with
  | ofNat i => simpa using h.pow i
  | negSucc i =>
    rw [show Int.negSucc i = -((i + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    exact (h.pow _).inv

theorem kernel_ratio (e : point m n u = point m n v) :
    Kernel m n (root m ^ turns u false / root m ^ turns v false) := by
  refine ⟨u ++ undo v, ?_, ?_⟩
  · funext t
    rw [point_append, e, undo_point, id_eq]
  · rw [turns_append, turns_undo, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg,
      zpow_sub₀ (root_ne _)]

private theorem iterate_word (w : Word) (c s : ℂ)
    (he : ∀ t, point m n w t = c + s * (t - c)) (j : ℕ) :
    ∃ v : Word, (∀ t, point m n v t = c + s ^ j * (t - c)) ∧
      root m ^ turns v false = (root m ^ turns w false) ^ j := by
  induction j with
  | zero => exact ⟨[], by simp [point], by simp [turns]⟩
  | succ j ih =>
    obtain ⟨v, hv, ht⟩ := ih
    refine ⟨w ++ v, fun t ↦ ?_, ?_⟩
    · rw [point_append, he, hv, add_sub_cancel_left, pow_succ', mul_assoc]
    · rw [turns_append, Pi.add_apply, zpow_add₀ (root_ne _), ht, pow_succ']

private theorem kernel_pair (hm : m ≠ 0) (hn : n ≠ 0) {x y : ℂ}
    (hx : x ^ m = 1) (hy : y ^ n = 1) (hne : x * y ≠ 1) (hp : (x * y) ^ p = 1) :
    Kernel m n (x ^ p) := by
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  have hr : IsPrimitiveRoot (root m) m := isPrimitiveRoot_factor hm
  have hs : IsPrimitiveRoot (root n) n := isPrimitiveRoot_factor hn
  obtain ⟨i, _, hi⟩ := hr.eq_pow_of_pow_eq_one hx
  obtain ⟨j, _, hj⟩ := hs.eq_pow_of_pow_eq_one hy
  let w : Word := [(false, i), (true, j)]
  have h₁ : root m ^ turns w false = x := by simp [w, turns, hi]
  have h₂ : root n ^ turns w true = y := by simp [w, turns, hj]
  let c := point m n w 0 / (1 - x * y)
  have hc : c * (1 - x * y) = point m n w 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  have he (t) : point m n w t = c + x * y * (t - c) := by
    have h := slope m n w t
    rw [h₁, h₂, ← hc] at h
    linear_combination h
  obtain ⟨v, hv, ht⟩ := iterate_word w c _ he p
  refine ⟨v, ?_, ht.trans (congrArg (· ^ p) h₁)⟩
  funext t
  rw [hv, hp, one_mul, add_sub_cancel, id_eq]

/-- Perturb two inverse factors on whichever disk admits a primitive
`p`th root. The resulting rotation repeated `p` times fixes the plane. -/
theorem kernel_prime_loop (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ m.lcm n) (hz : z ^ m.gcd n = 1) : Kernel m n (z ^ p) := by
  obtain ⟨hx, hy⟩ := pow_gcd_eq_one.mp hz
  have hne : z ≠ 0 := by rintro rfl; simp [hm] at hx
  have hr : IsPrimitiveRoot (root p) p := isPrimitiveRoot_factor hp.ne_zero
  have h := hr.ne_one hp.one_lt
  rcases hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul _ _)) with h₁ | h₂
  · have hf : (z * root p) ^ m = 1 := by
      rw [mul_pow, hx, (hr.pow_eq_one_iff_dvd _).mpr h₁, one_mul]
    have hg : z * root p * z⁻¹ = root p := by
      rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
    have hl := kernel_pair hm hn hf (show z⁻¹ ^ n = 1 by rw [inv_pow, hy, inv_one])
      (by rw [hg]; exact h) (show (z * root p * z⁻¹) ^ p = 1 by rw [hg, hr.pow_eq_one])
    rwa [mul_pow, hr.pow_eq_one, mul_one] at hl
  · have hf : (z⁻¹ * root p) ^ n = 1 := by
      rw [mul_pow, inv_pow, hy, inv_one, (hr.pow_eq_one_iff_dvd _).mpr h₂, one_mul]
    have hg : z * (z⁻¹ * root p) = root p := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    exact kernel_pair hm hn hx hf (by rw [hg]; exact h) (by rw [hg, hr.pow_eq_one])

private theorem two_primes {N : ℕ} (hN : 1 < N) (h : ¬ IsPrimePow N) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ∣ N ∧ q ∣ N ∧ p.Coprime q := by
  have hne : N.primeFactors.Nonempty := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hN.ne'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  have hgt : 1 < N.primeFactors.card :=
    lt_of_le_of_ne (Finset.card_pos.mpr hne) (fun e ↦
      h (isPrimePow_iff_card_primeFactors_eq_one.mpr e.symm))
  obtain ⟨p, hp, q, hq, he⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq, he', _⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨p, q, hp, hq, hd, he', (Nat.coprime_primes hp hq).mpr he⟩

theorem multiplicity_prime_power {k : ℕ} (hp : p.Prime) (hN : m.lcm n = p ^ (k + 1)) :
    multiplicity m n = m.gcd n / p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [multiplicity, hN, eval_one_cyclotomic_prime_pow, Int.natAbs_natCast]

theorem multiplicity_of_not_prime_power (hN : 1 < m.lcm n) (h : ¬ IsPrimePow (m.lcm n)) :
    multiplicity m n = m.gcd n := by
  have he {p : ℕ} (hp : p.Prime) (k : ℕ) : p ^ k ≠ m.lcm n := by
    intro hk
    have hk₀ : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; omega
    exact h ((isPrimePow_nat_iff _).mpr ⟨p, k, hp, Nat.pos_of_ne_zero hk₀, hk⟩)
  simp [multiplicity, eval_one_cyclotomic_not_prime_pow he]

private theorem lcm_gt (hm : 1 < m) (hn : 1 < n) : 1 < m.lcm n :=
  hm.trans_le (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left _ _))

private theorem dvd_gcd_of_power {k : ℕ} (hm : 1 < m) (hn : 1 < n) (hp : p.Prime)
    (hN : m.lcm n = p ^ (k + 1)) : p ∣ m.gcd n :=
  Nat.dvd_gcd (prime_dvd_order hp hm (hN ▸ Nat.dvd_lcm_left m n : m ∣ p ^ (k + 1)))
    (prime_dvd_order hp hn (hN ▸ Nat.dvd_lcm_right m n : n ∣ p ^ (k + 1)))

theorem multiplicity_ne_zero (hm : 1 < m) (hn : 1 < n) : multiplicity m n ≠ 0 := by
  have hg := Nat.gcd_pos_of_pos_left n (show 0 < m by omega)
  by_cases h : IsPrimePow (m.lcm n)
  · obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [multiplicity_prime_power hp he.symm, Nat.div_ne_zero_iff]
    exact ⟨hp.ne_zero, Nat.le_of_dvd hg (dvd_gcd_of_power hm hn hp he.symm)⟩
  · rw [multiplicity_of_not_prime_power (lcm_gt hm hn) h]
    exact hg.ne'

theorem ratio_multiplicity (hm : 1 < m) (hn : 1 < n) (e : point m n u = point m n v) :
    (root m ^ turns u false / root m ^ turns v false) ^ multiplicity m n = 1 := by
  by_cases h : IsPrimePow (m.lcm n)
  · obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [multiplicity_prime_power hp he.symm]
    exact ratio_prime_power hm hn hp he.symm e
  · rw [multiplicity_of_not_prime_power (lcm_gt hm hn) h]
    exact ratio_gcd (by omega) (by omega) e

/-- The kernel of the affine representation realizes exactly these left
phases. No active-domain hypothesis is imposed. -/
theorem kernel_iff (hm : 1 < m) (hn : 1 < n) :
    Kernel m n z ↔ z ^ multiplicity m n = 1 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [turns] using ratio_multiplicity (v := []) hm hn hw
  intro hz
  have hm₀ : m ≠ 0 := by omega
  have hn₀ : n ≠ 0 := by omega
  by_cases h : IsPrimePow (m.lcm n)
  · obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [multiplicity_prime_power hp he.symm] at hz
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hp.pos
    rw [← pow_mul, Nat.mul_div_cancel' (dvd_gcd_of_power hm hn hp he.symm)] at hz
    exact kernel_prime_loop hm₀ hn₀ hp (he ▸ dvd_pow_self p (by omega)) hz
  · rw [multiplicity_of_not_prime_power (lcm_gt hm hn) h] at hz
    obtain ⟨p, q, hp, hq, hd, he, hc⟩ := two_primes (lcm_gt hm hn) h
    have hz₀ : z ≠ 0 := by
      rintro rfl
      simp [Nat.gcd_ne_zero_left hm₀] at hz
    have hp' := kernel_prime_loop hm₀ hn₀ hp hd hz
    have hq' := kernel_prime_loop hm₀ hn₀ hq he hz
    have hres := (hp'.zpow (p.gcdA q)).mul (hq'.zpow (p.gcdB q))
    rw [← zpow_natCast, ← zpow_natCast z q, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz₀,
      ← Nat.gcd_eq_gcd_ab, hc.gcd_eq_one, zpow_natCast, pow_one] at hres
    exact hres

/-- At every affine frame the possible left phases form one full coset. -/
theorem ncard_residues (hm : 1 < m) (hn : 1 < n) (w : Word) :
    {z | ∃ u : Word, point m n u = point m n w ∧ root m ^ turns u false = z}.ncard =
      multiplicity m n := by
  let k := multiplicity m n
  have hk : k ≠ 0 := multiplicity_ne_zero hm hn
  let : NeZero k := ⟨hk⟩
  have hr : IsPrimitiveRoot (root k) k := isPrimitiveRoot_factor hk
  let t := root m ^ turns w false
  have ht : t ≠ 0 := zpow_ne_zero _ (root_ne _)
  let f (i : Fin k) := root k ^ (i : ℕ) * t
  have hi : Function.Injective f := fun i j he ↦
    Fin.ext (hr.pow_inj i.isLt j.isLt (mul_right_cancel₀ ht he))
  have he : {z | ∃ u : Word, point m n u = point m n w ∧ root m ^ turns u false = z} =
      Set.range f := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hi, he⟩ := hr.eq_pow_of_pow_eq_one (ratio_multiplicity hm hn hu)
      exact ⟨⟨i, hi⟩, (eq_div_iff ht).mp he⟩
    · rintro ⟨i, rfl⟩
      have hx : (root k ^ (i : ℕ)) ^ k = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hr.pow_eq_one, one_pow]
      obtain ⟨u, hu, ht'⟩ := (kernel_iff hm hn).mpr hx
      refine ⟨u ++ w, ?_, ?_⟩
      · funext y
        rw [point_append, hu, id_eq]
      · rw [turns_append, Pi.add_apply, zpow_add₀ (root_ne _), ht']
  rw [he, Set.ncard_range_of_injective hi, Nat.card_fin]

/-- The exact unrestricted residue count gives the block-length factor.
A given placement may visit fewer residues at each frame. -/
theorem Shortest.length_lt_exact (hs : Shortest m n w) (hm : 1 < m) (hn : 1 < n)
    (hd : d ≠ 0) (hw : ∀ z, point m n w z = z + d) :
    w.length < (frames m n w).ncard * multiplicity m n :=
  hs.length_lt_of_order (by omega) (by omega) hd hw (multiplicity_ne_zero hm hn)
    (ratio_multiplicity hm hn)

end TDCSG.CriticalRadius.Sturmian.SpellingReduction
