/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumBasic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Int.GCD

/-!
# Periods of completely multiplicative finite exponential sequences

Powering by a suitable prime permutes the support and forces every frequency to be a root of
unity. The orders give the least period. Its prime divisors are precisely the primes where the
sequence vanishes.
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset

variable {s : Finset ℂ} {c : ℂ → ℂ} {a : ℕ → ℂ}

private theorem grouped_pow {b : ℕ} {z : ℂ} (hb : Set.InjOn (fun z : ℂ ↦ z ^ b) s) (hz : z ∈ s) :
    grouped s c b (z ^ b) = c z := by
  classical
  unfold grouped
  have : s.filter (fun x : ℂ ↦ x ^ b = z ^ b) = {z} := by
    ext x
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hx, he⟩ ↦ hb hx hz he, fun h ↦ by subst x; exact ⟨hz, rfl⟩⟩
  rw [this, sum_singleton]

private theorem powered_coeff_eq (hs : 0 ∉ s) (h : Complete (moment s c))
    {b : ℕ} (hb : 0 < b) : ∀ z : ℂ,
    (if z ∈ s.image (fun x ↦ x ^ b) then grouped s c b z else 0) =
      (if z ∈ s then moment s c b * c z else 0) := by
  classical
  let t := s.image fun z ↦ z ^ b
  have ht : 0 ∉ t := by simpa [t, mem_image, pow_eq_zero_iff', hb.ne'] using hs
  refine coeff_eq_of_moment_eq (s := t) (c := grouped s c b)
    (t := s) (d := fun z ↦ moment s c b * c z) ht hs ?_
  intro n
  rw [show moment t (grouped s c b) (n + 1) = _ from moment_pow ..]
  have hm := h.2 (b - 1) n
  rw [Nat.sub_add_cancel hb] at hm
  simpa [moment, mul_sum, mul_assoc] using hm

/-- An injective power map at a positive index preserves the occupied support. -/
theorem pow_image_eq (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0) (h : Complete (moment s c))
    {b : ℕ} (hb : 0 < b) (hi : Set.InjOn (fun z : ℂ ↦ z ^ b) s) :
    s.image (fun z ↦ z ^ b) = s := by
  classical
  let t := s.image fun z ↦ z ^ b
  have hcoef := powered_coeff_eq hs h hb
  have ht' (z : ℂ) (hz : z ∈ t) : grouped s c b z ≠ 0 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    simpa [grouped_pow hi hx] using hc x hx
  have hsub : t ⊆ s := fun z hz ↦ by
    by_contra hzs
    have hz' : z ∈ s.image (fun x ↦ x ^ b) := hz
    simpa [hz', hzs, ht' z hz] using hcoef z
  exact eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hi])

/-- The weight at an occupied frequency transforms by multiplication after an injective power. -/
theorem coeff_pow_eq (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0) (h : Complete (moment s c))
    {b : ℕ} (hb : 0 < b) (hi : Set.InjOn (fun z : ℂ ↦ z ^ b) s) {z : ℂ} (hz : z ∈ s) :
    c z = moment s c b * c (z ^ b) := by
  classical
  have hm : z ^ b ∈ s.image (fun x ↦ x ^ b) := mem_image_of_mem _ hz
  have hm' : z ^ b ∈ s := pow_image_eq hs hc h hb hi ▸ hm
  simpa [hm, hm', grouped_pow hi hz] using powered_coeff_eq hs h hb (z ^ b)

/-- All occupied frequencies in a completely multiplicative finite table have finite order. -/
theorem isOfFinOrder (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0) (h : Complete (moment s c))
    {z : ℂ} (hz : z ∈ s) : IsOfFinOrder z := by
  classical
  let B := (s ×ˢ s).sup fun xy ↦ orderOf (xy.1 / xy.2)
  obtain ⟨b, hb, hprime⟩ := Nat.exists_infinite_primes (B + 2)
  have hi : Set.InjOn (fun x : ℂ ↦ x ^ b) s := by
    intro x hx y hy he
    change x ^ b = y ^ b at he
    have hy' : y ≠ 0 := fun e ↦ hs (e ▸ hy)
    have hord : orderOf (x / y) ∣ b := orderOf_dvd_iff_pow_eq_one.mpr <| by
      rw [div_pow, he, div_self (pow_ne_zero _ hy')]
    have hle : orderOf (x / y) ≤ B :=
      le_sup (f := fun xy : ℂ × ℂ ↦ orderOf (xy.1 / xy.2))
        (b := (x, y)) (mem_product.mpr ⟨hx, hy⟩)
    rcases (Nat.dvd_prime hprime).mp hord with h₁ | heq
    · exact (div_eq_one_iff_eq hy').mp (orderOf_eq_one_iff.mp h₁)
    · omega
  have hperm := pow_image_eq hs hc h hprime.pos hi
  have hmem (n : ℕ) : z ^ b ^ n ∈ s := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ, pow_mul, ← hperm]
      exact mem_image_of_mem _ ih
  let f (n : ℕ) : s := ⟨z ^ b ^ n, hmem n⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : z ^ b ^ m = z ^ b ^ n := congrArg Subtype.val he
  have hex {i j : ℕ} (hij : i < j) (hij' : z ^ b ^ i = z ^ b ^ j) : IsOfFinOrder z := by
    have hpow : b ^ i < b ^ j := (pow_lt_pow_right₀ hprime.one_lt hij)
    have hz' : z ≠ 0 := fun e ↦ hs (e ▸ hz)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨b ^ j - b ^ i, Nat.sub_pos_of_lt hpow, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (b ^ i) hz')
    rw [← pow_add, Nat.add_sub_of_le hpow.le, mul_one, hij']
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hex hlt he'
  · exact hex hlt he'.symm

/-- A period is exactly an exponent that kills every occupied frequency. -/
theorem periodic_iff (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0) (q : ℕ) :
    Function.Periodic (moment s c) q ↔ ∀ z ∈ s, z ^ q = 1 := by
  classical
  have key (n : ℕ) : moment s (fun z ↦ c z * (z ^ q - 1)) n =
      moment s c (n + q) - moment s c n := by
    unfold moment
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [pow_add]
    ring
  refine ⟨fun h z hz ↦ ?_, fun h n ↦ ?_⟩
  · have he := coeff_eq_zero (c := fun z ↦ c z * (z ^ q - 1)) hs
      (fun n _ ↦ by rw [key, h, sub_self]) z hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hc z hz))
  · apply sub_eq_zero.mp
    rw [← key]
    exact sum_eq_zero fun z hz ↦ by simp [h z hz]

/-- The least positive period, when the frequency orders are finite. -/
noncomputable def period (s : Finset ℂ) : ℕ := s.lcm orderOf

theorem periodic_iff_period_dvd (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0) (q : ℕ) :
    Function.Periodic (moment s c) q ↔ period s ∣ q := by
  rw [periodic_iff hs hc, period, Finset.lcm_dvd_iff]
  simp only [orderOf_dvd_iff_pow_eq_one]

theorem period_pos (h : ∀ z ∈ s, IsOfFinOrder z) : 0 < period s := by
  simpa [period, Nat.pos_iff_ne_zero] using (Finset.lcm_ne_zero_iff.mpr
    (fun z hz ↦ (h z hz).orderOf_pos.ne') : s.lcm orderOf ≠ 0)

/-- A positive period allows multiplication to extend to all natural indices. -/
theorem Complete.mul (h : Complete a) {q : ℕ} (hq : 0 < q) (hp : Function.Periodic a q)
    (m n : ℕ) : a (m * n) = a m * a n := by
  have hm := h.2 (m + q - 1) (n + q - 1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega), hp m, hp n] at hm
  rwa [← hp.map_mod_nat ((m + q) * (n + q)), Nat.mul_mod, Nat.add_mod_right, Nat.add_mod_right,
    ← Nat.mul_mod, hp.map_mod_nat] at hm

/-- An index coprime to a positive period has a unit value. -/
theorem Complete.ne_zero_of_coprime (h : Complete a) {q b : ℕ} (hq : 0 < q)
    (hp : Function.Periodic a q) (hb : b.Coprime q) : a b ≠ 0 := by
  obtain ⟨k, -, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hb hq.ne'
  have hv := congrArg a hmod
  rw [hp.map_mod_nat, hp.map_mod_nat, h.1, h.mul hq hp] at hv
  exact fun he ↦ by simp [he] at hv

/-- If an index divides a positive period and has nonzero value, it can be removed from it. -/
theorem Complete.periodic_div_of_ne_zero (h : Complete a) {q b : ℕ} (hq : 0 < q)
    (hp : Function.Periodic a q) (hb : b ∣ q) (hn : a b ≠ 0) :
    Function.Periodic a (q / b) := by
  intro n
  apply mul_left_cancel₀ hn
  rw [← h.mul hq hp, ← h.mul hq hp, Nat.mul_add, Nat.mul_div_cancel' hb, hp]

/-- At a divisor of the least period greater than one the sequence vanishes. -/
theorem moment_eq_zero_of_dvd_period (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (h : Complete (moment s c)) {b : ℕ} (hb : b ∣ period s) (hb' : 1 < b) :
    moment s c b = 0 := by
  by_contra hn
  have hq := period_pos fun z hz ↦ isOfFinOrder hs hc h hz
  have hp := (periodic_iff_period_dvd hs hc _).mpr dvd_rfl
  have hdiv := (periodic_iff_period_dvd hs hc _).mp (h.periodic_div_of_ne_zero hq hp hb hn)
  have hlt := Nat.div_lt_self hq hb'
  have hpos := Nat.div_pos (Nat.le_of_dvd hq hb) (by omega)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hdiv)

end TDCSG.Continuation.MultiplicativeSpectrum
