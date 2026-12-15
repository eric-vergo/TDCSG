/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPoles
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Which strides separate Mahler chain heads?
-/

@[expose] public section

open Polynomial Set

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {a b d j m n q : ℕ}

/-- No prime factor of the stride is a perfect-power exponent of the base. -/
def Good (b d : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ d → ¬∃ a : ℕ, b = a ^ q

/-- The arithmetic condition can be checked on prime valuations. -/
theorem good_iff_factorization (hb : 2 ≤ b) :
    Good b d ↔ ∀ q : ℕ, q.Prime → q ∣ d → ∃ p, ¬q ∣ b.factorization p := by
  constructor
  · intro h q hq hqd
    by_contra! hd
    apply h q hq hqd
    refine ⟨b.factorization.prod (fun p v ↦ p ^ (v / q)), ?_⟩
    refine (Nat.prod_factorization_pow_eq_self (by omega : b ≠ 0)).symm.trans ?_
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, Nat.div_mul_cancel (hd p)]
  · rintro h q hq hqd ⟨a, rfl⟩
    obtain ⟨p, hp⟩ := h q hq hqd
    apply hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

private theorem dvd_of_dvd_valuations (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hv : ∀ p, d ∣ j * b.factorization p) : d ∣ j := by
  have h₁ := Nat.gcd_dvd_left d j
  have h₂ := Nat.gcd_dvd_right d j
  have h₃ := Nat.gcd_pos_of_pos_left j hd
  by_cases he : d / d.gcd j = 1
  · rwa [← Nat.mul_div_cancel' h₁, he, mul_one]
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨p, hp⟩ := (good_iff_factorization hb).mp hg q hq
    (hqd.trans (Nat.div_dvd_of_dvd h₁))
  exfalso
  apply hp
  apply hqd.trans
  apply (Nat.coprime_div_gcd_div_gcd h₃).dvd_of_dvd_mul_left
  rw [← Nat.mul_dvd_mul_iff_left h₃, ← mul_assoc, Nat.mul_div_cancel' h₁,
    Nat.mul_div_cancel' h₂]
  exact hv p

private theorem eq_of_collision (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hm : 0 < m) (hn : ¬ b ∣ n) (h : m ^ d * b ^ j = n ^ d) : m = n := by
  have hv (p : ℕ) : d ∣ j * b.factorization p := by
    have he := congrArg (fun x : ℕ ↦ x.factorization p) h
    simp only [Nat.factorization_mul (pow_ne_zero d hm.ne') (pow_ne_zero j (by omega : b ≠ 0)),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
    rw [Nat.dvd_add_iff_right (dvd_mul_right d (m.factorization p)), he]
    exact dvd_mul_right _ _
  obtain ⟨e, rfl⟩ := dvd_of_dvd_valuations hb hd hg hv
  rw [mul_comm d e, pow_mul, ← mul_pow, Nat.pow_left_inj hd.ne'] at h
  cases e with
  | zero => simpa using h
  | succ e =>
    exfalso
    apply hn
    rw [← h, pow_succ, ← mul_assoc]
    exact dvd_mul_left _ _

theorem root_bounds (hb : 2 ≤ b) (hq : q.Prime) (he : b = a ^ q) : 1 < a ∧ a < b := by
  have ha : 1 < a := by
    by_contra! h
    have := Nat.pow_le_pow_left h q
    rw [one_pow, ← he] at this
    omega
  exact ⟨ha, by simpa [← he] using Nat.pow_lt_pow_right ha hq.one_lt⟩

/-- On all positive exponents not divisible by the base, the sampled nodes separate
the heads exactly for good positive strides. -/
theorem good_iff_injOn (hb : 2 ≤ b) (hd : 0 < d) :
    Good b d ↔ InjOn (fun m : ℕ ↦ node b m ^ d) {m | ¬b ∣ m} := by
  constructor
  · intro hg m hm n hn he
    have hm' : 0 < m := Nat.pos_of_ne_zero fun e ↦ hm (e ▸ dvd_zero _)
    have hn' : 0 < n := Nat.pos_of_ne_zero fun e ↦ hn (e ▸ dvd_zero _)
    change term m (mode b 1) ^ d = term n (mode b 1) ^ d at he
    rw [← term_pow, ← term_pow] at he
    obtain ⟨j, h | h⟩ := (node_eq_iff hb (pow_pos hm' d) (pow_pos hn' d)).mp he
    · exact eq_of_collision hb hd hg hm' hn h
    · exact (eq_of_collision hb hd hg hn' hm h).symm
  · rintro hi q hq ⟨r, rfl⟩ ⟨a, he⟩
    obtain ⟨ha, hab⟩ := root_bounds hb hq he
    apply ha.ne
    apply hi (Nat.not_dvd_of_pos_of_lt one_pos hb) (Nat.not_dvd_of_pos_of_lt (by omega) hab)
    simp only [node, pow_mul, ← term_pow a q, ← he, term_mode hb, one_pow]
    simp [term]

end TDCSG.Continuation.Mahler.Poles.Stride
