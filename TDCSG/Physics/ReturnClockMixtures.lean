/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ReturnClockCoefficients
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The sign constraint on a nonnegative mixture

In a completely multiplicative real table with alternating block signs,
a nonnegative first block determines the values on units and kills the
nonunits. The bounded residue test then rejects the forbidden sizes
through sixty.
-/

@[expose] public section

namespace TDCSG.Physics.ReturnClock

/-- The unit residues represented in the lower half of a full period. -/
def LowerUnit (q k : ℕ) : Prop := k.Coprime (2 * q) ∧ k % (2 * q) < q

instance (q k : ℕ) : Decidable (LowerUnit q k) := inferInstanceAs
  (Decidable (k.Coprime (2 * q) ∧ k % (2 * q) < q))

private theorem period_of_alternating {q : ℕ} {c : ℕ → ℝ}
    (h : ∀ n, c (n + q) = -c n) : Function.Periodic c (2 * q) := by
  intro n
  rw [two_mul, ← Nat.add_assoc, h, h, neg_neg]

private theorem unit_value {N : ℕ} [NeZero N] {c : ℕ → ℝ} (hp : Function.Periodic c N)
    (h₁ : c 1 = 1) (hm : ∀ i j, c (i * j) = c i * c j)
    {r : ℕ} (hr : r.Coprime N) : c r = 1 ∨ c r = -1 := by
  let u := ZMod.unitOfCoprime r hr
  let d := Fintype.card (ZMod N)ˣ
  have hd : d ≠ 0 := Fintype.card_ne_zero
  have hu : u ^ d = 1 := pow_card_eq_one
  have hz : r ^ d ≡ 1 [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [u] using congrArg (Units.val : (ZMod N)ˣ → ZMod N) hu
  have hpow (k : ℕ) : c (r ^ k) = c r ^ k := by
    induction k with
    | zero => simpa using h₁
    | succ k ih => rw [pow_succ, hm, ih, pow_succ]
  have h : c r ^ d = 1 := by
    rw [← hpow, ← hp.map_mod_nat (r ^ d), hz, hp.map_mod_nat, h₁]
  exact ((pow_eq_one_iff_of_ne_zero hd).mp h).imp_right And.left

/-- An alternating, normalized, completely multiplicative real table with
nonnegative lower half is the sign of the lower-half unit set, extended
by zero. Its half-period is even. -/
theorem positive_table {q : ℕ} (hq : 2 ≤ q) {c : ℕ → ℝ} (h₁ : c 1 = 1)
    (hanti : ∀ n, c (n + q) = -c n) (hnonneg : ∀ n < q, 0 ≤ c n)
    (hmul : ∀ i j, c (i * j) = c i * c j) :
    Even q ∧ ∀ n, c n = if n.Coprime (2 * q) then if n % (2 * q) < q then 1 else -1 else 0 := by
  have hper := period_of_alternating hanti
  have htwo : c 2 = 0 := by
    have h := hmul 2 (1 + q)
    rw [Nat.mul_add, Nat.mul_one, hper, hanti, h₁] at h
    linarith
  have hqeven : Even q := by
    by_contra! h
    obtain ⟨k, hk⟩ := h
    have he := hmul 2 (k + 1)
    rw [htwo, zero_mul, show 2 * (k + 1) = 1 + q by omega, hanti, h₁] at he
    norm_num at he
  refine ⟨hqeven, fun n ↦ ?_⟩
  split_ifs with hn hr
  · have : NeZero (2 * q) := ⟨by omega⟩
    have hc := unit_value hper h₁ hmul hn
    have h := hnonneg _ hr
    rw [hper.map_mod_nat] at h
    rcases hc with hc | hc
    · exact hc
    · linarith
  · have : NeZero (2 * q) := ⟨by omega⟩
    have hc := unit_value hper h₁ hmul hn
    have hlt : n % (2 * q) - q < q := by
      have := Nat.mod_lt n (show 0 < 2 * q by omega)
      omega
    have hz : c n = -c (n % (2 * q) - q) := by
      rw [← hanti, Nat.sub_add_cancel (by omega : q ≤ n % (2 * q)), hper.map_mod_nat]
    have h := hnonneg _ hlt
    rcases hc with hc | hc
    · linarith
    · exact hc
  · have hg : n.gcd (2 * q) ≠ 1 := hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpn := hpd.trans (Nat.gcd_dvd_left n (2 * q))
    have hpq := hpd.trans (Nat.gcd_dvd_right n (2 * q))
    have hpzero : c p = 0 := by
      rcases hp.eq_two_or_odd' with h | ho
      · rwa [h]
      · obtain ⟨r, hqr⟩ := ((hp.dvd_mul.mp hpq).resolve_left
          (hp.coprime_iff_not_dvd.mp ho.coprime_two_right))
        have hr₂ : 2 ≤ r := by
          by_contra! hr₂
          interval_cases r
          · simp only [mul_zero] at hqr
            omega
          · simp only [mul_one] at hqr
            exact (Nat.not_even_iff_odd.mpr ho) (hqr ▸ hqeven)
        have hp₂ := hp.two_le
        have hrq : r + 1 < q := by
          have hpr : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp₂
          omega
        obtain ⟨k, hk⟩ := ho
        have hx : p * (q + (r + 1)) = p + (k + 1) * (2 * q) := by
          rw [hqr, hk]
          ring
        have hz : c (p * (q + (r + 1))) = c p := by
          rw [hx]
          exact hper.nat_mul (k + 1) p
        rw [hmul, Nat.add_comm q (r + 1), hanti] at hz
        have hpos := hnonneg _ hrq
        have he : c p * (1 + c (r + 1)) = 0 := by linear_combination -hz
        exact (mul_eq_zero.mp he).resolve_right (by positivity)
    obtain ⟨j, hj⟩ := hpn
    rw [hj, hmul, hpzero, zero_mul]

/-- Products of lower-half units stay in the lower half if the corresponding
positive table is completely multiplicative. -/
theorem lowerUnit_mul {q : ℕ} (hq : 2 ≤ q) {c : ℕ → ℝ} (h₁ : c 1 = 1)
    (hanti : ∀ n, c (n + q) = -c n) (hnonneg : ∀ n < q, 0 ≤ c n)
    (hmul : ∀ i j, c (i * j) = c i * c j) {i j : ℕ} (hi : LowerUnit q i) (hj : LowerUnit q j) :
    LowerUnit q (i * j) := by
  have ⟨_, ht⟩ := positive_table hq h₁ hanti hnonneg hmul
  have hc := hi.1.mul_left hj.1
  refine ⟨hc, ?_⟩
  by_contra hwrong
  have hprod := hmul i j
  rw [ht i, ht j, ht (i * j), ite_eq_left hi.1, ite_eq_left hj.1, ite_eq_left hc,
    ite_eq_left hi.2, ite_eq_left hj.2, ite_eq_right hwrong] at hprod
  norm_num at hprod

private def rejectedPair (q : ℕ) : ℕ × ℕ :=
  match q with
  | 8 => (3, 3)
  | 14 => (3, 5)
  | 16 => (3, 7)
  | 18 => (5, 5)
  | 20 => (3, 7)
  | 22 => (3, 9)
  | 24 => (5, 5)
  | 26 => (3, 9)
  | 28 => (3, 11)
  | 30 => (7, 7)
  | _ => (1, 1)

/-- Exact finite exhaustiveness check once the half-period is at most thirty. -/
theorem positive_table_bounded {q : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 30) {c : ℕ → ℝ}
    (h₁ : c 1 = 1) (hanti : ∀ n, c (n + q) = -c n) (hnonneg : ∀ n < q, 0 ≤ c n)
    (hmul : ∀ i j, c (i * j) = c i * c j) : q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 10 ∨ q = 12 := by
  have hfinite : ∀ x : Fin 31, 2 ≤ x.val → x.val % 2 = 0 →
      ¬ (x.val = 2 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 10 ∨ x.val = 12) →
      LowerUnit x.val (rejectedPair x.val).1 ∧ LowerUnit x.val (rejectedPair x.val).2 ∧
        ¬LowerUnit x.val ((rejectedPair x.val).1 * (rejectedPair x.val).2) := by decide
  by_contra hn
  obtain ⟨he, _⟩ := positive_table hq h₁ hanti hnonneg hmul
  have hm : q % 2 = 0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp he)
  obtain ⟨hi, hj, hbad⟩ := hfinite ⟨q, by omega⟩ hq hm hn
  exact hbad (lowerUnit_mul hq h₁ hanti hnonneg hmul hi hj)

end TDCSG.Physics.ReturnClock
