/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SingleRepeatGraph
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Prime exponents of the primitive zero-total reading
-/

@[expose] public section

namespace TDCSG.Physics.SingleRepeat

open TorsionSigned MixtureRecovery
open Tetrahedron (Colour)
open Tetrahedron.Colour

/-- The positive product before weighting by the common scale. -/
def product (a b : ℕ) : ℕ := a * b * (a + b)

/-- Half of the squared norm of the primitive zero-total triple. -/
def norm (a b : ℕ) : ℕ := a ^ 2 + a * b + b ^ 2

/-- The unsigned primitive reading with its common factor of two removed. -/
def form (a b : ℕ) : ℕ := product a b ^ 5 * norm a b

/-- Scale the triple with positive directions `a,b` and their negative sum. -/
def weights (a b : ℕ) (s : ℚ) : Colour → ℚ
  | row => s * a
  | column => s * b
  | difference => -(s * a + s * b)

@[simp]
theorem total_weights (a b : ℕ) (s : ℚ) : total (weights a b s) = 0 := by
  simp [total, weights]

theorem invariant_weights (a b : ℕ) (s : ℚ) :
    invariant (weights a b s) = -2 * s ^ 17 * (form a b : ℚ) := by
  simp [invariant, triple, energy, weights, form, product, norm]
  ring

/-- For a primitive direction, a prime belongs to at most one of the two factors. -/
theorem coprime_product_norm {a b : ℕ} (h : a.Coprime b) :
    (product a b).Coprime (norm a b) := by
  have ha : a.Coprime (norm a b) := by
    rw [show norm a b = b ^ 2 + a * (a + b) by unfold norm; ring,
      Nat.coprime_add_mul_left_right]
    exact h.pow_right 2
  have hb : b.Coprime (norm a b) := by
    rw [show norm a b = a ^ 2 + b * (a + b) by unfold norm; ring,
      Nat.coprime_add_mul_left_right]
    exact h.symm.pow_right 2
  have hc : (a + b).Coprime (norm a b) := by
    rw [show norm a b = b ^ 2 + (a + b) * a by unfold norm; ring,
      Nat.coprime_add_mul_left_right]
    exact ((Nat.coprime_add_self_left).mpr h).pow_right 2
  exact (ha.mul_left hb).mul_left hc

/-- The exponents at a prime in the two primitive factors cannot both be positive. -/
theorem factorization_product_or_norm_zero {a b : ℕ} (h : a.Coprime b) (p : ℕ) :
    (product a b).factorization p = 0 ∨ (norm a b).factorization p = 0 := by
  by_contra! hh
  have ht (n : ℕ) (hn : n.factorization p ≠ 0) : p.Prime ∧ p ∣ n := by
    have := mt (Nat.factorization_eq_zero_iff n p).mpr hn
    tauto
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, (ht _ hh.1).1, (ht _ hh.1).2, (ht _ hh.2).2⟩) (coprime_product_norm h)

private theorem form_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < form a b := by
  unfold form product norm
  positivity

/-- Equality after rational scaling is exactly equivalence modulo a
nonzero rational seventeenth power. -/
theorem scaled_collision_iff {a b c d : ℕ} :
    (∃ s t : ℚ, s ≠ 0 ∧ t ≠ 0 ∧ invariant (weights a b s) = invariant (weights c d t)) ↔
      ∃ q : ℚ, q ≠ 0 ∧ (form a b : ℚ) = q ^ 17 * (form c d : ℚ) := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    refine ⟨t / s, div_ne_zero ht hs, ?_⟩
    rw [invariant_weights, invariant_weights] at h
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hs)]
    linear_combination -h / 2
  · rintro ⟨q, hq, h⟩
    refine ⟨1, q, one_ne_zero, hq, ?_⟩
    rw [invariant_weights, invariant_weights, one_pow, mul_one, h]
    ring

private theorem form_factorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (form a b).factorization p =
      5 * (product a b).factorization p + (norm a b).factorization p := by
  have hP : product a b ≠ 0 := by unfold product; positivity
  have hQ : norm a b ≠ 0 := by unfold norm; positivity
  rw [form, Nat.factorization_mul (pow_ne_zero _ hP) hQ, Nat.factorization_pow]
  simp

/-- A rational scaling collision imposes a local congruence at every prime. -/
theorem factorization_modEq_of_scaled_collision {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {q : ℚ}
    (h : (form a b : ℚ) = q ^ 17 * (form c d : ℚ)) (p : ℕ) :
    5 * (product a b).factorization p + (norm a b).factorization p ≡
    5 * (product c d).factorization p + (norm c d).factorization p [MOD 17] := by
  have hq : 0 < q := by
    by_contra! hq
    have hpow := (show Odd (17 : ℕ) by decide).pow_nonpos hq
    have hf : (0 : ℚ) < form a b := by exact_mod_cast form_pos ha hb
    have hg : (0 : ℚ) ≤ form c d := by positivity
    rw [h] at hf
    exact (mul_nonpos_of_nonpos_of_nonneg hpow hg).not_gt hf
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  have hcast : (q.num.natAbs : ℚ) = q.num := by
    rw [Nat.cast_natAbs, abs_of_nonneg hn.le]
  have he : q.den ^ 17 * form a b = q.num.natAbs ^ 17 * form c d := by
    have hdq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hh := h
    nth_rw 1 [← Rat.num_div_den q] at hh
    rw [← hcast, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hdq)] at hh
    exact_mod_cast (mul_comm _ _).trans hh
  have hn' : q.num.natAbs ≠ 0 := by omega
  have hf := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_mul (pow_ne_zero _ q.den_ne_zero) (form_pos ha hb).ne',
    Nat.factorization_mul (pow_ne_zero _ hn') (form_pos hc hd).ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  rw [← form_factorization ha hb, ← form_factorization hc hd]
  unfold Nat.ModEq
  omega

/-- The prime exponents modulo seventeen determine the rational
seventeenth-power class of the reading. -/
theorem scaled_collision_iff_factorization_modEq {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∃ s t : ℚ, s ≠ 0 ∧ t ≠ 0 ∧ invariant (weights a b s) = invariant (weights c d t)) ↔
      ∀ p : ℕ, 5 * (product a b).factorization p + (norm a b).factorization p ≡
        5 * (product c d).factorization p + (norm c d).factorization p [MOD 17] := by
  rw [scaled_collision_iff]
  constructor
  · rintro ⟨q, _, h⟩ p
    exact factorization_modEq_of_scaled_collision ha hb hc hd h p
  · intro h
    let f (n : ℕ) := n.factorization.mapRange (· / 17) (by decide)
    let root (n : ℕ) := (f n).prod (· ^ ·)
    have hf (n : ℕ) : f n ≤ n.factorization :=
      fun p => Nat.div_le_self (n.factorization p) 17
    have hroot (n : ℕ) : (root n).factorization = f n :=
      Nat.factorization_prod_pow_eq_self_of_le_factorization (hf n)
    have hroot₀ {n : ℕ} (hn : n ≠ 0) : root n ≠ 0 := by
      intro he
      have hdvd : root n ∣ n := Nat.prod_pow_dvd_of_le_factorization (hf n)
      exact hn (by simpa [he] using hdvd)
    have hA := (form_pos ha hb).ne'
    have hB := (form_pos hc hd).ne'
    have hprod : form a b * root (form c d) ^ 17 = form c d * root (form a b) ^ 17 := by
      apply Nat.eq_of_factorization_eq
        (mul_ne_zero hA (pow_ne_zero _ (hroot₀ hB)))
        (mul_ne_zero hB (pow_ne_zero _ (hroot₀ hA)))
      intro p
      have hh := h p
      rw [← form_factorization ha hb, ← form_factorization hc hd] at hh
      simp only [Nat.factorization_mul hA (pow_ne_zero _ (hroot₀ hB)),
        Nat.factorization_mul hB (pow_ne_zero _ (hroot₀ hA)), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hroot, f, Finsupp.mapRange_apply]
      unfold Nat.ModEq at hh
      omega
    have hdA : (root (form a b) : ℚ) ≠ 0 := by exact_mod_cast hroot₀ hA
    have hdB : (root (form c d) : ℚ) ≠ 0 := by exact_mod_cast hroot₀ hB
    refine ⟨(root (form a b) : ℚ) / root (form c d), div_ne_zero hdA hdB, ?_⟩
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hdB), mul_comm (_ ^ 17)]
    exact_mod_cast hprod

/-- At the prime two, a primitive norm has zero exponent. -/
theorem factorization_norm_two {a b : ℕ} (h : a.Coprime b) : (norm a b).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have ht : (a : ZMod 2) ^ 2 + a * b + (b : ZMod 2) ^ 2 = 0 := by
    simpa [norm] using (ZMod.natCast_eq_zero_iff (norm a b) 2).mpr hd
  have hf : ∀ x y : ZMod 2, x ^ 2 + x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := hf _ _ ht
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨2, by decide, (ZMod.natCast_eq_zero_iff _ _).mp ha, (ZMod.natCast_eq_zero_iff _ _).mp hb⟩) h

/-- At the prime three, a primitive norm has exponent at most one. -/
theorem factorization_norm_three_le_one {a b : ℕ} (h : a.Coprime b) :
    (norm a b).factorization 3 ≤ 1 := by
  by_contra! hn
  have hp : Nat.Prime 3 := by decide
  have hd : 9 ∣ norm a b := by
    by_cases h0 : norm a b = 0
    · simp [h0]
    exact (hp.pow_dvd_iff_le_factorization h0).mpr hn
  have ht : (a : ZMod 9) ^ 2 + a * b + (b : ZMod 9) ^ 2 = 0 := by
    simpa [norm] using (ZMod.natCast_eq_zero_iff (norm a b) 9).mpr hd
  have hf : ∀ x y : ZMod 9, x ^ 2 + x * y + y ^ 2 = 0 → 3 * x = 0 ∧ 3 * y = 0 := by decide
  obtain ⟨ha, hb⟩ := hf _ _ ht
  have hva : 9 ∣ 3 * a := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast ha)
  have hvb : 9 ∣ 3 * b := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hb)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, hp, by omega, by omega⟩) h

/-- A sufficient local condition for decoding the two exponents separately.
The product exponent fits modulo seventeen, and for primes of the norm,
its small positive exponent occupies a different residue. -/
def Separated (a b : ℕ) : Prop :=
  ∀ p : ℕ, (product a b).factorization p < 17 ∧ (norm a b).factorization p < 5 ∧
    ((product a b).factorization p = 0 ∨
      5 ≤ (5 * (product a b).factorization p) % 17)

/-- Fourth-power-free product and fifth-power-free norm imply separation
of the exponents, regardless of the size of the primitive pair. -/
theorem separated_of_small_exponents {a b : ℕ}
    (hP : ∀ p : ℕ, (product a b).factorization p < 4)
    (hQ : ∀ p : ℕ, (norm a b).factorization p < 5) : Separated a b := by
  intro p
  specialize hP p
  refine ⟨by omega, hQ p, ?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem exponent_pair_eq {i j k l : ℕ}
    (hi : i < 17) (hj : j < 5) (hk : k < 17) (hl : l < 5) (hij : i = 0 ∨ j = 0)
    (hkl : k = 0 ∨ l = 0) (hi' : i = 0 ∨ 5 ≤ (5 * i) % 17)
    (hk' : k = 0 ∨ 5 ≤ (5 * k) % 17) (h : 5 * i + j ≡ 5 * k + l [MOD 17]) :
    i = k ∧ j = l := by
  rcases hij with rfl | rfl <;> rcases hkl with rfl | rfl
  · simp [Nat.ModEq, Nat.mod_eq_of_lt (show j < 17 by omega),
      Nat.mod_eq_of_lt (show l < 17 by omega)] at h
    simp [h]
  · simp [Nat.ModEq, Nat.mod_eq_of_lt (show j < 17 by omega)] at h
    omega
  · simp [Nat.ModEq, Nat.mod_eq_of_lt (show l < 17 by omega)] at h
    omega
  · have h' := h.mul_left 7
    simp only [Nat.add_zero, ← Nat.mul_assoc] at h'
    change (35 * i) % 17 = (35 * k) % 17 at h'
    have hm (n : ℕ) (hn : n < 17) : (35 * n) % 17 = n := by
      rw [show 35 * n = 17 * (2 * n) + n by omega, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hn]
    rw [hm i hi, hm k hk] at h'
    simp [h']

/-- With separated prime exponents, equality modulo rational
seventeenth powers already forces the two primitive factors to agree. -/
theorem factors_eq_of_separated {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d) (h₁ : Separated a b) (h₂ : Separated c d)
    {q : ℚ} (h : (form a b : ℚ) = q ^ 17 * (form c d : ℚ)) :
    product a b = product c d ∧ norm a b = norm c d := by
  have exponents (p : ℕ) := exponent_pair_eq (h₁ p).1 (h₁ p).2.1 (h₂ p).1 (h₂ p).2.1
    (factorization_product_or_norm_zero hab p) (factorization_product_or_norm_zero hcd p)
    (h₁ p).2.2 (h₂ p).2.2 (factorization_modEq_of_scaled_collision ha hb hc hd h p)
  exact ⟨Nat.eq_of_factorization_eq (by unfold product; positivity)
    (by unfold product; positivity) (fun p => (exponents p).1),
    Nat.eq_of_factorization_eq (by unfold norm; positivity) (by unfold norm; positivity)
      (fun p => (exponents p).2)⟩

end TDCSG.Physics.SingleRepeat
