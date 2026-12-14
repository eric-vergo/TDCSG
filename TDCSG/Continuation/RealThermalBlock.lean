/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalOdd

/-!
# The block criterion for actual character values

A full period with its last entry removed has stride one. The odd entries of
an even period have stride two. Both share the same reflection identity.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {N M a b n s : ℕ} {x y : ℕ → ℂ}

/-- Keep the entries at `1, 1 + s, 1 + 2s, …`. -/
def sample (χ : DirichletCharacter ℂ N) (s i : ℕ) := χ (↑(s * i + 1 : ℕ))

/-- Character samples are normalized digit rows for any stride. -/
theorem sample_rows (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) (s : ℕ) :
    Rows (sample χ s) (sample ψ s) where
  left _ := Digit.mulChar _ _
  right _ := Digit.mulChar _ _
  first := by simp [sample]
  second := by simp [sample]

private theorem reflect (χ : DirichletCharacter ℂ N) (hp : N ∣ s * (n - 1) + 2)
    (i : ℕ) (hi : i < n) : sample χ s (n - 1 - i) = χ (-1) * sample χ s i := by
  rw [sample, sample, ← map_mul, neg_one_mul]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, show s * (n - 1 - i) + 1 + (s * i + 1) = s * (n - 1) + 2 by
    rw [show s * (n - 1 - i) + 1 + (s * i + 1) = s * (n - 1 - i) + s * i + 2 by omega,
      ← mul_add, Nat.sub_add_cancel (by omega)]]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hp

private theorem odd_products (χ : DirichletCharacter ℂ N) :
    sample χ 2 4 = sample χ 2 1 ^ 2 ∧ sample χ 2 13 = sample χ 2 1 ^ 3 ∧
      sample χ 2 7 = sample χ 2 1 * sample χ 2 2 := by
  unfold sample
  rw [← map_pow, ← map_pow, ← map_mul, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul]
  exact ⟨rfl, rfl, rfl⟩

private theorem square (χ : DirichletCharacter ℂ N) : sample χ 1 3 = sample χ 1 1 ^ 2 := by
  unfold sample
  rw [← map_pow, ← Nat.cast_pow]
  rfl

/-- A zero of either sampled block forces equality of traces throughout it. -/
theorem block_rigid (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ s * (n - 1) + 2) (hM : M ∣ s * (n - 1) + 2)
    (hn : 14 ≤ n) (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 3 ≤ b)
    (hs : s = 1 ∨ (s = 2 ∧ a = 1))
    (hz : block (diff (sample χ s) (sample ψ s)) ((a : ℂ) / b) n = 0) :
    ∀ i < n, tr (sample χ s i) = tr (sample ψ s i) := by
  obtain ⟨c, hf⟩ := exists_carry ha (by omega) hz
  have hu : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hv : ψ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hr := sample_rows χ ψ s
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hv.symm) with he | he
  · intro i hi
    apply sub_eq_zero.mp
    refine same hr.bounds hf ha hab hc hb hu ?_ i hi
    intro j hj
    rw [diff, reflect χ hN j hj, reflect ψ hM j hj, tr_sign hu, tr_sign hv, diff, ← he, mul_sub]
  exfalso
  obtain ⟨e, hm⟩ := mixed hr hf hc hu (by
    intro j hj
    rw [diff, reflect χ hN j hj, reflect ψ hM j hj, tr_sign hu, tr_sign hv, total, he]
    ring)
  have h₄ := hm.den (by omega) hb
  subst b
  rcases hs with rfl | ⟨rfl, rfl⟩
  · have ha' : a = 1 ∨ a = 3 := by
      by_contra hh
      have h₂ : a = 2 := by omega
      subst a
      exact absurd hc (by decide)
    rcases ha' with rfl | rfl
    · exact hm.quarter (by omega) (square χ) (square ψ)
    exact three_fourths hm (by omega) (square χ) (square ψ)
  obtain ⟨hx, hx', hp⟩ := odd_products χ
  obtain ⟨hy, hy', hq⟩ := odd_products ψ
  exact hm.odd_quarter hn hx hy hx' hy' hp hq

/-- Product tests force a common orientation. The square tests include zero
values, where equality of real parts alone cannot even detect support. -/
theorem orientation (h : ∀ i, tr (x i) = tr (y i))
    (hp : ∀ i j, tr (x i * x j) = tr (y i * y j)) :
    (∀ i, x i = y i) ∨ (∀ i, x i = conj (y i)) := by
  have he (i : ℕ) : x i = y i ∨ x i = conj (y i) := by
    have ht := h i
    have hs := hp i i
    rw [tr, tr] at ht
    rw [tr, tr, map_mul, map_mul] at hs
    rw [← sub_eq_zero, ← sub_eq_zero (a := x i) (b := conj (y i)), ← mul_eq_zero]
    linear_combination (x i - conj (x i) - y i - conj (y i)) * ht / 2 + hs / 2
  by_cases hx : ∀ i, x i = y i
  · exact Or.inl hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have hi' := (he i).resolve_left hi
  right
  intro j
  by_contra hj
  have hj' := (he j).resolve_right hj
  have ht := hp i j
  rw [tr, tr, map_mul, map_mul, hj', hi', starRingEnd_self_apply] at ht
  exact (mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hj)) (by
    rw [hi', hj']; linear_combination ht)

end

end TDCSG.Continuation.RealThermal
