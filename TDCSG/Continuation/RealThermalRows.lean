/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalCarry

/-!
# Reflection of real character traces

A common reflection sign gives two divisors of every first discrepancy. Opposite
signs turn the reverse recurrence into an equation on the sum of the traces.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {a b n : ℕ} {x y c e : ℕ → ℂ}

/-- The difference of the two real traces. -/
def diff (x y : ℕ → ℂ) (i : ℕ) : ℂ := tr (x i) - tr (y i)

/-- The sum of the two real traces. -/
def total (x y : ℕ → ℂ) (i : ℕ) : ℂ := tr (x i) + tr (y i)

/-- A pair of digit rows normalized at the start. -/
structure Rows (x y : ℕ → ℂ) : Prop where
  left : ∀ i, Digit (x i)
  right : ∀ i, Digit (y i)
  first : x 0 = 1
  second : y 0 = 1

/-- Trace differences satisfy all coefficient bounds. -/
theorem Rows.bounds (h : Rows x y) : Bounds (diff x y) where
  integral i := (tr_integral (h.left i)).sub (tr_integral (h.right i))
  real σ i := by
    rw [diff, map_sub, tr_map σ (h.left i), tr_map σ (h.right i), map_sub, tr_conj, tr_conj]
  norm σ i := by
    rw [diff, map_sub, tr_map σ (h.left i), tr_map σ (h.right i)]
    exact (norm_sub_le _ _).trans (by
      linarith [tr_norm (digit_map σ (h.left i)), tr_norm (digit_map σ (h.right i))])

/-- The sum and difference share a single bound of four. -/
theorem diamond {u v : ℂ} (hu : Digit u) (hv : Digit v) :
    ‖tr u - tr v‖ + ‖tr u + tr v‖ ≤ 4 := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (tr_conj u)
  obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.mp (tr_conj v)
  have h := tr_norm hu
  have h' := tr_norm hv
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_le] at h
  rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_le] at h'
  rw [hr, hs, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total 0 (r - s) with hp | hp <;> first | rw [abs_of_nonneg hp] | rw [abs_of_nonpos hp]
  all_goals
    rcases le_total 0 (r + s) with h₁ | h₁
    · rw [abs_of_nonneg h₁]; linarith
    · rw [abs_of_nonpos h₁]; linarith

/-- Same-sign reflection precludes any first discrepancy for denominators at least three. -/
theorem same {ε : ℂ} (hd : Bounds x) (h : Carry x c a b n) (ha : 0 < a)
    (hab : a < b) (hc : a.Coprime b) (hb : 3 ≤ b) (hε : ε ^ 2 = 1)
    (hr : ∀ i < n, x (n - 1 - i) = ε * x i) : ∀ i < n, x i = 0 := by
  have hi := h.integral hd hc
  have he : IsIntegral ℤ ε := .of_pow (by decide : 0 < 2) (by rw [hε]; exact isIntegral_one)
  suffices hz : ∀ i ≤ n, c i = 0 ∧ c (n - i) = 0 by
    intro i hil
    rw [h.step i hil, (hz i hil.le).1, (hz (i + 1) hil).1]; ring
  intro i hil
  induction i with
  | zero => simpa using And.intro h.start h.stop
  | succ i ih =>
    obtain ⟨hf, hr'⟩ := ih (by omega)
    have hd' : x i = -((a : ℂ) * c (i + 1)) := by rw [h.step i hil, hf]; ring
    have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he' := hr i hil
    rw [h.step _ (by omega), show n - 1 - i + 1 = n - i by omega, hr', mul_zero,
      sub_zero, show n - 1 - i = n - (i + 1) by omega] at he'
    have hdiv : IsIntegral ℤ (c (i + 1) / b) := by
      apply bezout hc
      · rw [show (a : ℂ) * (c (i + 1) / b) = -(ε * c (n - (i + 1))) by
          rw [hd'] at he'
          field_simp
          linear_combination ε * he' - (a : ℂ) * c (i + 1) * hε]
        exact (he.mul (hi _ (by omega))).neg
      rw [mul_div_cancel₀ _ hb']
      exact hi _ hil
    have hn : c (i + 1) = 0 := by
      have hz := small hdiv fun σ ↦ by
        rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
        have hl : (3 : ℝ) ≤ b := by exact_mod_cast hb
        apply (div_lt_one (by linarith : (0 : ℝ) < b)).mpr
        by_cases ho : a = 1
        · subst a
          have ht := h.norm hd hab σ (i + 1) hil
          rw [Nat.cast_one] at ht
          nlinarith [norm_nonneg (σ (c (i + 1)))]
        have ht := hd.norm σ i
        rw [hd', map_neg, norm_neg, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at ht
        have h₂ : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
        nlinarith [norm_nonneg (σ (c (i + 1)))]
      exact (div_eq_zero_iff.mp hz).resolve_right hb'
    rw [hd', hn, mul_zero, neg_zero, mul_zero] at he'
    exact ⟨hn, (mul_eq_zero.mp he').resolve_left hb'⟩

/-- Carries in opposite directions with the reverse sign absorbed. -/
structure Mixed (x y c e : ℕ → ℂ) (a b n : ℕ) : Prop extends Rows x y where
  forward : Carry (diff x y) c a b n
  start : e 0 = 0
  backward : ∀ i < n, total x y i = b * e (i + 1) - a * e i
  integral : ∀ i ≤ n, IsIntegral ℤ (e i)
  reflected : ∀ i ≤ n, e i ^ 2 = c (n - i) ^ 2

/-- Opposite reflection signs identify the reverse recurrence with the trace sum. -/
theorem mixed {ε : ℂ} (h : Rows x y) (hf : Carry (diff x y) c a b n)
    (hc : a.Coprime b) (hε : ε ^ 2 = 1) (hr : ∀ i < n, diff x y (n - 1 - i) = ε * total x y i) :
    ∃ e, Mixed x y c e a b n := by
  refine ⟨fun i ↦ ε * c (n - i), h, hf, by simp [hf.stop], ?_, ?_, ?_⟩
  · intro i hi
    have he := hr i hi
    rw [hf.step _ (by omega), show n - 1 - i + 1 = n - i by omega,
      show n - 1 - i = n - (i + 1) by omega] at he
    linear_combination -ε * he - total x y i * hε
  · intro i hi
    have he : IsIntegral ℤ ε := .of_pow (by decide : 0 < 2) (by rw [hε]; exact isIntegral_one)
    exact he.mul (hf.integral h.bounds hc _ (by omega))
  · intro i hi
    rw [mul_pow, hε, one_mul]

/-- The first reversed step forces the reduced denominator to be four. -/
theorem Mixed.den (h : Mixed x y c e a b n) (hn : 0 < n) (hb : 3 ≤ b) : b = 4 := by
  have he := h.backward 0 hn
  rw [total, h.first, h.second, tr_one, h.start, mul_zero, sub_zero] at he
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have aux (σ : ℂ →+* ℂ) : (b : ℂ) * σ (e 1) = 4 := by
    simpa [map_ofNat] using (show σ ((b : ℂ) * e 1) = σ 4 by rw [← he]; norm_num)
  by_cases h₃ : b = 3
  · subst b
    have hz := small ((h.integral 1 hn).sub isIntegral_one) fun σ ↦ by
      have ha := aux σ
      norm_num at ha
      rw [map_sub, map_one, show σ (e 1) - 1 = 1 / 3 by linear_combination ha / 3]
      norm_num
    norm_num [sub_eq_zero.mp hz] at he
  by_contra h₄
  have hz := small (h.integral 1 hn) fun σ ↦ by
    have ha := congrArg norm (aux σ)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat] at ha
    have ht : (5 : ℝ) ≤ b := by exact_mod_cast (show 5 ≤ b by omega)
    nlinarith [norm_nonneg (σ (e 1))]
  norm_num [hz] at he

end

end TDCSG.Continuation.RealThermal
