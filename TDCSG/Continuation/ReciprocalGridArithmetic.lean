/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReciprocalGridSine
public import TDCSG.Physics.ReturnClockMixtures

/-!
# Coprime multiplication and the six-bin sine equation

The restriction of a periodic multiplicative table to the units multiplies
without any coprimality restriction. Its extension by zero gives the same
size obstruction as a completely multiplicative clock. At period twelve
that extension differs from the reciprocal table at odd multiples of three.
-/

@[expose] public section

open Real Finset TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

/-- Multiplication on coprime arguments. The normalization is stated separately. -/
def CoprimeMul (c : ℕ → ℝ) : Prop := ∀ i j : ℕ, i.Coprime j → c (i * j) = c i * c j

/-- Kill the nonunits modulo `N`. -/
def unitsOnly (N : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ := if n.Coprime N then c n else 0

/-- Conductor-four character in the single-cut convention. -/
def chi (n : ℕ) : ℝ := singleCoefficient 2 n

/-- The normalized period-twelve table, with a nonzero value at three. -/
def twelve (n : ℕ) : ℝ := chi n * (if 3 ∣ n then 1 - √3 else 1)

variable {N q i : ℕ} {c : ℕ → ℝ}

/-- Lift the second argument to be coprime to the first. Only the first
argument needs to be a unit. -/
theorem CoprimeMul.unit_mul (hm : CoprimeMul c) (hp : Function.Periodic c N)
    (hi : i.Coprime N) (j : ℕ) : c (i * j) = c i * c j := by
  obtain ⟨k, hk, hj⟩ := Nat.chineseRemainder hi 1 j
  have hc : k.Coprime i := Nat.coprime_of_mul_modEq_one 1 (by simpa using hk)
  have hv {x y : ℕ} (h : x ≡ y [MOD N]) : c x = c y := by
    rw [← hp.map_mod_nat x, h, hp.map_mod_nat]
  rw [← hv (hj.mul_left i), hm i k hc.symm, hv hj]

theorem CoprimeMul.unitsOnly_mul (hm : CoprimeMul c) (hp : Function.Periodic c N) (i j : ℕ) :
    unitsOnly N c (i * j) = unitsOnly N c i * unitsOnly N c j := by
  unfold unitsOnly
  simp only [Nat.coprime_mul_iff_left]
  split_ifs with h hi hj <;> first | exact hm.unit_mul hp h.1 j | simp_all

private theorem period (ha : ∀ n, c (n + q) = -c n) : Function.Periodic c (2 * q) := by
  intro n
  rw [two_mul, ← Nat.add_assoc, ha, ha, neg_neg]

private theorem unitsOnly_add (he : Even q) (ha : ∀ n, c (n + q) = -c n) (n : ℕ) :
    unitsOnly (2 * q) c (n + q) = -unitsOnly (2 * q) c n := by
  have hu (j : ℕ) : j.Coprime (2 * q) ↔ j.Coprime q := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun hj ↦ ⟨hj.of_dvd_right (even_iff_two_dvd.mp he), hj⟩⟩
  simp only [unitsOnly, hu, Nat.coprime_add_self_left, ha]
  split <;> simp

private theorem unitsOnly_nonneg (hn : ∀ n < q, 0 ≤ c n) (n : ℕ) (h : n < q) :
    0 ≤ unitsOnly (2 * q) c n := by
  unfold unitsOnly
  split
  · exact hn n h
  · exact le_rfl

/-- Even without complete multiplication, the values on units have forced signs. -/
theorem CoprimeMul.unit_sign (hm : CoprimeMul c) (hq : 2 ≤ q) (he : Even q)
    (h₁ : c 1 = 1) (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n)
    (hi : i.Coprime (2 * q)) :
    c i = if i % (2 * q) < q then 1 else -1 := by
  have ht := (positive_table hq (by simp [unitsOnly, h₁]) (unitsOnly_add he ha)
    (unitsOnly_nonneg hn) (hm.unitsOnly_mul (period ha))).2 i
  simpa only [unitsOnly, ite_eq_left hi] using ht

/-- Bounded classification of possible grid sizes under coprime multiplication. -/
theorem CoprimeMul.bounded (hm : CoprimeMul c) (hq : 2 ≤ q) (hb : q ≤ 30) (he : Even q)
    (h₁ : c 1 = 1) (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n) :
    q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 10 ∨ q = 12 :=
  positive_table_bounded hq hb (by simp [unitsOnly, h₁]) (unitsOnly_add he ha)
    (unitsOnly_nonneg hn) (hm.unitsOnly_mul (period ha))

/-- At eight bins a single coprime pair defeats every normalized real table. -/
theorem eight_not_coprime (h₁ : c 1 = 1) (ha : ∀ n, c (n + 8) = -c n) :
    ¬CoprimeMul c := by
  intro hm
  have h := hm 3 19 (by decide)
  have hp := period ha
  have h₉ : c (3 * 19) = c 9 := hp.nat_mul 3 9
  have h₃ : c 19 = c 3 := hp 3
  rw [h₉, h₃, show 9 = 1 + 8 by decide, ha, h₁] at h
  nlinarith [sq_nonneg (c 3)]

theorem chi_mul (i j : ℕ) : chi (i * j) = chi i * chi j := by
  have hm := (singleCoefficient_mul_iff (q := 2) le_rfl).mpr (Or.inl rfl)
  simp only [chi, hm, Int.cast_mul]

/-- The finite factor at three as a coefficient identity. -/
theorem twelve_factor (n : ℕ) :
    twelve n = chi n + (if 3 ∣ n then √3 * chi (n / 3) else 0) := by
  unfold twelve
  split
  next h =>
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (by decide : 0 < 3), chi_mul,
      show chi 3 = -1 by norm_num [chi, singleCoefficient, alternating]]
    ring
  · ring

theorem twelve_coprime : CoprimeMul twelve := by
  intro i j hij
  have hn : ¬(3 ∣ i ∧ 3 ∣ j) := fun h ↦ by
    have hf : Nat.Coprime 3 3 := (hij.of_dvd_left h.1).of_dvd_right h.2
    exact (by decide : ¬Nat.Coprime 3 3) hf
  unfold twelve
  simp only [chi_mul, Nat.prime_three.dvd_mul]
  split_ifs <;> first | tauto | ring

theorem twelve_not_complete : twelve 9 ≠ twelve 3 * twelve 3 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp := sqrt_nonneg (3 : ℝ)
  norm_num [twelve, chi, singleCoefficient, alternating]
  nlinarith

private theorem row_zero (b : ℕ → ℝ) :
    ∑ j ∈ range 3, b j * wave 3 0 j = b 0 / 2 + b 1 + b 2 / 2 := by
  norm_num [sum_range_succ, wave]
  rw [show 3 * π / 6 = π / 2 by ring, sin_pi_div_two,
    show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]
  ring

private theorem row_one (b : ℕ → ℝ) :
    ∑ j ∈ range 3, b j * wave 3 1 j = b 0 - b 1 + b 2 := by
  norm_num [sum_range_succ, wave]
  rw [show 3 * π / 6 = π / 2 by ring, sin_pi_div_two,
    show 9 * π / 6 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two,
    show 15 * π / 6 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two]
  ring

private theorem row_two (b : ℕ → ℝ) :
    ∑ j ∈ range 3, b j * wave 3 2 j = b 0 / 2 + b 1 + b 2 / 2 := by
  norm_num [sum_range_succ, wave]
  rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six,
    show 15 * π / 6 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two,
    show 25 * π / 6 = π / 6 + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi,
    sin_pi_div_six]
  ring

/-- The six-bin sine equation forces the exceptional relative mass. -/
theorem fixed_three_iff (b : ℕ → ℝ) :
    Fixed 3 b ↔ b 2 = b 0 ∧ b 1 = (√3 - 1) * b 0 := by
  constructor
  · intro h
    have h₀ := h 0 (by decide)
    have h₂ := h 2 (by decide)
    rw [row_zero] at h₀
    rw [row_two] at h₂
    have he := mul_left_cancel₀ (by positivity : √(↑(3 : ℕ) : ℝ) ≠ 0) (h₂.symm.trans h₀)
    rw [he] at h₀
    push_cast at h₀
    exact ⟨he, by linarith⟩
  · rintro ⟨he, hm⟩ i hi
    interval_cases i
    · rw [row_zero, he, hm]
      push_cast
      ring
    · rw [row_one, he, hm]
      push_cast
      linear_combination -b 0 * sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    · rw [row_two, he, hm]
      push_cast
      ring

theorem twelve_add (n : ℕ) : twelve (n + 6) = -twelve n := by
  have hc : chi (n + 6) = -chi n := by
    have hp : Function.Periodic (singleCoefficient 2) 4 := alternating_periodic _ _
    have ha : singleCoefficient 2 (n + 2) = -singleCoefficient 2 n :=
      alternating_add (by decide) _ _
    rw [chi, chi, show n + 6 = n + 2 + 4 by omega, hp, ha, Int.cast_neg]
  have hd : 3 ∣ n + 6 ↔ 3 ∣ n := by omega
  simp only [twelve, hc, hd, neg_mul]

theorem twelve_even (n : ℕ) : twelve (2 * n) = 0 := by
  rw [twelve, chi_mul, show chi 2 = 0 by norm_num [chi, singleCoefficient, alternating],
    zero_mul, zero_mul]

/-- Normalization, the vanishing even entries and antiperiodicity extend
the finite sine calculation to a classification of the full sequence. -/
theorem six_bins_iff (h₁ : c 1 = 1) (ha : ∀ n, c (n + 6) = -c n) (he : ∀ n, c (2 * n) = 0) :
    Fixed 3 (fun i ↦ c (2 * i + 1)) ↔ c = twelve := by
  rw [fixed_three_iff]
  change c 5 = c 1 ∧ c 3 = (√3 - 1) * c 1 ↔ _
  constructor
  · rintro ⟨h₅, h₃⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < 6
      · interval_cases n
        · exact (he 0).trans (twelve_even 0).symm
        · norm_num [h₁, twelve, chi, singleCoefficient, alternating]
        · exact (he 1).trans (twelve_even 1).symm
        · norm_num [h₃, h₁, twelve, chi, singleCoefficient, alternating]
        · exact (he 2).trans (twelve_even 2).symm
        · norm_num [h₅, h₁, twelve, chi, singleCoefficient, alternating]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
        rw [ha, twelve_add, ih k (by omega)]
  · rintro rfl
    norm_num [twelve, chi, singleCoefficient, alternating]

/-- At period twenty the fifth frequency kills the sole odd nonunit
in the lower half as soon as the unit values agree. -/
theorem Fixed.twenty {b : ℕ → ℝ} (hb : Fixed 5 b) (hu : b 1 = b 0) : b 2 = 0 := by
  have h := hb 2 (by decide)
  have h₄ : b 4 = b 0 := hb.reflect (by decide : 0 < 5)
  have h₃ : b 3 = b 1 := hb.reflect (by decide : 1 < 5)
  norm_num [sum_range_succ, wave, h₄, h₃, hu] at h
  rw [show 5 * π / 10 = π / 2 by ring, sin_pi_div_two,
    show 15 * π / 10 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two,
    show 25 * π / 10 = π / 2 + 2 * π by ring, sin_add_two_pi, sin_pi_div_two,
    show 35 * π / 10 = π / 2 + π + 2 * π by ring, sin_add_two_pi, sin_add_pi,
    sin_pi_div_two, show 45 * π / 10 = π / 2 + 2 * π + 2 * π by ring, sin_add_two_pi,
    sin_add_two_pi, sin_pi_div_two] at h
  have h₅ : 1 < √(5 : ℝ) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg (5 : ℝ)]
  exact (mul_eq_zero.mp (show (√5 - 1) * b 2 = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr h₅.ne')

/-- At period twenty-four the third frequency and reflection eliminate
both odd nonunits in the lower half. -/
theorem Fixed.twentyFour {b : ℕ → ℝ} (hb : Fixed 6 b) (hu : b 2 = b 0) :
    b 1 = 0 ∧ b 4 = 0 := by
  have h := hb 1 (by decide)
  have h₅ : b 5 = b 0 := hb.reflect (by decide : 0 < 6)
  have h₄ : b 4 = b 1 := hb.reflect (by decide : 1 < 6)
  have h₃ : b 3 = b 2 := hb.reflect (by decide : 2 < 6)
  norm_num [sum_range_succ, wave, h₅, h₄, h₃, hu] at h
  rw [show 3 * π / 12 = π / 4 by ring, sin_pi_div_four,
    show 9 * π / 12 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four,
    show 15 * π / 12 = π / 4 + π by ring, sin_add_pi, sin_pi_div_four,
    show 21 * π / 12 = π - π / 4 + π by ring, sin_add_pi, sin_pi_sub, sin_pi_div_four,
    show 27 * π / 12 = π / 4 + 2 * π by ring, sin_add_two_pi, sin_pi_div_four,
    show 33 * π / 12 = π - π / 4 + 2 * π by ring, sin_add_two_pi, sin_pi_sub,
    sin_pi_div_four] at h
  have hlt : √(2 : ℝ) < √6 := sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hz := (mul_eq_zero.mp (show (√6 - √2) * b 1 = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hlt.ne')
  exact ⟨hz, h₄.trans hz⟩

end

end TDCSG.Continuation.ReciprocalGrid
