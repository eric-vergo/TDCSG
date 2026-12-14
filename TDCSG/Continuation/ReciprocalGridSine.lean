/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReciprocalGrid

/-!
# The odd sine test on recovered masses

The sine matrix on odd lower residues folds the reflection symmetry into
the columns. A positive fixed vector exists at every even grid size.
-/

@[expose] public section

open Real MeasureTheory Finset

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

/-- Odd node of the grid of size `2r`. -/
def cut (r i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / (2 * r)

/-- The two terms are both counted for the midpoint in the exponential expansion. -/
def copies (r i : ℕ) : ℝ := if 2 * i + 1 = r then 2 else 1

/-- The actual coefficients on the lower odd residues. -/
def coeff (μ : Measure ℝ) (r i : ℕ) : ℝ :=
  copies r i * μ.real {t | t = cut r i ∨ t = 1 - cut r i}

/-- The same entries reconstructed from raw data after clearing denominators. -/
def inferred (d : ℕ → ℝ) (r : ℕ) (L h : ℝ) (i : ℕ) : ℝ :=
  copies r i * recover d (nodes r L h) (coord L h (cut r i))

/-- Odd lower residue sine matrix before normalization. -/
def wave (r i j : ℕ) : ℝ := sin ((2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * π / (2 * r))

/-- The finite part of the reciprocal exit condition, indexed from zero. -/
def Fixed (r : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i < r, (∑ j ∈ range r, b j * wave r i j) = √(r : ℝ) * b i

/-- Project the two extreme cuts onto the positive eigenspace. -/
def family (r i : ℕ) : ℝ :=
  wave r i 0 + √(r : ℝ) / 2 *
    ((if i = 0 then 1 else 0) + (if i + 1 = r then 1 else 0))

variable {r i j : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {L h : ℝ}

/-- Both the support test and the finite sine equation use only measured data. -/
theorem finite_test (hL : 0 < L) (hh : 0 < h) (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) :
    decode (data μ L h) (nodes r L h) 0 = 0 ∧ Fixed r (inferred (data μ L h) r L h) ↔
      (∀ᵐ t ∂μ, OnGrid r t) ∧ Fixed r (coeff μ r) := by
  rw [test_iff hL hh hμ]
  apply and_congr_right
  intro hg
  have he : inferred (data μ L h) r L h = coeff μ r := by
    ext i
    rw [inferred, recover_eq hL hh hg, coeff]
  rw [he]

private def cosSum (r k : ℕ) : ℝ :=
  ∑ j ∈ range r, cos ((2 * (j : ℝ) + 1) * (k * π / r))

private theorem cosSum_zero {k : ℕ} (hk : 0 < k) (hkr : k < r) : cosSum r k = 0 := by
  have hr : 0 < r := hk.trans hkr
  let θ := k * π / (r : ℝ)
  have ht : 0 < sin θ := by
    apply sin_pos_of_pos_of_lt_pi (by unfold θ; positivity)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < r), mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hkr) pi_pos
  let f (j : ℕ) := sin (2 * (j : ℝ) * θ)
  have step (j : ℕ) :
      2 * sin θ * cos ((2 * (j : ℝ) + 1) * θ) = f (j + 1) - f j := by
    let u := (2 * (j : ℝ) + 1) * θ
    have hp : f (j + 1) = sin (u + θ) := by unfold f u; push_cast; ring_nf
    have hm : f j = sin (u - θ) := by unfold f u; ring_nf
    rw [hp, hm, sin_add, sin_sub]
    change 2 * sin θ * cos u = _
    ring
  apply mul_left_cancel₀ (show 2 * sin θ ≠ 0 by positivity)
  rw [mul_zero, cosSum, mul_sum]
  change (∑ j ∈ range r, 2 * sin θ * cos ((2 * (j : ℝ) + 1) * θ)) = 0
  simp_rw [step]
  rw [sum_range_sub]
  have he : 2 * (r : ℝ) * θ = ↑(2 * k : ℕ) * π := by
    unfold θ
    push_cast
    field_simp
  unfold f
  rw [he, sin_nat_mul_pi]
  simp

private theorem cosSum_first (hi : i < r) :
    cosSum r i = (r : ℝ) * (if i = 0 then 1 else 0) := by
  split
  · subst i; simp [cosSum]
  · rw [cosSum_zero (by omega) hi, mul_zero]

private theorem cosSum_last (hi : i < r) :
    cosSum r (i + 1) = -(r : ℝ) * (if i + 1 = r then 1 else 0) := by
  split
  next he =>
    rw [he, cosSum]
    have hr : 0 < r := by omega
    have hw (j : ℕ) : cos ((2 * (j : ℝ) + 1) * (r * π / r)) = -1 := by
      rw [show (2 * (j : ℝ) + 1) * (r * π / r) = j * (2 * π) + π by field_simp,
        cos_add_pi, cos_nat_mul_two_pi]
    simp [hw]
  · rw [cosSum_zero (by omega) (by omega), mul_zero]

private theorem first_column (hi : i < r) :
    ∑ j ∈ range r, wave r j 0 * wave r i j =
      (r : ℝ) / 2 * ((if i = 0 then 1 else 0) + (if i + 1 = r then 1 else 0)) := by
  have he : 2 * (∑ j ∈ range r, wave r j 0 * wave r i j) = cosSum r i - cosSum r (i + 1) := by
    rw [mul_sum, cosSum, cosSum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    let u := (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * π / (2 * r)
    let v := (2 * (j : ℝ) + 1) * (2 * (0 : ℕ) + 1 : ℝ) * π / (2 * r)
    rw [show (2 * (j : ℝ) + 1) * (i * π / r) = u - v by unfold u v; push_cast; ring,
      show (2 * (j : ℝ) + 1) * ((↑(i + 1 : ℕ) : ℝ) * π / r) = u + v by
        unfold u v; push_cast; ring, cos_sub, cos_add]
    change 2 * (sin v * sin u) = _
    ring
  rw [cosSum_first hi, cosSum_last hi] at he
  linarith

theorem wave_comm (r i j : ℕ) : wave r i j = wave r j i := by
  unfold wave
  rw [mul_comm (2 * (i : ℝ) + 1)]

theorem wave_reflect (i : ℕ) (hj : j < r) : wave r i (r - 1 - j) = wave r i j := by
  have hr : 0 < r := by omega
  unfold wave
  rw [Nat.cast_sub (by omega : j ≤ r - 1), Nat.cast_sub hr, Nat.cast_one]
  generalize hx : (2 * (i : ℝ) + 1) * (2 * (j : ℝ) + 1) * π / (2 * r) = x
  rw [show (2 * (i : ℝ) + 1) * (2 * ((r : ℝ) - 1 - j) + 1) * π / (2 * r) =
      π - x + i * (2 * π) by rw [← hx]; field_simp; ring,
    sin_add_nat_mul_two_pi, sin_pi_sub]

theorem wave_pos (hi : i < r) : 0 < wave r i 0 := by
  have hr : 0 < r := by omega
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r), mul_comm π]
  apply mul_lt_mul_of_pos_right _ pi_pos
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
  exact_mod_cast (show 2 * i + 1 < 2 * r by omega)

theorem Fixed.reflect {b : ℕ → ℝ} (hb : Fixed r b) (hi : i < r) :
    b (r - 1 - i) = b i := by
  have hr : 0 < r := by omega
  apply mul_left_cancel₀ (show √(r : ℝ) ≠ 0 by positivity)
  rw [← hb _ (by omega : r - 1 - i < r), ← hb _ hi]
  apply sum_congr rfl
  intro j _
  rw [wave_comm, wave_reflect j hi, wave_comm]

/-- A nonzero nonnegative fixed table occupies the first cut. -/
theorem Fixed.first_pos {b : ℕ → ℝ} (hb : Fixed r b) (hn : ∀ i < r, 0 ≤ b i)
    (hp : ∃ i < r, 0 < b i) : 0 < b 0 := by
  obtain ⟨i, hi, hi'⟩ := hp
  have h : 0 < ∑ j ∈ range r, b j * wave r 0 j := by
    refine sum_pos' (fun j hj ↦ ?_) ⟨i, mem_range.mpr hi, ?_⟩
    · rw [wave_comm]
      exact mul_nonneg (hn _ (mem_range.mp hj)) (wave_pos (mem_range.mp hj)).le
    · rw [wave_comm]
      exact mul_pos hi' (wave_pos hi)
  rw [hb _ (by omega)] at h
  exact pos_of_mul_pos_right h (sqrt_nonneg _)

/-- Every even grid has a fixed table with every lower odd entry positive. -/
theorem family_fixed (r : ℕ) : Fixed r (family r) ∧ ∀ i < r, 0 < family r i := by
  constructor
  · intro i hi
    have hr : 0 < r := by omega
    have he (j : ℕ) : j + 1 = r ↔ j = r - 1 := by omega
    have h₁ : r - 1 ∈ range r := mem_range.mpr (by omega)
    have h₀ : 0 ∈ range r := mem_range.mpr hr
    have he' : wave r i (r - 1) = wave r i 0 := by
      simpa only [Nat.sub_zero] using wave_reflect (j := 0) (r := r) i hr
    unfold family
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, he, ite_mul, zero_mul, one_mul,
      sum_ite_eq', ite_eq_left h₀, ite_eq_left h₁, he', first_column hi]
    have hsq := sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
    linear_combination -(if i = 0 then 1 else 0) / 2 * hsq -
      (if i = r - 1 then 1 else 0) / 2 * hsq
  · intro i hi
    apply add_pos_of_pos_of_nonneg (wave_pos hi)
    split_ifs <;> positivity

end

end TDCSG.Continuation.ReciprocalGrid
