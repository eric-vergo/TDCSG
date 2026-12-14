/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChordObserverRegular

/-!
# Canonical fivefold and sevenfold readings from a distance histogram

The formulas below concern the finite Chebyshev observer. The negative half of its constant
coefficient is the value obtained at zero by Mellin continuation of the centered thermal kernel.
-/

@[expose] public section

namespace TDCSG.Walls.ChordObserver

open Finset Polynomial Polynomial.Chebyshev
open scoped BigOperators
open Continuation.MultiplicativeSpectrum (chordMode chordWeight pairDistance reading)

noncomputable section

variable {N : ℕ}

/-- The difference of the first two folded harmonics on a pentagon. -/
def fiveWeight (D : ℝ) : ℂ := 2 * (chordMode D 1 - chordMode D 2)

/-- The two nontrivial values of the folded character at seven are `ω` and `ω²`. -/
def sevenWeight (ω : ℂ) (D : ℝ) : ℂ :=
  2 * (chordMode D 1 + ω * chordMode D 2 + ω ^ 2 * chordMode D 3)

/-- The pentagon weight is the difference between doubled-angle and ordinary squared chords. -/
theorem fiveWeight_eq (D : ℝ) : fiveWeight D = Complex.ofReal (D * (3 - D)) := by
  simp [fiveWeight, chordMode, T_two]
  ring

/-- The pentagon observer uses the canonical folded weight of the even quadratic character. -/
theorem fiveWeight_eq_chordWeight (χ : DirichletCharacter ℂ 5) (hχ : χ 2 = -1) :
    fiveWeight = chordWeight χ := by
  funext D
  norm_num [fiveWeight, chordWeight, sum_range_succ, hχ]
  ring

/-- The heptagon observer uses the canonical folded weight of the even cubic character. -/
theorem sevenWeight_eq_chordWeight (χ : DirichletCharacter ℂ 7) (ω : ℂ)
    (h₂ : χ 2 = ω) (h₃ : χ 3 = ω ^ 2) : sevenWeight ω = chordWeight χ := by
  funext D
  norm_num [sevenWeight, chordWeight, sum_range_succ, h₂, h₃]

private theorem reading_eq_expect (X : Fin N → ℂ) (w : ℝ → ℂ) (k : ℕ) :
    reading X w k = (𝔼 ij, w (pairDistance X ij) * chordMode (pairDistance X ij) k) := by
  simp [reading, Fintype.expect_eq_sum_div_card, pow_two]

private theorem expect_mode (X : Fin N → ℂ) (k : ℕ) :
    (𝔼 ij, chordMode (pairDistance X ij) k) = (chordAverage X k : ℂ) := by
  rw [ofReal_chordAverage, reading_eq_expect]
  simp

private theorem two_mul_modes (D : ℝ) (m n : ℕ) :
    2 * chordMode D m * chordMode D n =
      chordMode D (m + n) + chordMode D ((m : ℤ) - n).natAbs := by
  simp only [chordMode, Int.natCast_add, T_natAbs]
  simpa only [eval_mul, eval_ofNat, eval_add] using
    congrArg (eval (1 - (D : ℂ) / 2)) (T_mul_T ℂ (m : ℤ) (n : ℤ))

private theorem fiveReading_modes (X : Fin 5 → ℂ) (n : ℕ) :
    reading X fiveWeight n =
      (chordAverage X (1 + n) : ℂ) + chordAverage X ((1 : ℤ) - n).natAbs -
        ((chordAverage X (2 + n) : ℂ) + chordAverage X ((2 : ℤ) - n).natAbs) := by
  rw [reading_eq_expect]
  simp only [fiveWeight, mul_sub, sub_mul, two_mul_modes, expect_add_distrib, expect_sub_distrib,
    expect_mode]
  rfl

private theorem sevenReading_modes (X : Fin 7 → ℂ) (ω : ℂ) (n : ℕ) :
    reading X (sevenWeight ω) n =
      (chordAverage X (1 + n) : ℂ) + chordAverage X ((1 : ℤ) - n).natAbs +
        ω * ((chordAverage X (2 + n) : ℂ) + chordAverage X ((2 : ℤ) - n).natAbs) +
        ω ^ 2 * ((chordAverage X (3 + n) : ℂ) + chordAverage X ((3 : ℤ) - n).natAbs) := by
  rw [reading_eq_expect]
  have h (D : ℝ) : sevenWeight ω D * chordMode D n =
      2 * chordMode D 1 * chordMode D n + ω * (2 * chordMode D 2 * chordMode D n) +
      ω ^ 2 * (2 * chordMode D 3 * chordMode D n) := by unfold sevenWeight; ring
  simp only [h, two_mul_modes, expect_add_distrib, ← mul_expect, expect_mode]
  rfl

/-- The finite expression for the value at zero is the negative half of the constant reading. -/
def zeroValue (X : Fin N → ℂ) (w : ℝ → ℂ) : ℂ := -reading X w 0 / 2

/-- At five the value at zero is the real, nonnegative distance defect. -/
theorem five_zeroValue {X : Fin 5 → ℂ} (hX : Normalized X) :
    zeroValue X fiveWeight = (radiusVariance X : ℂ) + Complex.normSq (siteMoment X 2) := by
  rw [zeroValue, fiveReading_modes, ← Complex.ofReal_add (radiusVariance X), ← chordAverage_two hX]
  norm_num [chordAverage_one hX]

/-- A zero fivefold value detects the regular pentagon. -/
theorem pentagon_iff_zeroValue {X : Fin 5 → ℂ} (hX : Normalized X) :
    Regular X ↔ zeroValue X fiveWeight = 0 := by
  rw [five_zeroValue hX, ← Complex.ofReal_add, ← chordAverage_two hX,
    pentagon_iff_chordAverage_two hX, Complex.ofReal_eq_zero]

private theorem cubeRoot_sq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ω ^ 2 = -1 - ω := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω.pow_eq_one
  have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hω.ne_one (by decide)))
  linear_combination hz

private theorem cubeRoot_im_ne_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ω.im ≠ 0 := by
  intro him
  have h := congrArg Complex.re (cubeRoot_sq hω)
  simp [pow_two, Complex.mul_re, him] at h
  nlinarith [sq_nonneg (ω.re + 1 / 2)]

private theorem complex_coordinates {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {a b : ℝ} :
    (a : ℂ) + ω * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp [Complex.mul_im] at him
    have hb := him.resolve_left (cubeRoot_im_ne_zero hω)
    exact ⟨by simpa [hb] using h, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- At seven the complex value at zero pairs the second and third distance moments. -/
theorem seven_zeroValue {X : Fin 7 → ℂ} (hX : Normalized X) (ω : ℂ) :
    zeroValue X (sevenWeight ω) = -ω * chordAverage X 2 - ω ^ 2 * chordAverage X 3 := by
  rw [zeroValue, sevenReading_modes]
  norm_num [chordAverage_one hX]
  ring

/-- A single complex zero at seven detects the regular heptagon. -/
theorem heptagon_iff_zeroValue {X : Fin 7 → ℂ} (hX : Normalized X) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) : Regular X ↔ zeroValue X (sevenWeight ω) = 0 := by
  rw [heptagon_iff_chordAverage_two_three hX, seven_zeroValue hX, cubeRoot_sq hω]
  have he : -ω * (chordAverage X 2 : ℂ) - (-1 - ω) * chordAverage X 3 =
      (chordAverage X 3 : ℂ) + ω * (chordAverage X 3 - chordAverage X 2 : ℝ) := by
    push_cast
    ring
  rw [he, complex_coordinates hω]
  constructor <;> rintro ⟨h₂, h₃⟩ <;> constructor <;> linarith

private theorem real_fifth_mode (D : ℝ) :
    1 - (T ℝ 5).eval (1 - D / 2) = D * (D ^ 2 - 5 * D + 5) ^ 2 / 2 := by
  have h₃ : T ℝ 3 = 2 * Polynomial.X * T ℝ 2 - T ℝ 1 := by exact T_add_two ℝ 1
  have h₄ : T ℝ 4 = 2 * Polynomial.X * T ℝ 3 - T ℝ 2 := by exact T_add_two ℝ 2
  have h₅ : T ℝ 5 = 2 * Polynomial.X * T ℝ 4 - T ℝ 3 := by exact T_add_two ℝ 3
  simp [h₅, h₄, h₃, T_two]
  ring

/-- The sum of the first three positive coefficients is controlled by a pointwise square
and the second distance defect. -/
theorem pentagon_three_coefficient_identity {X : Fin 5 → ℂ} (hX : Normalized X) :
    1 + reading X fiveWeight 1 + reading X fiveWeight 2 + reading X fiveWeight 3 =
      Complex.ofReal ((𝔼 ij, pairDistance X ij *
        (pairDistance X ij ^ 2 - 5 * pairDistance X ij + 5) ^ 2) / 2 +
        2 * (radiusVariance X + Complex.normSq (siteMoment X 2))) := by
  have hf : 1 - chordAverage X 5 = (𝔼 ij, pairDistance X ij *
      (pairDistance X ij ^ 2 - 5 * pairDistance X ij + 5) ^ 2) / 2 := by
    rw [expect_div, ← Fintype.expect_one (ι := Fin 5 × Fin 5) (M := ℝ)]
    rw [chordAverage, ← expect_sub_distrib]
    exact expect_congr rfl fun ij _ ↦ real_fifth_mode (pairDistance X ij)
  rw [← chordAverage_two hX, ← hf]
  push_cast
  simp [fiveReading_modes, chordAverage_one hX]
  ring

private theorem pentagon_distance_penalty_nonneg (X : Fin 5 → ℂ) :
    0 ≤ (𝔼 ij, pairDistance X ij * (pairDistance X ij ^ 2 - 5 * pairDistance X ij + 5) ^ 2) / 2 :=
  div_nonneg (expect_nonneg fun ij _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

/-- The real part of the pentagon scalar is nonnegative. -/
theorem pentagon_three_coefficient_nonneg {X : Fin 5 → ℂ} (hX : Normalized X) :
    0 ≤ (1 + reading X fiveWeight 1 + reading X fiveWeight 2 + reading X fiveWeight 3).re := by
  rw [pentagon_three_coefficient_identity hX, Complex.ofReal_re, ← chordAverage_two hX]
  exact add_nonneg (pentagon_distance_penalty_nonneg X)
    (mul_nonneg (by norm_num) (chordAverage_two_nonneg hX))

/-- The first three positive coefficients detect a pentagon even through their sum alone. -/
theorem pentagon_iff_three_coefficient_sum {X : Fin 5 → ℂ} (hX : Normalized X) :
    Regular X ↔
      1 + reading X fiveWeight 1 + reading X fiveWeight 2 + reading X fiveWeight 3 = 0 := by
  constructor
  · intro h
    have hm {k : ℕ} (hk : ¬ 5 ∣ k) : chordAverage X k = 0 := by
      rw [chordAverage_of_unit h.norm_eq_one, h.siteMoment_eq_zero hk, Complex.normSq_zero]
    have h5 : chordAverage X 5 = 1 := by
      rw [chordAverage_of_unit h.norm_eq_one]
      obtain ⟨c, ζ, e, hc, hζ, he⟩ := h
      have hz (i : Fin 5) : X i ^ 5 = c ^ 5 := by
        rw [he, mul_pow, ← pow_mul, mul_comm (e i).val, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
      simp [siteMoment, hz, Complex.normSq_eq_norm_sq, norm_pow, hc]
    simp [fiveReading_modes, h5, chordAverage_one hX, hm (k := 2) (by decide),
      hm (k := 3) (by decide), hm (k := 4) (by decide)]
  · intro h
    rw [pentagon_three_coefficient_identity hX, ← chordAverage_two hX, Complex.ofReal_eq_zero] at h
    have hs := pentagon_distance_penalty_nonneg X
    have ht := chordAverage_two_nonneg hX
    exact (pentagon_iff_chordAverage_two hX).mpr (by linarith)

/-- Real coordinates of the first positive coefficient in the basis `1, ω`. -/
theorem seven_first_coefficient {X : Fin 7 → ℂ} (hX : Normalized X) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) : reading X (sevenWeight ω) 1 =
      Complex.ofReal (1 - chordAverage X 4) +
      ω * Complex.ofReal (chordAverage X 3 - chordAverage X 2 - chordAverage X 4) := by
  rw [sevenReading_modes, cubeRoot_sq hω]
  norm_num [chordAverage_one hX]
  ring

/-- Real coordinates of the second positive coefficient in the basis `1, ω`. -/
theorem seven_second_coefficient {X : Fin 7 → ℂ} (hX : Normalized X) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) : reading X (sevenWeight ω) 2 =
      Complex.ofReal (chordAverage X 3 - chordAverage X 5) +
      ω * Complex.ofReal (1 + chordAverage X 4 - chordAverage X 5) := by
  rw [sevenReading_modes, cubeRoot_sq hω]
  norm_num [chordAverage_one hX]
  ring

/-- Agreement of the first two complex coefficients detects a regular heptagon. -/
theorem heptagon_iff_two_coefficients {X : Fin 7 → ℂ} (hX : Normalized X) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) : Regular X ↔
      reading X (sevenWeight ω) 1 = 1 ∧ reading X (sevenWeight ω) 2 = ω := by
  rw [seven_first_coefficient hX hω, seven_second_coefficient hX hω]
  constructor
  · intro h
    have hm {k : ℕ} (hk : ¬ 7 ∣ k) : chordAverage X k = 0 := by
      rw [chordAverage_of_unit h.norm_eq_one, h.siteMoment_eq_zero hk, Complex.normSq_zero]
    simp [hm (k := 2) (by decide), hm (k := 3) (by decide), hm (k := 4) (by decide),
      hm (k := 5) (by decide)]
  · rintro ⟨h₁, h₂⟩
    have e₁ : (-chordAverage X 4 : ℝ) + ω *
        Complex.ofReal (chordAverage X 3 - chordAverage X 2 - chordAverage X 4) = 0 := by
      push_cast at h₁ ⊢
      linear_combination h₁
    have e₂ : (chordAverage X 3 - chordAverage X 5 : ℝ) + ω *
        Complex.ofReal (chordAverage X 4 - chordAverage X 5) = 0 := by
      push_cast at h₂ ⊢
      linear_combination h₂
    obtain ⟨ha, hb⟩ := (complex_coordinates hω).mp e₁
    obtain ⟨hc, hd⟩ := (complex_coordinates hω).mp e₂
    exact (heptagon_iff_chordAverage_two_three hX).mpr ⟨by linarith, by linarith⟩

end

end TDCSG.Walls.ChordObserver
