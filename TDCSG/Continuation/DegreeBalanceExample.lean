/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SeparationSynthesis
public import TDCSG.CriticalRadius.QuarticCosets

/-!
# An explicit equal-degree collision

Disk orders `(15, 7)` and `(8, 13)` give an equal-degree pair with a certified exceptional
weight and opposite golden contact tests.
-/

@[expose] public section

namespace TDCSG.Continuation.DegreeBalance

open ExceptionalReading OpeningSynthesis CriticalRadius

private theorem mul_dvd_iff {a b i : ℕ} (h : a.Coprime b) : a * b ∣ i ↔ a ∣ i ∧ b ∣ i :=
  ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
    fun h' ↦ h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩

private theorem not_prime_pow {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsPrimePow n :=
  fun h ↦ hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)

private theorem comparison {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    principal 105 r - principal 104 r =
      multiples 2 r + multiples 13 r - multiples 26 r - multiples 3 r - multiples 5 r -
      multiples 7 r + multiples 15 r + multiples 21 r + multiples 35 r - multiples 105 r := by
  have hs (k : ℕ) (hk : 0 < k) := hasSum_multiples hk hr
  apply ((hasSum_principal (n := 105) (by decide) hr).sub
    (hasSum_principal (n := 104) (by decide) hr)).unique
  refine (((((((((hs 2 (by decide)).add (hs 13 (by decide))).sub (hs 26 (by decide))).sub
    (hs 3 (by decide))).sub (hs 5 (by decide))).sub (hs 7 (by decide))).add
    (hs 15 (by decide))).add (hs 21 (by decide))).add (hs 35 (by decide))).sub
    (hs 105 (by decide)) |>.congr_fun ?_
  intro i
  have hc₁ : (i + 1).Coprime 105 ↔ ¬ 3 ∣ i + 1 ∧ ¬ 5 ∣ i + 1 ∧ ¬ 7 ∣ i + 1 := by
    rw [Nat.coprime_comm, show 105 = 3 * (5 * 7) by decide, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left, (by decide : Nat.Prime 3).coprime_iff_not_dvd,
      (by decide : Nat.Prime 5).coprime_iff_not_dvd, (by decide : Nat.Prime 7).coprime_iff_not_dvd]
  have hc₂ : (i + 1).Coprime 104 ↔ ¬ 2 ∣ i + 1 ∧ ¬ 13 ∣ i + 1 := by
    rw [Nat.coprime_comm, show 104 = 2 ^ 3 * 13 by decide, Nat.coprime_mul_iff_left,
      Nat.coprime_pow_left_iff (by decide : 0 < 3), (by decide : Nat.Prime 2).coprime_iff_not_dvd,
      (by decide : Nat.Prime 13).coprime_iff_not_dvd]
  have hd₁ : 15 ∣ i + 1 ↔ 3 ∣ i + 1 ∧ 5 ∣ i + 1 := mul_dvd_iff (by decide : Nat.Coprime 3 5)
  have hd₂ : 21 ∣ i + 1 ↔ 3 ∣ i + 1 ∧ 7 ∣ i + 1 := mul_dvd_iff (by decide : Nat.Coprime 3 7)
  have hd₃ : 35 ∣ i + 1 ↔ 5 ∣ i + 1 ∧ 7 ∣ i + 1 := mul_dvd_iff (by decide : Nat.Coprime 5 7)
  have hd₄ : 26 ∣ i + 1 ↔ 2 ∣ i + 1 ∧ 13 ∣ i + 1 := mul_dvd_iff (by decide : Nat.Coprime 2 13)
  have hd₅ : 105 ∣ i + 1 ↔ 3 ∣ i + 1 ∧ 5 ∣ i + 1 ∧ 7 ∣ i + 1 :=
    (mul_dvd_iff (by decide : Nat.Coprime 3 35)).trans (and_congr_right fun _ ↦ hd₃)
  simp only [hc₁, hc₂, hd₁, hd₂, hd₃, hd₄, hd₅]
  by_cases h₂ : 2 ∣ i + 1 <;> by_cases h₃ : 3 ∣ i + 1 <;> by_cases h₅ : 5 ∣ i + 1 <;>
    by_cases h₇ : 7 ∣ i + 1 <;> by_cases h₁₃ : 13 ∣ i + 1 <;>
    simp [h₂, h₃, h₅, h₇, h₁₃]

/-- Exact signs at rational weights bracket a collision between levels 105 and 104. -/
theorem explicit_signs :
    principal 104 (4 / 5) < principal 105 (4 / 5) ∧
    principal 105 (17 / 20) < principal 104 (17 / 20) := by
  constructor
  · apply sub_pos.mp
    rw [comparison (by norm_num)]
    norm_num [multiples]
  · apply sub_neg.mp
    rw [comparison (by norm_num)]
    norm_num [multiples]

/-- The two experiments have degree 48 and one residue each. Their principal readings
coincide at an algebraic irrational weight, and only `(15, 7)` has the golden two contacts. -/
theorem explicit_contrast :
    Module.finrank ℚ (cyclotomicField (Nat.lcm 15 7)) = 48 ∧
    Module.finrank ℚ (cyclotomicField (Nat.lcm 8 13)) = 48 ∧
    Sturmian.SpellingReduction.multiplicity 15 7 = 1 ∧
    Sturmian.SpellingReduction.multiplicity 8 13 = 1 ∧
    (∀ B : ℝ, GoldenTwoRims 15 7 B ∧ ¬ GoldenTwoRims 8 13 B) ∧
    ∃ r ∈ Set.Ioo (4 / 5 : ℝ) (17 / 20), principal 105 r = principal 104 r ∧
      IsAlgebraic ℚ r ∧ Irrational r := by
  obtain ⟨hl, hu⟩ := explicit_signs
  obtain ⟨r, hr, he⟩ := crossing (n := 105) (m := 104) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hu))
  have hi := inequivalent_of_ne (χ := (1 : DirichletCharacter ℂ 105))
    (ψ := (1 : DirichletCharacter ℂ 104)) (r := 4 / 5) hl.ne'
  rw [finrank_cyclotomicField_of_ne_zero (by decide : Nat.lcm 15 7 ≠ 0),
    finrank_cyclotomicField_of_ne_zero (by decide : Nat.lcm 8 13 ≠ 0)]
  refine ⟨by decide, by decide, ?_, ?_, fun B ↦ ?_, r, hr, he,
    algebraic_irrational hi ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, he⟩⟩
  · have hp : ¬ IsPrimePow (Nat.lcm 15 7) :=
      not_prime_pow (p := 3) (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Sturmian.SpellingReduction.multiplicity_of_not_prime_power (by decide) hp]
    decide
  · have hp : ¬ IsPrimePow (Nat.lcm 8 13) :=
      not_prime_pow (p := 2) (q := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Sturmian.SpellingReduction.multiplicity_of_not_prime_power (by decide) hp]
    decide
  · rw [goldenTwoRims_iff (by decide) (by decide), goldenTwoRims_iff (by decide) (by decide)]
    decide

end TDCSG.Continuation.DegreeBalance
