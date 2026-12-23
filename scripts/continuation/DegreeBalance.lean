/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation

/-!
# Downstream checks for degree balance

Run `lake env lean scripts/continuation/DegreeBalance.lean` after building `TDCSG.Continuation`.
-/

open TDCSG.CriticalRadius TDCSG.Continuation
open TDCSG.Continuation.ExceptionalReading TDCSG.Continuation.OpeningSynthesis
open TDCSG.Continuation.DegreeBalance

example : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (u * v).Coprime (Nat.factorial 11) ∧
    5 * u.totient = 7 * v.totient :=
  factors (by decide) (by decide) 11

example : ∃ N M : ℕ, 5 ∣ N ∧ ¬ 5 ∣ M ∧ 5 * N.totient = 7 * M.totient := by
  obtain ⟨N, M, hN, hM, h⟩ := refines_ratio (a := 35) (b := 77) (X := 5) (Y := 7)
    (by decide) (by decide) (by decide) (by decide) 11
  exact ⟨N, M, (by decide : 5 ∣ 35).trans hN.dvd,
    fun hd ↦ (by decide : ¬ 5 ∣ 77) ((hM.tests (by decide) (by decide)).1.mp hd), h⟩

example : ∃ A B C T : ℕ, 100 < T ∧ Refines 11 35 A ∧ Refines 11 77 B ∧ Refines 11 104 C ∧
    2 * A.totient = T ∧ 3 * B.totient = T ∧ 5 * C.totient = T := by
  obtain ⟨N, T, hT, hN⟩ := refines_family (![35, 77, 104] : Fin 3 → ℕ)
    ![2, 3, 5] 11 100 (by decide) (by decide)
  exact ⟨N 0, N 1, N 2, T, hT, (hN 0).1, (hN 1).1, (hN 2).1, (hN 0).2, (hN 1).2, (hN 2).2⟩

example : ∃ n m : ℕ, Refines 11 35 n ∧ Refines 11 77 m ∧ 3 * n.totient = 2 * m.totient ∧
    Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) ∧
    ∃ z : Fin 4 → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧
      principal n (z i) = principal m (z i) ∧ IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨n, m, _, _, hn, hm, he, hi, hz⟩ :=
    unbounded_ratio (u := 35) (v := 77) (X := 3) (Y := 2) (by decide) (by decide)
      (by decide) (by decide) 11 4 (by norm_num : (9 / 10 : ℝ) ∈ Set.Ico 0 1)
  exact ⟨n, m, hn, hm, he, hi, hz⟩

example : ∃ m n u v : ℕ, 1 < m ∧ 1 < n ∧ 1 < u ∧ 1 < v ∧
    Sturmian.SpellingReduction.multiplicity m n = 4 ∧
    Sturmian.SpellingReduction.multiplicity u v = 9 ∧
    5 * Module.finrank ℚ (cyclotomicField (m.lcm n)) =
      7 * Module.finrank ℚ (cyclotomicField (u.lcm v)) ∧
    (∀ B : ℝ, GoldenTwoRims m n B ∧ ¬ GoldenTwoRims u v B) ∧
    ∃ z : Fin 3 → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧
      principal (m.lcm n) (z i) = principal (u.lcm v) (z i) ∧
      IsAlgebraic ℚ (z i) ∧ Irrational (z i) :=
  contrast_ratio (by decide) (by decide) 4 9 3 (by norm_num) (by decide) (by decide) (by decide)

example : ∃ r ∈ Set.Ioo (4 / 5 : ℝ) (17 / 20), principal 105 r = principal 104 r ∧
    IsAlgebraic ℚ r ∧ Irrational r := by
  obtain ⟨_, _, _, _, _, hr⟩ := explicit_contrast
  exact hr

#print axioms DegreeBalance.factors
#print axioms DegreeBalance.refines_ratio
#print axioms DegreeBalance.refines_family
#print axioms DegreeBalance.unbounded_ratio
#print axioms DegreeBalance.contrast_ratio
#print axioms DegreeBalance.explicit_signs
#print axioms DegreeBalance.explicit_contrast
