/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation

/-!
# The same residue rows over three coefficient fields
-/

open Polynomial TDCSG.Continuation.Mahler TDCSG.Continuation.Mahler.Poles
open TDCSG.Continuation.Mahler.Poles.Stride

noncomputable section

namespace MahlerPhase

def fifth : Finset (ℕ × ℕ) := {(1, 5)}

def mixed : Finset (ℕ × ℕ) := {(0, 2), (1, 4)}

private theorem good_two (d : ℕ) : Good 2 d := by
  rw [good_iff_factorization (by decide)]
  exact fun q hq _ ↦ ⟨2, Nat.prime_two.factorization_self.symm ▸ hq.not_dvd_one⟩

private theorem good_fifth : ∀ s ∈ fifth, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 5 s.2) := by
  simp [fifth, good_two]

/-- The exact degree cutoffs at base 32 for one progression. -/
theorem separation (D : ℕ) :
    (D < 2 ↔ ∀ p : ℂ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 32 p ↔ Phase.Tests 2 5 D fifth p)) ∧
    (D < 4 ↔ ∀ r : ℝ[X], r.coeff 0 = 0 → r.natDegree ≤ D →
      (Phase.Cancels 32 (r.map Complex.ofRealHom) ↔
        Phase.Tests 2 5 D fifth (r.map Complex.ofRealHom))) ∧
    (D < 16 ↔ ∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (chainTest 32 p = true ↔ MenuTests 2 5 D fifth p)) := by
  have hc : (Phase.indices 5 fifth).card = 1 := by decide
  have hr : (Phase.detected true 5 fifth).card = 2 := by decide
  have hq : coverage 5 fifth = 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have he := Phase.complex_iff (D := D) (by decide) (by decide) good_fifth
    rw [hc] at he
    norm_num at he
    exact (show D < 2 ↔ D ≤ 1 by omega).trans he
  · have he := Phase.real_iff (D := D) (by decide) (by decide) good_fifth
    rw [hr] at he
    norm_num at he
    exact he
  · have he := coverage_iff (D := D) (by decide) (by decide) good_fifth
    rw [hq] at he
    norm_num at he
    exact he

/-- A single real algebraic integer counterexample at degree four kills all modes
congruent to one modulo five. -/
theorem fifth_blind :
    ∃ p : ℂ[X], Phase.Allowed true p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      p.coeff 0 = 0 ∧ p.natDegree = 4 ∧ ¬ Phase.Cancels 32 p ∧
      ∀ j : ℤ, Phase.sample 32 p (1 + 5 * j) = 0 := by
  obtain ⟨p, hr, hi, hp, he, hn, ht⟩ := Phase.blind (by decide : 2 ≤ 2) (by decide : 0 < 5)
    (by decide : (Phase.detected true 5 fifth).card < 5)
  refine ⟨p, hr, hi, hp, he, hn, fun j ↦ ?_⟩
  simpa using ht (1, 5) (by decide) j

/-- In base 16 the two mixed rows recover real inputs up to chain cancellation
at every degree, but complex inputs only through degree seven. -/
theorem mixed_threshold (D : ℕ) :
    (∀ p : ℂ[X], Phase.Allowed true p → p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 16 p ↔ Phase.Tests 2 4 D mixed p)) ∧
    (D < 8 ↔ ∀ p : ℂ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 16 p ↔ Phase.Tests 2 4 D mixed p)) := by
  have hd : ∀ s ∈ mixed, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 4 s.2) := by
    simp [mixed, good_two]
  refine ⟨(Phase.detected_iff (D := D) (realOnly := true) (by decide)
    (by decide) hd).mp (.inl (by decide)), ?_⟩
  have he := Phase.complex_iff (D := D) (by decide) (by decide) hd
  rw [show (Phase.indices 4 mixed).card = 3 by decide] at he
  norm_num at he
  exact he

/-- Degree eight suffices to hide a nonzero chain even on both infinite rows. -/
theorem mixed_blind :
    ∃ p : ℂ[X], (∀ n, IsIntegral ℤ (p.coeff n)) ∧ p.coeff 0 = 0 ∧
      p.natDegree = 8 ∧ ¬ Phase.Cancels 16 p ∧
      ∀ s ∈ mixed, ∀ j : ℤ, Phase.sample 16 p (s.1 + ↑s.2 * j) = 0 := by
  obtain ⟨p, _, hi, hp, he, hn, ht⟩ := Phase.blind (by decide : 2 ≤ 2) (by decide : 0 < 4)
    (by decide : (Phase.detected false 4 mixed).card < 4)
  exact ⟨p, hi, hp, he, hn, ht⟩

/-- The empty menu tests only the zero input under the degree-zero bound. -/
theorem empty (D : ℕ) :
    D = 0 ↔ ∀ p : ℂ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 16 p ↔ Phase.Tests 2 4 D ∅ p) := by
  simpa [Phase.indices] using Phase.complex_iff (a := 2) (h := 4) (D := D)
    (M := ∅) (by decide) (by decide) (by simp)

/-- Direct recovery from 16 even modes and eight modes congruent to one modulo four.
This includes the chain with exponents one and sixteen. -/
theorem mixed_total {p q : ℂ[X]} (hr : Phase.Allowed true p) (hr' : Phase.Allowed true q)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hpD : p.natDegree ≤ 16) (hqD : q.natDegree ≤ 16)
    (he : ∀ j : ℕ, j < 16 → Phase.sample 16 p ↑(2 * j) = Phase.sample 16 q ↑(2 * j))
    (ho : ∀ j : ℕ, j < 8 →
      Phase.sample 16 p (1 + ↑(4 * j)) = Phase.sample 16 q (1 + ↑(4 * j)))
    (m : ℕ) (hm : 0 < m) (hn : ¬ 16 ∣ m) : Phase.total 16 p m = Phase.total 16 q m := by
  have hd : ∀ s ∈ mixed, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 4 s.2) := by
    simp [mixed, good_two]
  apply Phase.total_eq_of_samples (by decide) (by decide) hd (.inl (by decide))
    hr hr' hp hq hpD hqD _ hm hn
  simpa [mixed, phasePeriod] using And.intro he ho

#print axioms mixed_total
#print axioms Phase.sample_rat
#print axioms Phase.cancels_rat_iff
#print axioms Phase.tests_rat_iff
#print axioms Phase.tests_iff_eval
#print axioms Phase.tests_iff_dvd
#print axioms Phase.blind
#print axioms Phase.cancels_iff_tests
#print axioms Phase.total_eq_of_samples
#print axioms Phase.detected_iff
#print axioms Phase.integral_iff
#print axioms Phase.complex_iff
#print axioms Phase.real_iff
#print axioms separation
#print axioms fifth_blind
#print axioms mixed_threshold
#print axioms mixed_blind
#print axioms empty

end MahlerPhase
