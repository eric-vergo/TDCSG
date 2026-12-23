/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation

/-!
# A quadratic coefficient field separates four Mahler thresholds at base 512
-/

open Polynomial IntermediateField TDCSG.Continuation.Mahler.Poles
open TDCSG.Continuation.Mahler.Poles.Stride
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative

noncomputable section

namespace MahlerField

def row : Finset (ℕ × ℕ) := {(1, 9)}

def z := Phase.root 2 9 1

abbrev E := ℚ⟮z ^ 3⟯

def ω : E := ⟨z ^ 3, mem_adjoin_simple_self _ _⟩

private theorem good : ∀ s ∈ row, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 9 s.2) := by
  simp [row, Good]
  exact fun q hq hd ↦ (hq.ne_one hd).elim

private theorem phase_pow (a h i : ℕ) : Phase.root a h 1 ^ i = Phase.root a h i := by
  simpa [term, mode, node, Phase.root] using (term_mode_add (a ^ h) a 0 i).symm

theorem quadratic : Module.finrank ℚ E = 2 := by
  unfold E
  rw [z, phase_pow, adjoin.finrank (integral_root ℚ (by decide) (by decide) 3),
    Phase.root, ← phase_minpoly (by decide) (by decide), natDegree_cyclotomic]
  decide

theorem count : (orbitSet E 2 9 row).card = 3 := by
  have h : E ≤ ℚ⟮z⟯ := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self _ _) _)
  have he := card_mul_degree (show 2 ≤ 2 by decide) (show 0 < 9 by decide)
    (show Phase.indices 9 row = {1} by decide) h
  rw [quadratic, show (9 / Nat.gcd 9 1).totient = 6 by decide] at he
  omega

theorem cubic : annihilator E 2 9 row = X ^ 3 - C ω := by
  classical
  have hd := degree_annihilator E (show 2 ≤ 2 by decide) (show 0 < 9 by decide) row
  rw [count] at hd
  simp only [annihilator, factors, show Phase.indices 9 row = {1} by decide,
    Finset.image_singleton, Finset.prod_singleton] at hd ⊢
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (integral_root E (by decide : 2 ≤ 2) (by decide : 0 < 9) 1))
    (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    rfl
  · rw [hd, natDegree_X_pow_sub_C]

theorem obstruction_eq : obstruction E 2 9 row = X ^ 8 - C ω * X := by
  rw [obstruction, cubic]
  have hw : ω ≠ 0 := by
    intro he
    have hz : z ^ 3 = 0 := congrArg (fun u : E ↦ (u : ℂ)) he
    have hp : z ^ 9 = 1 := root_pow (by decide : 2 ≤ 2) (by decide : 0 < 9) 1
    rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hz] at hp
    norm_num at hp
  have hs : (X ^ 3 - C ω).support = {0, 3} := by
    ext n
    simp [mem_support_iff, coeff_X_pow, coeff_C]
    split_ifs <;> simp_all
  rw [hs, Finset.sum_insert (by decide : 0 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  norm_num [coeff_sub, coeff_X_pow, coeff_C]
  ring

/-- The first failure over the quadratic field, with a unit chain total. -/
theorem missed :
    let p : E[X] := X ^ 8 - C ω * X
    let r := p.map (algebraMap E ℂ)
    (∀ n, IsIntegral ℤ (p.coeff n)) ∧ p.coeff 0 = 0 ∧ p.natDegree = 8 ∧
      Phase.total 512 r 8 = 1 ∧ ¬ Phase.Cancels 512 r ∧
      ∀ j : ℤ, Phase.sample 512 r (1 + 9 * j) = 0 := by
  have he := Phase.Relative.blind (by decide : 2 ≤ 2) (by decide : 0 < 9)
    (show (orbitSet E 2 9 row).card < 9 by rw [count]; decide)
  rw [obstruction_eq, count] at he
  simpa [row] using he

/-- The largest universally successful degrees are 1, 3, 7 and 63. -/
theorem separation (D : ℕ) :
    (D < 2 ↔ ∀ p : ℂ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 512 p ↔ Phase.Tests 2 9 D row p)) ∧
    (D < 4 ↔ ∀ p : ℝ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 512 (p.map Complex.ofRealHom) ↔
        Phase.Tests 2 9 D row (p.map Complex.ofRealHom))) ∧
    (D < 8 ↔ ∀ p : E[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Phase.Cancels 512 (p.map (algebraMap E ℂ)) ↔
        Phase.Tests 2 9 D row (p.map (algebraMap E ℂ)))) ∧
    (D < 64 ↔ ∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (TDCSG.Continuation.Mahler.chainTest 512 p = true ↔ MenuTests 2 9 D row p)) := by
  rw [show 512 = (2 : ℕ) ^ 9 by decide, ← Phase.complex_iff (by decide) (by decide) good,
    ← Phase.real_iff (by decide) (by decide) good,
    ← orbit_iff (K := E) (by decide) (by decide) good,
    ← coverage_iff (by decide) (by decide) good]
  rw [show (Phase.indices 9 row).card = 1 by decide,
    show (Phase.detected true 9 row).card = 2 by decide, count,
    show coverage 9 row = 6 by decide]
  norm_num

theorem proper : ⊥ < E ∧ E < ℚ⟮z⟯ := by
  have h : E ≤ ℚ⟮z⟯ := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self _ _) _)
  refine ⟨bot_lt_iff_ne_bot.mpr fun he ↦ ?_, lt_of_le_of_ne h fun he ↦ ?_⟩
  · have hd := quadratic
    rw [he, IntermediateField.finrank_bot] at hd
    contradiction
  · have hd := quadratic
    rw [he, z, adjoin.finrank (integral_root ℚ (by decide) (by decide) 1),
      Phase.root, ← phase_minpoly (by decide) (by decide), natDegree_cyclotomic] at hd
    exact (by decide : (9 / Nat.gcd 9 1).totient ≠ 2) hd

/-- Adding the phase at four does not give a second cubic. -/
theorem redundant : orbitSet E 2 9 {(1, 9), (4, 9)} = orbitSet E 2 9 row := by
  classical
  have hm : minpoly E z = X ^ 3 - C ω := by
    simpa [annihilator, factors, show Phase.indices 9 row = {1} by decide, z] using cubic
  have h4 : minpoly E (Phase.root 2 9 4) = minpoly E z := by
    symm
    have hi : IsIntegral E z := integral_root E (by decide : 2 ≤ 2) (by decide : 0 < 9) 1
    apply minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) _ (minpoly.monic hi)
    rw [hm, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← phase_pow, ← pow_mul,
      show 4 * 3 = 9 + 3 by decide, pow_add, root_pow (by decide) (by decide), one_mul]
    rfl
  unfold z at h4
  simp [orbitSet, factors, show Phase.indices 9 row = {1} by decide,
    show Phase.indices 9 {(1, 9), (4, 9)} = {1, 4} by decide, h4]

/-- Four actual samples recover all positive chain totals through degree seven. -/
theorem recover {p q : E[X]} (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (hpD : p.natDegree ≤ 7) (hqD : q.natDegree ≤ 7)
    (he : ∀ j : ℕ, j < 4 →
      Phase.sample 512 (p.map (algebraMap E ℂ)) (1 + ↑(9 * j)) =
        Phase.sample 512 (q.map (algebraMap E ℂ)) (1 + ↑(9 * j)))
    (m : ℕ) (hm : 0 < m) (hn : ¬ 512 ∣ m) :
    Phase.total 512 (p.map (algebraMap E ℂ)) m = Phase.total 512 (q.map (algebraMap E ℂ)) m := by
  apply total_eq_of_samples (by decide) (by decide) good (.inr (by rw [count]; decide))
    hp hq hpD hqD _ hm hn
  simpa [row, phasePeriod] using he

#print axioms map_annihilator
#print axioms degree_annihilator
#print axioms card_singleton
#print axioms card_mul_degree
#print axioms tests_iff_dvd
#print axioms cancels_iff_tests
#print axioms total_eq_of_samples
#print axioms map_obstruction
#print axioms Phase.Relative.blind
#print axioms orbit_iff
#print axioms integral_iff
#print axioms quadratic
#print axioms count
#print axioms cubic
#print axioms obstruction_eq
#print axioms missed
#print axioms separation
#print axioms proper
#print axioms redundant
#print axioms recover

end MahlerField
