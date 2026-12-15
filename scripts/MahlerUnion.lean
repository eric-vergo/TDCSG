/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation

/-!
# Mixed progressions at base sixteen
-/

open Polynomial Set TDCSG.Continuation.Mahler TDCSG.Continuation.Mahler.Poles
open TDCSG.Continuation.Mahler.Poles.Stride

noncomputable section

namespace MahlerUnion

def mixed : Finset (ℕ × ℕ) := {(0, 2), (1, 4)}

theorem mixed_orders : phaseOrders 4 mixed = {1, 2, 4} := by decide

theorem mixed_coverage : coverage 4 mixed = 4 := by decide

private theorem good_two (d : ℕ) : Good 2 d := by
  rw [good_iff_factorization (by decide)]
  exact fun q hq _ ↦ ⟨2, Nat.prime_two.factorization_self.symm ▸ hq.not_dvd_one⟩

/-- The two rows together recover all heads, including the chain through 16. -/
theorem mixed_detects (p : ℚ[X]) (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ 16) :
    chainTest 16 p = true ↔ Tests 16 2 0 p 16 ∧ Tests 16 4 1 p 8 := by
  have hd : ∀ s ∈ mixed, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 4 s.2) := by
    simp [mixed, good_two]
  have ht := chainTest_iff_menuTests (by decide : 2 ≤ 2) (by decide : 0 < 4) hd
    (.inl mixed_coverage.ge) hp hD
  simpa [MenuTests, mixed, phasePeriod] using ht

/-- Either row alone detects exactly through degree three. Taking both odd residues
modulo four also fails at four, despite testing two distinct phases. -/
theorem deleted_or_redundant (M : Finset (ℕ × ℕ))
    (hM : M = {(0, 2)} ∨ M = {(1, 4)} ∨ M = {(1, 4), (3, 4)}) :
    (∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree ≤ 3 →
      (chainTest 16 p = true ↔ MenuTests 2 4 3 M p)) ∧
    ∃ p : ℚ[X], p.coeff 0 = 0 ∧ p.natDegree = 4 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, IsAlgebraic ℚ x → Transcendental ℚ (weighted 16 p x)) ∧
      ∀ s ∈ M, ∀ j : ℤ, Removable (quotient 16 p) (mode 16 (s.1 + ↑s.2 * j)) := by
  have hc : coverage 4 M = 2 := by rcases hM with rfl | rfl | rfl <;> decide
  have hd : ∀ s ∈ M, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 4 s.2) := by
    rcases hM with rfl | rfl | rfl <;> simp [good_two]
  refine ⟨(coverage_iff (D := 3) (by decide : 2 ≤ 2) (by decide : 0 < 4) hd).mp
    (.inr (by rw [hc]; decide)), ?_⟩
  obtain ⟨p, hp, he, hf, ht⟩ := blind_menu (by decide : 2 ≤ 2) (by decide : 0 < 4)
    (hc.trans_lt (by decide))
  rw [hc] at he
  refine ⟨p, hp, he, fun _ hx hxa ↦ ?_, ht⟩
  exact (isAlgebraic_weighted_iff_chainTest (by decide : 2 ≤ 2 ^ 4) hp hx hxa).not.mpr
    (Bool.eq_false_iff.mp hf)

/-- On these same rows, complex amplitudes have an exact kernel.
The polynomial in the phase variable is `(X² - 1) * (X - ζ)`. -/
theorem complex_blind :
    ∃ w : Fin 4 → ℂ, w 3 = 1 ∧ ∀ s ∈ mixed, ∀ j : ℤ,
      ∑ i : Fin 4, w i * residue 16 (X ^ (2 ^ i.val)) (s.1 + ↑s.2 * j) = 0 := by
  let ζ := term 2 (mode 16 1)
  refine ⟨![ζ, -1, -ζ, 1], rfl, ?_⟩
  intro s hs j
  let z := term 2 (mode 16 (s.1 + ↑s.2 * j))
  have hz : z ^ 2 = 1 ∨ z = ζ := by
    simp [mixed] at hs
    rcases hs with rfl | rfl
    · left
      change term 2 (mode 16 (0 + ↑(2 : ℕ) * j)) ^ 2 = 1
      have he := term_power_shift (by decide : 2 ≤ 2) (by decide : 0 < 4) 0 j
      calc
        _ = term 2 (mode (2 ^ 4) (0 + ↑(4 : ℕ) * j)) := by
          simp only [term, mode, ← Complex.exp_nat_mul, Int.cast_add, Int.cast_mul,
            Int.cast_natCast, Int.cast_zero]
          norm_num
          ring_nf
        _ = 1 := he.trans (by simp [term, mode])
    · right
      exact term_power_shift (by decide : 2 ≤ 2) (by decide : 0 < 4) 1 j
  calc
    _ = (z ^ 2 - 1) * (z - ζ) / Real.log 16 := by
      rw [Fin.sum_univ_four]
      simp only [residue, dirichlet_X_pow, term_pow, z]
      norm_num
      ring
    _ = 0 := by rcases hz with he | he <;> simp [he]

#print axioms exists_good_root
#print axioms coverage_iff
#print axioms menuTests_iff_dvd
#print axioms blind_menu
#print axioms chainCoeff_eq_of_menu
#print axioms isAlgebraic_sum_iff_menu
#print axioms mixed_detects
#print axioms deleted_or_redundant
#print axioms complex_blind

end MahlerUnion
