/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.DegreeBalance

/-!
# Exceptional readings under a numerical degree bound

All levels of bounded cyclotomic degree divide a common factorial. Euler's product formula
also gives a quadratic upper bound on the number of ties for two inequivalent rows.
-/

namespace TDCSG.Continuation.DegreeBoundReview

open CriticalRadius ExceptionalReading Finset

variable {n m D : ℕ}

/-- All admissible periods divide a single integer depending only on the degree bound. -/
theorem level_dvd_factorial (hn : 0 < n) (h : n.totient ≤ D) :
    n ∣ (2 * D).factorial := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hd
  have ht := (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)).trans h
  apply Nat.dvd_factorial (pow_pos hp.pos j)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 ht)
  cases j with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm]
    have h₂ := hp.two_le
    exact Nat.mul_le_mul_left _ (by omega)

private theorem radical_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≤ 2 * (∏ p ∈ s, (p - 1)) ^ 2 := by
  have h : (∏ p ∈ s.erase 2, p) ≤ (∏ p ∈ s.erase 2, (p - 1)) ^ 2 := by
    rw [← prod_pow]
    refine prod_le_prod fun p hp ↦ ?_
    obtain ⟨hne, hp'⟩ := mem_erase.mp hp
    have h₂ := (hs p hp').two_le
    have h₃ : 2 ≤ p - 1 := by omega
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  by_cases h₂ : 2 ∈ s
  · rw [← mul_prod_erase s (fun p ↦ p) h₂, ← mul_prod_erase s (fun p ↦ p - 1) h₂]
    simpa using Nat.mul_le_mul_left 2 h
  rw [erase_eq_of_notMem h₂] at h
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

/-- The factor two is attained at level two. -/
theorem level_le_two_mul_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.zero_le _
  have ht : (∏ p ∈ n.primeFactors, (p - 1)) ≤ n.totient := by
    apply Nat.le_of_dvd (Nat.totient_pos.mpr hn)
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_left ..
  have hp : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p h ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← Nat.totient_mul_prod_primeFactors]
  calc
    _ ≤ n.totient * (2 * (∏ p ∈ n.primeFactors, (p - 1)) ^ 2) :=
      Nat.mul_le_mul_left _ (radical_bound _ fun _ h ↦ Nat.prime_of_mem_primeFactors h)
    _ = 2 * n.totient * (∏ p ∈ n.primeFactors, (p - 1)) *
        (∏ p ∈ n.primeFactors, (p - 1)) := by ring
    _ ≤ 2 * n.totient * n.totient * (∏ p ∈ n.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = _ := by ring

/-- Fixing numerical degree bounds limits even ties of nonprincipal rows. -/
theorem ties_of_bounded_degree [NeZero n] [NeZero m]
    {χ : DirichletCharacter ℂ n} {ψ : DirichletCharacter ℂ m} (h : Inequivalent χ ψ)
    (hn : Module.finrank ℚ (cyclotomicField n) ≤ D)
    (hm : Module.finrank ℚ (cyclotomicField m) ≤ D) :
    (ties χ ψ).Finite ∧ (ties χ ψ).ncard < 4 * D ^ 2 := by
  rw [finrank_cyclotomicField_of_ne_zero (NeZero.ne n)] at hn
  rw [finrank_cyclotomicField_of_ne_zero (NeZero.ne m)] at hm
  have bound {k : ℕ} (hk : k.totient ≤ D) : k ≤ 2 * D ^ 2 :=
    (level_le_two_mul_sq k).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2))
  obtain ⟨hf, ht⟩ := finite_ties h
  exact ⟨hf, ht.trans_le (by linarith [bound hn, bound hm])⟩

/-- The coefficient of `t^j` contributed by level `n` with the other period `m`.
The comparison uses the substitution `r = 1 / (1 + t)` and exponent `n + m - 1`. -/
def transformedTerm (n m j : ℕ) : ℤ :=
  ((List.range n).map fun i ↦ if (i + 1).Coprime n then
    (Nat.fast_choose (n + m - 1 - i) j : ℤ) - Nat.fast_choose (n - 1 - i) j else 0).sum

/-- Exact ascending signs of the transformed comparison for the equal-degree pair. -/
theorem transformed_signs :
    (List.range 209).map (fun j ↦ (transformedTerm 105 104 j - transformedTerm 104 105 j).sign) =
      [0] ++ List.replicate 31 (-1) ++ List.replicate 176 1 ++ [0] := by
  decide +kernel

#print axioms level_dvd_factorial
#print axioms level_le_two_mul_sq
#print axioms ties_of_bounded_degree
#print axioms transformed_signs

end TDCSG.Continuation.DegreeBoundReview
