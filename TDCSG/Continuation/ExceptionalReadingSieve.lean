/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Decreasing the density of units without changing a prescribed prefix

One finite interval of primes contributes at least one half to the sum of reciprocals.
The corresponding Euler factors multiply to at most two thirds.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.ExceptionalReading

open Finset Filter Topology

/-- Proportion of units in a period. -/
def density (n : ℕ) : ℝ := n.totient / (n : ℝ)

variable {n m : ℕ}

theorem density_pos (hn : 0 < n) : 0 < density n :=
  div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) (Nat.cast_pos.mpr hn)

private theorem density_mul (h : n.Coprime m) : density (n * m) = density n * density m := by
  rw [density, density, density, Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul,
    div_mul_div_comm]

private theorem euler_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) * (1 + ∑ p ∈ s, (1 : ℝ) / p) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hn (q : ℕ) (hq : q ∈ s) : 0 ≤ 1 - (q : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs' q hq).one_le))
    rw [prod_insert hp, sum_insert hp, mul_comm (1 - (p : ℝ)⁻¹), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg hn)) (ih hs')
    have hu : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hv : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := sum_nonneg fun q _ ↦ by positivity
    rw [one_div]
    nlinarith [mul_nonneg hu hv]

/-- An explicit prime interval cuts the density by a factor at most two thirds. -/
theorem sieve_step (R : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (∀ i, 0 < i → i ≤ R → Nat.Coprime i d) ∧ density d ≤ 2 / 3 := by
  let k := R + 1
  let s := (4 ^ (#k.primesBelow + 1)).succ.primesBelow \ k.primesBelow
  have hs (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p hp ↦ (hs p hp).pos
  refine ⟨d, hd, ?_, ?_⟩
  · intro i hi hir
    apply Nat.Coprime.prod_right
    intro p hp
    refine ((hs p hp).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact (mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hi h).trans hir), hs p hp⟩)
  have hp : (d.totient : ℝ) = d * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors d
    rw [show d.primeFactors = s from Nat.primeFactors_prod hs] at h
    have hh := congrArg (fun q : ℚ ↦ (q : ℝ)) h
    push_cast at hh
    exact hh
  have he : density d = ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    rw [density, hp, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  have hb := euler_bound s hs
  rw [← he] at hb
  have hh : 1 / 2 ≤ ∑ p ∈ s, (1 : ℝ) / p := one_half_le_sum_primes_ge_one_div k
  nlinarith [density_pos hd]

private theorem repeated_sieve (R j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (∀ i, 0 < i → i ≤ R → Nat.Coprime i d) ∧ density d ≤ (2 / 3) ^ j := by
  induction j with
  | zero => exact ⟨1, by decide, fun i _ _ ↦ Nat.coprime_one_right i, by simp [density]⟩
  | succ j ih =>
    obtain ⟨d, hd, hR, he⟩ := ih
    obtain ⟨c, hc, hS, hf⟩ := sieve_step (max R d)
    refine ⟨d * c, Nat.mul_pos hd hc, fun i hi hir ↦ Nat.coprime_mul_iff_right.mpr
      ⟨hR i hi hir, hS i hi (le_max_of_le_left hir)⟩, ?_⟩
    rw [density_mul (hS d hd (le_max_right _ _)), pow_succ]
    exact mul_le_mul he hf (density_pos hc).le (by positivity)

/-- Even with any prescribed prefix fixed, the proportion of units can be made arbitrarily
small by multiplying the level. -/
theorem thin_units (hn : 0 < n) (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ (∀ i, 0 < i → i ≤ R → Nat.Coprime i d) ∧ density (n * d) < ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨d, hd, hR, he⟩ := repeated_sieve (max R n) j
  refine ⟨d, hd, fun i hi hir ↦ hR i hi (le_max_of_le_left hir), ?_⟩
  rw [density_mul (hR n hn (le_max_right _ _))]
  have hle : density n ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr (Nat.cast_le.mpr (Nat.totient_le n))
  exact (mul_le_of_le_one_left (density_pos hd).le hle).trans_lt (he.trans_lt hj)

end TDCSG.Continuation.ExceptionalReading
