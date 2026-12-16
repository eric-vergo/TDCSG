/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerUnion

/-!
# Mahler residue samples with complex and real coefficients
-/

@[expose] public section

open Polynomial Set ComplexConjugate

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase

variable {a b h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p q : ℂ[X]}

/-- Linear extension of the monomial residues to complex amplitudes. -/
def sample (b : ℕ) (p : ℂ[X]) (k : ℤ) : ℂ :=
  ∑ n ∈ p.support, p.coeff n * residue b (X ^ n) k

/-- Sum the coefficients along the chain starting at a positive index. -/
def total (b : ℕ) (p : ℂ[X]) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff (m * b ^ j)

/-- The prescribed initial blocks in each arithmetic progression. -/
def Tests (a h D : ℕ) (M : Finset (ℕ × ℕ)) (p : ℂ[X]) : Prop :=
  ∀ s ∈ M, ∀ j < phasePeriod h s.2 * (D - D / a),
    sample (a ^ h) p (s.1 + ↑(s.2 * j)) = 0

/-- The index set of distinct phases in the menu, reduced modulo the exponent. -/
def indices (h : ℕ) (M : Finset (ℕ × ℕ)) : Finset ℕ :=
  M.biUnion fun s ↦ (Finset.range (phasePeriod h s.2)).image fun i ↦ (s.1 + s.2 * i) % h

/-- Real coefficients supply the opposite indices for free. -/
def detected (realOnly : Bool) (h : ℕ) (M : Finset (ℕ × ℕ)) : Finset ℕ :=
  if realOnly then indices h M ∪ (indices h M).image (fun i ↦ (h - i) % h) else indices h M

/-- Restrict to real coefficients when `realOnly` is set. -/
def Allowed (realOnly : Bool) (p : ℂ[X]) : Prop :=
  realOnly = true → ∀ n, conj (p.coeff n) = p.coeff n

/-- All positive head totals vanish. -/
def Cancels (b : ℕ) (p : ℂ[X]) : Prop := ∀ m, 0 < m → ¬ b ∣ m → total b p m = 0

variable {realOnly : Bool}

/-- One polynomial for each class, with a chain total at each exponent. -/
def block (a h : ℕ) (p : ℂ[X]) (m : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range h, C (total (a ^ h) p (m * a ^ i)) * X ^ i

theorem coeff_block (a h : ℕ) (p : ℂ[X]) (m i : ℕ) :
    (block a h p m).coeff i = if i < h then total (a ^ h) p (m * a ^ i) else 0 := by
  simp [block]

theorem total_eq_sum (hb : 2 ≤ b) (hm : 0 < m) (hD : p.natDegree ≤ D) :
    total b p m = ∑ j ∈ Finset.range (D + 1), p.coeff (m * b ^ j) := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))
  intro j _ hj
  rw [Finset.mem_range] at hj
  exact coeff_eq_zero_of_natDegree_lt ((show p.natDegree ≤ j by omega).trans_lt
    (Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hb j).trans
      (Nat.le_mul_of_pos_left _ hm))))

private theorem total_monomials (hb : 2 ≤ b) (hm : 0 < m) :
    total b p m = ∑ n ∈ p.support, p.coeff n * (chainCoeff b (X ^ n) m : ℂ) := by
  have he (n : ℕ) (hn : n ∈ p.support) :
      (chainCoeff b (X ^ n) m : ℂ) =
        ∑ j ∈ Finset.range (p.natDegree + 1), if m * b ^ j = n then (1 : ℂ) else 0 := by
    rw [chainCoeff_eq_chainSumUpTo (D := p.natDegree) hb hm (by
      rw [natDegree_X_pow]
      exact le_natDegree_of_mem_supp _ hn)]
    simp [chainSumUpTo, coeff_X_pow]
  rw [Finset.sum_congr rfl fun n hn ↦ congrArg (p.coeff n * ·) (he n hn)]
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mem_support_iff]

private theorem eval_block (ha : 2 ≤ a) (hh : 0 < h) (hm : 0 < m) (z : ℂ) :
    (block a h p m).eval z = ∑ n ∈ p.support,
      p.coeff n * aeval z (classPoly a h (X ^ n) m) := by
  simp only [block, classPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    map_sum, map_mul, aeval_C, map_pow, aeval_X, eq_ratCast, Finset.mul_sum]
  rw [Finset.sum_comm (s := p.support)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [total_monomials (power_base ha hh) (by positivity), Finset.sum_mul]
  simp only [mul_assoc]

theorem sample_grouped (ha : 2 ≤ a) (hh : 0 < h) (hp : p.coeff 0 = 0)
    (hD : p.natDegree ≤ D) (z : ℤ) :
    sample (a ^ h) p z =
      (∑ m ∈ classHeads a D, (block a h p m).eval (term a (mode (a ^ h) z)) *
        term m (mode (a ^ h) z)) / Real.log (a ^ h : ℕ) := by
  have he (m : ℕ) (hm : m ∈ classHeads a D) := eval_block (p := p) ha hh
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1 (term a (mode (a ^ h) z))
  rw [Finset.sum_congr rfl fun m hm ↦ congrArg (· * term m (mode (a ^ h) z)) (he m hm)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ mem_support_iff.mp hn (h.symm ▸ hp)
  have hnD : (X ^ n : ℚ[X]).natDegree ≤ D := by
    rw [natDegree_X_pow]
    exact (le_natDegree_of_mem_supp _ hn).trans hD
  rw [residue, dirichlet_grouped ha hh (by simp [coeff_X_pow, hn0.ne]) hnD,
    ← mul_div_assoc, Finset.mul_sum]
  simp only [mul_assoc]

theorem sample_eq_sum (hD : p.natDegree ≤ D) (b : ℕ) (z : ℤ) :
    sample b p z = ∑ n ∈ Finset.range (D + 1), p.coeff n * residue b (X ^ n) z := by
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp _ hi).trans hD))
  · intro i _ hi
    simp [notMem_support_iff.mp hi]

theorem sample_sub (b : ℕ) (p q : ℂ[X]) (z : ℤ) :
    sample b (p - q) z = sample b p z - sample b q z := by
  rw [sample_eq_sum (natDegree_sub_le p q), sample_eq_sum (le_max_left _ q.natDegree),
    sample_eq_sum (le_max_right p.natDegree _)]
  simp only [coeff_sub, sub_mul, Finset.sum_sub_distrib]

theorem sample_rat (b : ℕ) (r : ℚ[X]) (z : ℤ) :
    sample b (r.map (algebraMap ℚ ℂ)) z = residue b r z := by
  rw [sample, support_map_of_injective _ (algebraMap ℚ ℂ).injective]
  conv_rhs => rw [r.as_sum_support_C_mul_X_pow, residue, ← dirichletLinear_apply, map_sum,
    Finset.sum_div]
  simp only [coeff_map, eq_ratCast, dirichletLinear_apply, dirichlet_C_mul_X_pow, residue,
    dirichlet_X_pow, mul_div_assoc]

end TDCSG.Continuation.Mahler.Poles.Stride.Phase
