/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerValue

/-!
# Finite coefficient-chain test for polynomial Mahler sums
-/

@[expose] public section

namespace TDCSG.Continuation.Mahler

open Polynomial

variable {b : ℕ} {r q : ℚ[X]} {x : ℝ}

/-- Sum the coefficients at the first `N` exponents of the chain starting at `m`. -/
def chainSumUpTo (b N : ℕ) (a : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range N, a (m * b ^ j)

/-- The total coefficient along the chain starting at positive exponent `m`. -/
def chainCoeff (b : ℕ) (r : ℚ[X]) (m : ℕ) : ℚ :=
  chainSumUpTo b (r.natDegree + 1) r.coeff m

/-- The executable test on a coefficient table padded by zeros beyond `D`. -/
def chainTestUpTo (b D : ℕ) (a : ℕ → ℚ) : Bool :=
  decide (∀ m : Fin (D + 1), 0 < (m : ℕ) → ¬ b ∣ (m : ℕ) →
    chainSumUpTo b (D + 1) a m = 0)

/-- The test on a rational polynomial uses its degree as the coefficient bound. -/
def chainTest (b : ℕ) (r : ℚ[X]) : Bool :=
  chainTestUpTo b r.natDegree r.coeff

/-- When the chain test succeeds, this polynomial telescopes the sum.
Its coefficient at `m` is minus the sum strictly after `m` on its chain. -/
noncomputable def chainPrimitive (b : ℕ) (r : ℚ[X]) : ℚ[X] :=
  -∑ j ∈ Finset.range (r.natDegree + 1), r.contract (b ^ (j + 1))

private theorem lt_chainExponent (hb : 2 ≤ b) {m j : ℕ} (hm : 0 < m) :
    j < m * b ^ j :=
  Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hb j).trans
    (Nat.le_mul_of_pos_left _ hm))

private theorem coeff_chainExponent_eq_zero (hb : 2 ≤ b) {m j : ℕ}
    (hm : 0 < m) (hj : r.natDegree ≤ j) : r.coeff (m * b ^ j) = 0 :=
  coeff_eq_zero_of_natDegree_lt (hj.trans_lt (lt_chainExponent hb hm))

/-- Using a larger degree bound leaves each positive coefficient chain unchanged. -/
theorem chainCoeff_eq_chainSumUpTo (hb : 2 ≤ b) {m D : ℕ} (hm : 0 < m)
    (hD : r.natDegree ≤ D) : chainCoeff b r m = chainSumUpTo b (D + 1) r.coeff m := by
  unfold chainCoeff chainSumUpTo
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))
  intro j _ hj
  exact coeff_chainExponent_eq_zero hb hm (by rw [Finset.mem_range] at hj; omega)

/-- An exponent above the degree cannot start a nonzero chain. -/
theorem chainCoeff_eq_zero_of_lt (hb : 2 ≤ b) {m : ℕ} (hm : r.natDegree < m) :
    chainCoeff b r m = 0 := by
  unfold chainCoeff chainSumUpTo
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_eq_zero_of_natDegree_lt (hm.trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < b) _)))

/-- The finite test checks every positive exponent not divisible by `b`. -/
theorem chainTest_eq_true_iff (hb : 2 ≤ b) :
    chainTest b r = true ↔ ∀ m : ℕ, 0 < m → ¬ b ∣ m → chainCoeff b r m = 0 := by
  rw [chainTest, chainTestUpTo, decide_eq_true_eq]
  constructor
  · intro h m hm hd
    by_cases hD : m < r.natDegree + 1
    · exact h ⟨m, hD⟩ hm hd
    · exact chainCoeff_eq_zero_of_lt hb (by omega)
  · intro h m hm hd
    exact h m hm hd

/-- A padded rational coefficient table can use any bound on the polynomial degree. -/
theorem chainTestUpTo_eq_chainTest (hb : 2 ≤ b) {D : ℕ} (hD : r.natDegree ≤ D) :
    chainTestUpTo b D r.coeff = chainTest b r := by
  apply Bool.eq_iff_iff.mpr
  rw [chainTest_eq_true_iff hb, chainTestUpTo, decide_eq_true_eq]
  constructor
  · intro h m hm hd
    by_cases hDm : m < D + 1
    · rw [chainCoeff_eq_chainSumUpTo hb hm hD]
      exact h ⟨m, hDm⟩ hm hd
    · exact chainCoeff_eq_zero_of_lt hb (by omega)
  · intro h m hm hd
    rw [← chainCoeff_eq_chainSumUpTo hb hm hD]
    exact h m hm hd

/-- Coefficients of the proposed telescoping polynomial. -/
theorem coeff_chainPrimitive (hb : 2 ≤ b) (m : ℕ) :
    (chainPrimitive b r).coeff m =
      -∑ j ∈ Finset.range (r.natDegree + 1), r.coeff (m * b ^ (j + 1)) := by
  simp only [chainPrimitive, coeff_neg, finsetSum_coeff,
    coeff_contract (pow_ne_zero _ (by omega : b ≠ 0))]

/-- The reconstructed polynomial is normalized at zero for vanishing constant input. -/
theorem coeff_zero_chainPrimitive (hb : 2 ≤ b) (hr : r.coeff 0 = 0) :
    (chainPrimitive b r).coeff 0 = 0 := by
  simp [coeff_chainPrimitive hb, hr]

/-- At positive exponents the residual after telescoping consists of the chain totals
at their initial exponents. -/
theorem coeff_chainResidual (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m) :
    (r - (chainPrimitive b r - (chainPrimitive b r).comp (X ^ b))).coeff m =
      if b ∣ m then 0 else chainCoeff b r m := by
  rw [coeff_sub, coeff_sub, ← expand_eq_comp_X_pow,
    coeff_expand (by omega : 0 < b)]
  split_ifs with hd
  · obtain ⟨n, rfl⟩ := hd
    have hn : 0 < n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hm
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < b),
      coeff_chainPrimitive hb, coeff_chainPrimitive hb]
    have hs (j : ℕ) : b * n * b ^ j = n * b ^ (j + 1) := by
      rw [pow_succ, Nat.mul_comm b n, Nat.mul_assoc, Nat.mul_comm b (b ^ j)]
    simp only [hs]
    rw [neg_sub_neg]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub' (fun j ↦ r.coeff (n * b ^ (j + 1)))]
    simp [coeff_chainExponent_eq_zero hb hn (show r.natDegree ≤ r.natDegree + 1 + 1 by omega),
      Nat.mul_comm b n]
  · rw [sub_zero, coeff_chainPrimitive hb]
    unfold chainCoeff chainSumUpTo
    have he := Finset.sum_range_succ' (fun j ↦ r.coeff (m * b ^ j)) (r.natDegree + 1)
    rw [Finset.sum_range_succ] at he
    rw [coeff_chainExponent_eq_zero hb hm (Nat.le_succ r.natDegree), add_zero] at he
    simpa [add_comm] using he.symm

/-- A successful chain test provides an explicit normalized telescoping polynomial. -/
theorem eq_chainPrimitive_sub_comp (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (h : chainTest b r = true) :
    r = chainPrimitive b r - (chainPrimitive b r).comp (X ^ b) := by
  apply sub_eq_zero.mp
  ext m
  by_cases hm : m = 0
  · subst m
    simp [hr, ← expand_eq_comp_X_pow, coeff_expand (by omega : 0 < b),
      coeff_zero_chainPrimitive hb hr]
  · rw [coeff_chainResidual hb (Nat.pos_of_ne_zero hm), coeff_zero]
    split_ifs with hd
    · rfl
    · exact (chainTest_eq_true_iff hb).mp h m (Nat.pos_of_ne_zero hm) hd

/-- Every polynomial difference has zero total along each positive chain head. -/
theorem chainTest_of_coboundary (hb : 2 ≤ b) (h : r = q - q.comp (X ^ b)) :
    chainTest b r = true := by
  apply (chainTest_eq_true_iff hb).mpr
  intro m hm hd
  by_cases hr : r = 0
  · simp [hr, chainCoeff, chainSumUpTo]
  have hq : q.natDegree ≤ r.natDegree := by
    rw [(natDegree_coboundary hb hr h).1]
    exact Nat.le_mul_of_pos_right _ (by omega)
  let f : ℕ → ℚ := fun j ↦ q.coeff (m * b ^ j)
  have hf (j : ℕ) : r.coeff (m * b ^ (j + 1)) = f (j + 1) - f j := by
    have he : m * b ^ (j + 1) = (m * b ^ j) * b := by rw [pow_succ, mul_assoc]
    rw [h, coeff_sub, ← expand_eq_comp_X_pow, he,
      coeff_expand_mul (by omega : 0 < b)]
    simp [f, he]
  have h0 : r.coeff m = f 0 := by
    rw [h, coeff_sub, ← expand_eq_comp_X_pow, coeff_expand (by omega : 0 < b)]
    simp [f, hd]
  unfold chainCoeff chainSumUpTo
  rw [Finset.sum_range_succ']
  simp_rw [hf]
  rw [Finset.sum_range_sub]
  simpa [h0, f] using coeff_chainExponent_eq_zero hb hm hq

/-- The coefficient test decides whether `r` admits a telescoping polynomial. -/
theorem chainTest_iff_coboundary (hb : 2 ≤ b) (hr : r.coeff 0 = 0) :
    chainTest b r = true ↔ ∃ q : ℚ[X], r = q - q.comp (X ^ b) :=
  ⟨fun h ↦ ⟨chainPrimitive b r, eq_chainPrimitive_sub_comp hb hr h⟩,
    fun ⟨_, h⟩ ↦ chainTest_of_coboundary hb h⟩

/-- At an algebraic argument in `(0,1)`, the finite test decides algebraicity. -/
theorem isAlgebraic_weighted_iff_chainTest (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (weighted b r x) ↔ chainTest b r = true :=
  (isAlgebraic_weighted_iff hb hr hx hxa).trans (chainTest_iff_coboundary hb hr).symm

/-- A successful test gives the exact value throughout the positive open unit interval. -/
theorem weighted_eq_aeval_chainPrimitive (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : chainTest b r = true) :
    weighted b r x = aeval x (chainPrimitive b r) := by
  rw [weighted_of_coboundary hb (eq_chainPrimitive_sub_comp hb hr h) hx,
    ← coeff_zero_eq_aeval_zero', coeff_zero_chainPrimitive hb hr, map_zero, sub_zero]

/-- Vanishing additionally requires the telescoping polynomial to vanish at the argument. -/
theorem weighted_eq_zero_iff_chainTest (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    weighted b r x = 0 ↔ chainTest b r = true ∧ aeval x (chainPrimitive b r) = 0 := by
  constructor
  · intro h
    have ht : chainTest b r = true :=
      (isAlgebraic_weighted_iff_chainTest hb hr hx hxa).mp (h ▸ isAlgebraic_zero)
    exact ⟨ht, (weighted_eq_aeval_chainPrimitive hb hr hx ht).symm.trans h⟩
  · rintro ⟨ht, he⟩
    exact (weighted_eq_aeval_chainPrimitive hb hr hx ht).trans he

/-- With an algebraic argument, minimal-polynomial divisibility is the remaining
finite test for a zero reading. -/
theorem weighted_eq_zero_iff_minpoly_dvd (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    weighted b r x = 0 ↔ chainTest b r = true ∧ minpoly ℚ x ∣ chainPrimitive b r := by
  rw [weighted_eq_zero_iff_chainTest hb hr hx hxa, minpoly.dvd_iff]

end TDCSG.Continuation.Mahler
