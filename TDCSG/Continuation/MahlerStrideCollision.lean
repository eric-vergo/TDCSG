/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerStrideNodes

/-!
# Entire arithmetic progressions of cancelled Mahler poles
-/

@[expose] public section

open Polynomial Set

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {a b d q : ℕ} {p : ℚ[X]}

private theorem term_root (hb : 2 ≤ b) (he : b = a ^ q) (hqd : q ∣ d) (k j : ℤ) :
    term a (mode b (k + ↑d * j)) = term a (mode b k) := by
  have hd : term a (mode b j) ^ d = 1 := by
    obtain ⟨r, rfl⟩ := hqd
    rw [pow_mul, ← term_pow, ← he, term_mode hb, one_pow]
  calc
    _ = term a (mode b k) * term a (mode b j) ^ d := by
      simp only [term, mode, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    _ = _ := by rw [hd, mul_one]

private theorem nonzero_head (hb : 2 ≤ b) (hd : p.natDegree < b) (h : p.coeff 1 = 1) :
    chainTest b p = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  have hc := (chainTest_eq_true_iff hb).mp ht 1 one_pos (Nat.not_dvd_of_pos_of_lt one_pos hb)
  unfold chainCoeff chainSumUpTo at hc
  rw [Finset.sum_eq_single_of_mem 0 (by simp), pow_zero, mul_one, h] at hc
  · exact one_ne_zero hc
  · intro j _ hj
    apply coeff_eq_zero_of_natDegree_lt
    rw [one_mul]
    exact hd.trans_le (by simpa using
      Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ j by omega))

/-- For each origin separately, a bad stride misses a nonzero chain even on the
entire two-sided progression. The witness has degree strictly below the base. -/
theorem blind (hb : 2 ≤ b) (hbad : ¬Good b d) (k : ℤ) : ∃ p : ℚ[X],
    p.coeff 0 = 0 ∧ p.natDegree < b ∧ chainTest b p = false ∧
      ∀ j : ℤ, Removable (quotient b p) (mode b (k + ↑d * j)) := by
  unfold Good at hbad
  push Not at hbad
  obtain ⟨q, hq, hqd, a, he⟩ := hbad
  obtain ⟨ha, hab⟩ := root_bounds hb hq he
  have ht := term_root hb he hqd k
  by_cases hk : term a (mode b k) = 1
  · have hd : (X - X ^ a : ℚ[X]).natDegree < b :=
      natDegree_sub_le _ _ |>.trans_lt (by simp [hab, show 1 < b by omega])
    refine ⟨X - X ^ a, ?_, hd, nonzero_head hb hd ?_, ?_⟩
    · simp [coeff_X_pow, show 0 ≠ a by omega]
    · simp [coeff_X_pow, ha.ne]
    · intro j
      rw [removable_iff hb, dirichlet_sub, dirichlet_X_pow, ht, hk, sub_eq_zero]
      simpa [term] using dirichlet_X_pow 1 (mode b (k + ↑d * j))
  · have hd : (∑ i ∈ Finset.range q, X ^ (a ^ i) : ℚ[X]).natDegree < b := by
      apply Nat.lt_of_le_pred (by omega)
      apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [natDegree_X_pow]
      exact Nat.le_pred_of_lt ((Nat.pow_lt_pow_right ha (Finset.mem_range.mp hi)).trans_eq he.symm)
    refine ⟨∑ i ∈ Finset.range q, X ^ (a ^ i), ?_, hd, nonzero_head hb hd ?_, ?_⟩
    · rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_X_pow, ite_eq_right (show 0 < a ^ i by positivity).ne]
    · rw [finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hq.pos)]
      · simp
      · intro i _ hi
        rw [coeff_X_pow, ite_eq_right (one_lt_pow₀ ha hi).ne]
    · intro j
      rw [removable_iff hb]
      simp only [← dirichletLinear_apply, map_sum]
      simp only [dirichletLinear_apply, dirichlet_X_pow, term_pow, ht]
      rw [geom_sum_eq hk, ← term_pow, ← he, term_mode hb, sub_self, zero_div]

/-- All algebraic inputs in the open unit interval share the same blind example. -/
theorem blind_transcendental (hb : 2 ≤ b) (hbad : ¬Good b d) (k : ℤ) : ∃ p : ℚ[X],
    p.coeff 0 = 0 ∧ p.natDegree < b ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, IsAlgebraic ℚ x → Transcendental ℚ (weighted b p x)) ∧
    ∀ j : ℤ, Removable (quotient b p) (mode b (k + ↑d * j)) := by
  obtain ⟨p, hp, hdeg, ht, h⟩ := blind hb hbad k
  exact ⟨p, hp, hdeg, fun _ hx hxa ↦ (isAlgebraic_weighted_iff_chainTest hb hp hx hxa).not.mpr
    (by simp [ht]), h⟩

end TDCSG.Continuation.Mahler.Poles.Stride
