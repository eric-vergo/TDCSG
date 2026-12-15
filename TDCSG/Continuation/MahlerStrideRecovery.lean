/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerStrideCollision

/-!
# Mahler residues on arithmetic progressions
-/

@[expose] public section

open Polynomial Set

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {b d m N : ℕ} {k : ℤ} {p : ℚ[X]} {S : Finset ℕ}

/-- All the quotient germs in the specified sample are removable. -/
def Tests (b d : ℕ) (k : ℤ) (p : ℚ[X]) (N : ℕ) : Prop :=
  ∀ j : ℕ, j < N → Removable (quotient b p) (mode b (k + ↑(d * j)))

/-- Interpolate with the nodes raised to the stride. Supply the numerators of the
quotient at the sampled frequencies, equivalently the residues times the logarithm. -/
def decode (b d : ℕ) (S : Finset ℕ) (m : ℕ) (k : ℤ) (y : ℕ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range S.card,
    (Lagrange.basis S (fun n ↦ node b n ^ d) m).coeff j * y j) / term m (mode b k)

private theorem apply_filter (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (k : ℤ) {q : ℂ[X]} (hq : q.natDegree < S.card) :
    ∑ j ∈ Finset.range S.card, q.coeff j * dirichlet p (mode b (k + ↑(d * j))) =
      ∑ n ∈ S, (chainCoeff b p n : ℂ) * term n (mode b k) * q.eval (node b n ^ d) := by
  simp_rw [dirichlet_mode_eq_sum hb hp hS hsub, term_mode_add, pow_mul,
    eval_eq_sum_range' hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Only the heads in the supplied set need to stay distinct. -/
theorem decode_dirichlet (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (hi : InjOn (fun n ↦ node b n ^ d) S) (hm : m ∈ S) (k : ℤ) :
    decode b d S m k (fun j ↦ dirichlet p (mode b (k + ↑(d * j)))) = chainCoeff b p m := by
  have hq : (Lagrange.basis S (fun n ↦ node b n ^ d) m).natDegree < S.card := by
    rw [Lagrange.natDegree_basis hi hm]
    exact Nat.pred_lt (Finset.card_ne_zero_of_mem hm)
  rw [decode, apply_filter hb hp hS hsub k hq, Finset.sum_eq_single_of_mem m hm]
  · rw [Lagrange.eval_basis_self hi hm, mul_one, mul_div_cancel_right₀ _ (term_ne_zero _ _)]
  · intro n hn hne
    rw [Lagrange.eval_basis_of_ne (v := fun n ↦ node b n ^ d) hne.symm hn, mul_zero]

theorem decode_residue (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (hi : InjOn (fun n ↦ node b n ^ d) S) (hm : m ∈ S) (k : ℤ) :
    decode b d S m k (fun j ↦ residue b p (k + ↑(d * j)) * Real.log b) =
      chainCoeff b p m := by
  simp only [residue, div_mul_cancel₀ _ (log_ne_zero hb)]
  exact decode_dirichlet hb hp hS hsub hi hm k

/-- The error factor of each row depends on the chosen stride and heads, independently
of the origin. -/
theorem decode_error (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (hi : InjOn (fun n ↦ node b n ^ d) S) (hm : m ∈ S) {y : ℕ → ℂ} {ε : ℝ}
    (hy : ∀ j : ℕ, j < S.card → ‖y j - dirichlet p (mode b (k + ↑(d * j)))‖ ≤ ε) :
    ‖decode b d S m k y - (chainCoeff b p m : ℂ)‖ ≤
      (∑ j ∈ Finset.range S.card, ‖(Lagrange.basis S (fun n ↦ node b n ^ d) m).coeff j‖) *
        ε := by
  rw [← decode_dirichlet hb hp hS hsub hi hm k, decode, decode, ← sub_div, norm_div,
    norm_term_mode, div_one, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hy j (Finset.mem_range.mp hj)) (norm_nonneg _)

/-- An upper bound on the number of surviving chains suffices for the zero test.
The observer need not know which heads survive. -/
theorem chainTest_iff_tests (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hp : p.coeff 0 = 0) (hN : (residual b p).support.card ≤ N) (k : ℤ) :
    chainTest b p = true ↔ Tests b d k p N := by
  refine ⟨fun ht _ _ ↦ (removable_iff hb).mpr (dirichlet_eq_zero_of_chainTest hb hp ht _),
    fun h ↦ (chainTest_eq_true_iff hb).mpr ?_⟩
  intro m _ hm
  by_cases hs : m ∈ (residual b p).support
  · have hS := fun n ↦ not_dvd_of_mem_residual hb hp (m := n)
    have hi := ((good_iff_injOn hb hd).mp hg).mono (fun ⦃n⦄ hn ↦ hS n hn)
    have he := decode_dirichlet hb hp hS (Finset.Subset.refl _) hi hs k
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero, ← he, decode, Finset.sum_eq_zero, zero_div]
    intro j hj
    rw [(removable_iff hb).mp (h j ((Finset.mem_range.mp hj).trans_le hN)), mul_zero]
  · rw [← coeff_residual hb hm]
    exact notMem_support_iff.mp hs

/-- For each fixed origin, the stride condition is necessary as well as sufficient
for the zero test to work on every polynomial. -/
theorem good_iff_tests (hb : 2 ≤ b) (hd : 0 < d) (k : ℤ) :
    Good b d ↔ ∀ p : ℚ[X], p.coeff 0 = 0 →
      (chainTest b p = true ↔ Tests b d k p (residual b p).support.card) := by
  refine ⟨fun hg _ hp ↦ chainTest_iff_tests hb hd hg hp le_rfl k, fun h ↦ ?_⟩
  by_contra hbad
  obtain ⟨p, hp, _, ht, hh⟩ := blind hb hbad k
  have hc := (h p hp).mpr fun j _ ↦ by simpa using hh j
  simp [ht] at hc

theorem isAlgebraic_iff_tests (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hp : p.coeff 0 = 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x)
    (k : ℤ) : IsAlgebraic ℚ (weighted b p x) ↔ Tests b d k p p.support.card :=
  (isAlgebraic_weighted_iff_chainTest hb hp hx hxa).trans
    (chainTest_iff_tests hb hd hg hp (card_residual_le hb hp) k)

end TDCSG.Continuation.Mahler.Poles.Stride
