/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerUnionOrders

/-!
# Exact degree threshold for unions of Mahler residue progressions
-/

@[expose] public section

open Polynomial Set

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {a h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p : ℚ[X]}

/-- Every base admits a decomposition for which all reduced strides are good. -/
theorem exists_good_root (b : ℕ) (hb : 2 ≤ b) :
    ∃ a h : ℕ, 2 ≤ a ∧ 0 < h ∧ b = a ^ h ∧ ∀ d, Good a d := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hg : ∀ d, Good b d
    · exact ⟨b, 1, hb, one_pos, (pow_one _).symm, hg⟩
    unfold Good at hg
    push Not at hg
    obtain ⟨_, q, hq, _, c, he⟩ := hg
    obtain ⟨hc, hcb⟩ := root_bounds hb hq he
    obtain ⟨a, h, ha, hh, he', hd⟩ := ih c hcb hc
    exact ⟨a, h * q, ha, Nat.mul_pos hh hq.pos, by rw [pow_mul, ← he', ← he], hd⟩

/-- Lift powers of the phase variable to the exponents `1, a, a², …`. -/
def phaseLift (a : ℕ) (q : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ q.support, C (q.coeff i) * X ^ (a ^ i)

variable {q : ℚ[X]}

theorem dirichlet_phaseLift (a : ℕ) (q : ℚ[X]) (z : ℂ) :
    dirichlet (phaseLift a q) z = aeval (term a z) q := by
  conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
  rw [phaseLift, ← dirichletLinear_apply, map_sum, map_sum]
  simp only [dirichletLinear_apply, dirichlet_C_mul_X_pow, term_pow,
    map_mul, aeval_C, map_pow, aeval_X, eq_ratCast]

private theorem degree_phaseLift (ha : 2 ≤ a) (hq : q ≠ 0) :
    (phaseLift a q).natDegree = a ^ q.natDegree := by
  have he : (phaseLift a q).coeff (a ^ q.natDegree) = q.leadingCoeff := by
    rw [phaseLift, finsetSum_coeff, Finset.sum_eq_single_of_mem q.natDegree
      (natDegree_mem_support_of_ne_zero hq)]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, leadingCoeff]
    · intro i _ hi
      rw [coeff_C_mul_X_pow, ite_eq_right ((pow_right_strictMono₀ (show 1 < a from ha)).injective.ne
        hi.symm)]
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (le_natDegree_of_mem_supp _ hi))
  · exact le_natDegree_of_ne_zero (he ▸ leadingCoeff_ne_zero.mpr hq)

private theorem chainTest_false_of_degree (hb : 2 ≤ a) (hp : 0 < p.natDegree)
    (hD : p.natDegree < a) : chainTest a p = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  have hc := (chainTest_eq_true_iff hb).mp ht _ hp (Nat.not_dvd_of_pos_of_lt hp hD)
  unfold chainCoeff chainSumUpTo at hc
  rw [Finset.sum_eq_single_of_mem 0 (by simp), pow_zero, mul_one] at hc
  · exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp) hc
  · intro j _ hj
    apply coeff_eq_zero_of_natDegree_lt
    apply hD.trans_le
    apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (show 1 ≤ j by omega)

/-- One polynomial blinds the entire two-sided menu at the first failing degree. -/
theorem blind_menu (ha : 2 ≤ a) (hh : 0 < h) (hc : coverage h M < h) :
    ∃ p : ℚ[X], p.coeff 0 = 0 ∧ p.natDegree = a ^ coverage h M ∧
      chainTest (a ^ h) p = false ∧ ∀ s ∈ M, ∀ j : ℤ,
        Removable (quotient (a ^ h) p) (mode (a ^ h) (s.1 + ↑s.2 * j)) := by
  have hq : phasePoly h M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ cyclotomic_ne_zero i ℚ
  have he := degree_phaseLift ha hq
  rw [degree_phasePoly] at he
  refine ⟨phaseLift a (phasePoly h M), ?_, he, ?_, ?_⟩
  · rw [phaseLift, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_C_mul_X_pow, ite_eq_right (show 0 < a ^ i by positivity).ne]
  · exact chainTest_false_of_degree (power_base ha hh) (he.symm ▸ by positivity)
      (he.trans_lt (Nat.pow_lt_pow_right ha hc))
  · intro s hs j
    rw [removable_iff (power_base ha hh), dirichlet_phaseLift, phasePoly_eval ha hh hs j]

/-- With sufficiently many rational constraints every class polynomial is zero. -/
theorem chainTest_iff_menuTests (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ coverage h M ∨ D < a ^ coverage h M)
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    chainTest (a ^ h) p = true ↔ MenuTests a h D M p := by
  have hb := power_base ha hh
  refine ⟨fun ht _ _ _ _ ↦ (removable_iff hb).mpr
    (dirichlet_eq_zero_of_chainTest hb hp ht _), fun ht ↦ (chainTest_eq_true_iff hb).mpr ?_⟩
  intro n _ hn
  by_cases hnD : n ≤ D
  · obtain ⟨m, hm, i, hi, rfl⟩ := mem_classHeads ha hn hnD
    suffices he : classPoly a h p m = 0 by
      simpa [coeff_classPoly, hi] using congrArg (fun q : ℚ[X] ↦ q.coeff i) he
    by_contra he
    have hl := natDegree_le_of_dvd (phasePoly_dvd ha hh hd hp hD hm ht) he
    rw [degree_phasePoly] at hl
    apply leadingCoeff_ne_zero.mpr he
    rw [leadingCoeff, coeff_classPoly]
    split
    · rename_i hj
      have hm0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
      exact chainCoeff_eq_zero_of_lt hb ((hD.trans_lt (hc.resolve_left
        (not_le.mpr (hl.trans_lt hj)))).trans_le
          ((Nat.pow_le_pow_right (by omega : 0 < a) hl).trans (Nat.le_mul_of_pos_left _ hm0)))
    · rfl
  · exact chainCoeff_eq_zero_of_lt hb (hD.trans_lt (not_le.mp hnD))

/-- The threshold is necessary even for infinite sampling, and sufficient for the
finite block lengths specified in `MenuTests`. -/
theorem coverage_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ coverage h M ∨ D < a ^ coverage h M ↔
      ∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
        (chainTest (a ^ h) p = true ↔ MenuTests a h D M p) := by
  refine ⟨fun hc _ ↦ chainTest_iff_menuTests ha hh hd hc, fun ht ↦ ?_⟩
  by_contra! hc
  obtain ⟨p, hp, he, hf, hz⟩ := blind_menu ha hh hc.1
  have ht' := (ht p hp (he.trans_le hc.2)).mpr fun s hs j _ ↦ by simpa using hz s hs j
  simp [hf] at ht'

/-- Equality of the sampled residues recovers every head total. -/
theorem chainCoeff_eq_of_menu (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ coverage h M ∨ D < a ^ coverage h M)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (he : ∀ s ∈ M, ∀ j < phasePeriod h s.2 * (D - D / a),
      residue (a ^ h) p (s.1 + ↑(s.2 * j)) = residue (a ^ h) q (s.1 + ↑(s.2 * j)))
    (hm : 0 < m) (hn : ¬ a ^ h ∣ m) :
    chainCoeff (a ^ h) p m = chainCoeff (a ^ h) q m := by
  have hb := power_base ha hh
  have hD := (natDegree_sub_le p q).trans (max_le hpD hqD)
  have ht : MenuTests a h D M (p - q) := by
    intro s hs j hj
    rw [removable_iff hb, dirichlet_sub, sub_eq_zero]
    exact (div_left_inj₀ (log_ne_zero hb)).mp (he s hs j hj)
  have hh' := (chainTest_iff_menuTests ha hh hd hc (by simp [hp, hq]) hD).mpr ht
  have hz := (chainTest_eq_true_iff hb).mp hh' m hm hn
  rw [chainCoeff_eq_chainSumUpTo hb hm hD] at hz
  simp only [chainSumUpTo, coeff_sub, Finset.sum_sub_distrib, sub_eq_zero] at hz
  rw [chainCoeff_eq_chainSumUpTo hb hm hpD, chainCoeff_eq_chainSumUpTo hb hm hqD]
  exact hz

/-- Rational dependence modulo algebraic numbers is detected by the same residues. -/
theorem isAlgebraic_sum_iff_menu {ι : Type*} [Fintype ι] {r : ι → ℚ[X]} {x : ℝ}
    (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ coverage h M ∨ D < a ^ coverage h M)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (w : ι → ℚ) :
    IsAlgebraic ℚ (∑ i, (w i : ℝ) * weighted (a ^ h) (r i) x) ↔
      ∀ s ∈ M, ∀ j < phasePeriod h s.2 * (D - D / a),
        ∑ i, w i • residue (a ^ h) (r i) (s.1 + ↑(s.2 * j)) = 0 := by
  have hb := power_base ha hh
  have hp : (∑ i, w i • r i).coeff 0 = 0 := by simp [hr]
  have hdeg : (∑ i, w i • r i).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans (hD i)
  rw [← weighted_sum_smul hb hr hx, isAlgebraic_weighted_iff_chainTest hb hp hx hxa,
    chainTest_iff_menuTests ha hh hd hc hp hdeg]
  simp only [MenuTests, Tests, removable_iff hb, ← residue_sum_smul]
  simp only [residue, div_eq_zero_iff, log_ne_zero hb, or_false]

end TDCSG.Continuation.Mahler.Poles.Stride
