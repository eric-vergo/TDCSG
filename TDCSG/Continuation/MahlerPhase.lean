/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPhaseBlind

/-!
# Sharp thresholds for real and complex Mahler residue samples
-/

@[expose] public section

open Polynomial Set ComplexConjugate

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase

variable {a b h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p q : ℂ[X]}

variable {realOnly : Bool}

/-- The complex totals extend the original rational chain coefficients. -/
theorem total_rat (b : ℕ) (r : ℚ[X]) (m : ℕ) :
    total b (r.map (algebraMap ℚ ℂ)) m = (chainCoeff b r m : ℂ) := by
  rw [total, natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  simp [chainCoeff, chainSumUpTo, coeff_map]

theorem cancels_rat_iff (hb : 2 ≤ b) (r : ℚ[X]) :
    Cancels b (r.map (algebraMap ℚ ℂ)) ↔ chainTest b r = true := by
  simp [Cancels, total_rat, chainTest_eq_true_iff hb]

/-- On rational inputs the tests are precisely the original removability tests. -/
theorem tests_rat_iff (ha : 2 ≤ a) (hh : 0 < h) (D : ℕ) (M : Finset (ℕ × ℕ)) (r : ℚ[X]) :
    Tests a h D M (r.map (algebraMap ℚ ℂ)) ↔ MenuTests a h D M r := by
  have hb := power_base ha hh
  simp only [Tests, MenuTests, Stride.Tests, sample_rat, removable_iff hb, residue, div_eq_zero_iff,
    log_ne_zero hb, or_false]

/-- All invisible inputs, also when the phase set is too small for recovery. -/
theorem tests_iff_dvd (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hr : Allowed realOnly p) (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    Tests a h D M p ↔ ∀ m ∈ classHeads a D,
      vanishing a h (detected realOnly h M) ∣ block a h p m := by
  rw [tests_iff_eval ha hh hd hr hp hD]
  constructor
  · intro ht m hm
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      exact (sub_ne_zero_of_ne (fun he ↦ hij (root_injOn ha hh
        (detected_lt hh hi) (detected_lt hh hj) he))).isUnit
    · exact fun i hi ↦ dvd_iff_isRoot.mpr (ht m hm i hi)
  · intro ht m hm i hi
    exact dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ hi).trans (ht m hm))

private theorem total_zero (hb : 0 < b) (hD : p.natDegree < m) : total b p m = 0 := by
  exact Finset.sum_eq_zero fun j _ ↦ coeff_eq_zero_of_natDegree_lt
    (hD.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))

private theorem block_zero_of_cancels (ha : 2 ≤ a) (hm : m ∈ classHeads a D)
    (hc : Cancels (a ^ h) p) : block a h p m = 0 := by
  have hm0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
  ext i
  rw [coeff_block, coeff_zero]
  split
  · rename_i hi
    apply hc _ (by positivity)
    intro hd
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hi
    rw [hl, add_assoc, add_comm, pow_add, mul_dvd_mul_iff_right (by positivity : a ^ i ≠ 0)] at hd
    exact (Finset.mem_filter.mp hm).2 (dvd_trans (dvd_pow_self a (by omega)) hd)
  · rfl

private theorem block_zero_of_tests (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ (detected realOnly h M).card ∨ D < a ^ (detected realOnly h M).card)
    (hr : Allowed realOnly p) (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D)
    (ht : Tests a h D M p) (hm : m ∈ classHeads a D) : block a h p m = 0 := by
  by_contra he
  have hl := natDegree_le_of_dvd ((tests_iff_dvd ha hh hd hr hp hD).mp ht m hm) he
  rw [degree_vanishing] at hl
  apply leadingCoeff_ne_zero.mpr he
  rw [leadingCoeff, coeff_block]
  split
  · rename_i hj
    have hm0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    exact total_zero (by positivity)
      ((hD.trans_lt (hc.resolve_left (not_le.mpr (hl.trans_lt hj)))).trans_le
        ((Nat.pow_le_pow_right (by omega : 0 < a) hl).trans (Nat.le_mul_of_pos_left _ hm0)))
  · rfl

/-- Detection for a given input under the degree or phase count condition. -/
theorem cancels_iff_tests (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ (detected realOnly h M).card ∨ D < a ^ (detected realOnly h M).card)
    (hr : Allowed realOnly p) (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    Cancels (a ^ h) p ↔ Tests a h D M p := by
  constructor
  · intro ht
    apply (tests_iff_eval ha hh hd hr hp hD).mpr
    intro m hm i _
    rw [block_zero_of_cancels ha hm ht, eval_zero]
  · intro ht n _ hn
    by_cases hnD : n ≤ D
    · obtain ⟨m, hm, i, hi, rfl⟩ := mem_classHeads ha hn hnD
      have he := block_zero_of_tests ha hh hd hc hr hp hD ht hm
      simpa [coeff_block, hi] using congrArg (fun r : ℂ[X] ↦ r.coeff i) he
    · exact total_zero (by positivity) (hD.trans_lt (not_le.mp hnD))

/-- The same finite samples recover every positive head total. -/
theorem total_eq_of_samples (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ (detected realOnly h M).card ∨ D < a ^ (detected realOnly h M).card)
    (hr : Allowed realOnly p) (hr' : Allowed realOnly q)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (he : ∀ s ∈ M, ∀ j < phasePeriod h s.2 * (D - D / a),
      sample (a ^ h) p (s.1 + ↑(s.2 * j)) = sample (a ^ h) q (s.1 + ↑(s.2 * j)))
    (hm : 0 < m) (hn : ¬ a ^ h ∣ m) : total (a ^ h) p m = total (a ^ h) q m := by
  have hb := power_base ha hh
  have hD := (natDegree_sub_le p q).trans (max_le hpD hqD)
  have ht : Tests a h D M (p - q) := by
    intro s hs j hj
    rw [sample_sub, he s hs j hj, sub_self]
  have hrq : Allowed realOnly (p - q) := by
    intro e n
    rw [coeff_sub, map_sub, hr e, hr' e]
  have hz := (cancels_iff_tests ha hh hd hc hrq (by simp [hp, hq]) hD).mpr ht m hm hn
  rw [total_eq_sum hb hm hD] at hz
  simp only [coeff_sub, Finset.sum_sub_distrib, sub_eq_zero] at hz
  rw [total_eq_sum hb hm hpD, total_eq_sum hb hm hqD]
  exact hz

/-- Sharp threshold for complex (`false`) and real (`true`) amplitudes. -/
theorem detected_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ (detected realOnly h M).card ∨ D < a ^ (detected realOnly h M).card ↔
      ∀ p : ℂ[X], Allowed realOnly p → p.coeff 0 = 0 → p.natDegree ≤ D →
        (Cancels (a ^ h) p ↔ Tests a h D M p) := by
  refine ⟨fun hc _ ↦ cancels_iff_tests ha hh hd hc, fun ht ↦ ?_⟩
  by_contra! hc
  obtain ⟨p, hr, _, hp, he, hf, hz⟩ := blind ha hh hc.1
  exact hf ((ht p hr hp (he.trans_le hc.2)).mpr fun s hs j _ ↦ by simpa using hz s hs j)

/-- Restricting all coefficients to algebraic integers leaves the threshold unchanged. -/
theorem integral_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ (detected realOnly h M).card ∨ D < a ^ (detected realOnly h M).card ↔
      ∀ p : ℂ[X], Allowed realOnly p → (∀ n, IsIntegral ℤ (p.coeff n)) →
        p.coeff 0 = 0 → p.natDegree ≤ D → (Cancels (a ^ h) p ↔ Tests a h D M p) := by
  refine ⟨fun hc _ hr _ ↦ cancels_iff_tests ha hh hd hc hr, fun ht ↦ ?_⟩
  by_contra! hc
  obtain ⟨p, hr, hi, hp, he, hf, hz⟩ := blind ha hh hc.1
  exact hf ((ht p hr hi hp (he.trans_le hc.2)).mpr fun s hs j _ ↦ by simpa using hz s hs j)

/-- Complex inputs use the actual sampled indices. -/
theorem complex_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ (indices h M).card ∨ D < a ^ (indices h M).card ↔
      ∀ p : ℂ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
        (Cancels (a ^ h) p ↔ Tests a h D M p) := by
  simpa [detected, Allowed] using detected_iff (realOnly := false) (D := D) ha hh hd

theorem allowed_iff_real :
    Allowed true p ↔ ∃ r : ℝ[X], r.map Complex.ofRealHom = p := by
  constructor
  · intro hr
    refine ⟨∑ n ∈ p.support, C (p.coeff n).re * X ^ n, ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    rw [Complex.ofRealHom_eq_coe, Complex.conj_eq_iff_re.mp (hr rfl n)]
  · rintro ⟨r, rfl⟩ _ n
    simp [coeff_map]

/-- Real inputs use the union of the sampled indices with their negatives. -/
theorem real_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ (detected true h M).card ∨ D < a ^ (detected true h M).card ↔
      ∀ r : ℝ[X], r.coeff 0 = 0 → r.natDegree ≤ D →
        (Cancels (a ^ h) (r.map Complex.ofRealHom) ↔
          Tests a h D M (r.map Complex.ofRealHom)) := by
  rw [detected_iff ha hh hd]
  have hdeg := natDegree_map_eq_of_injective Complex.ofRealHom.injective
  constructor
  · intro ht r hr hD
    exact ht _ (allowed_iff_real.mpr ⟨r, rfl⟩) (by simp [coeff_map, hr]) ((hdeg r).trans_le hD)
  · intro ht p hr hp hD
    obtain ⟨r, rfl⟩ := allowed_iff_real.mp hr
    exact ht r (by simpa [coeff_map] using hp) ((hdeg r).symm.trans_le hD)

end TDCSG.Continuation.Mahler.Poles.Stride.Phase
