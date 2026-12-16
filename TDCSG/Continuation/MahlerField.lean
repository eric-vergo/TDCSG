/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerFieldRoots

/-!
# Sharp Mahler sampling over a field embedded in the complex numbers
-/

@[expose] public section

open Polynomial

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative

variable {K : Type*} [Field K] [Algebra K ℂ] {a h D m : ℕ} {M : Finset (ℕ × ℕ)} {p q : K[X]}

private theorem eval_block_iff (a h m i : ℕ) (p : K[X]) :
    (block a h (p.map (algebraMap K ℂ)) m).eval (root a h i) = 0 ↔
    minpoly K (root a h i) ∣ ∑ r ∈ Finset.range h,
      C (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff (m * a ^ r * (a ^ h) ^ j)) * X ^ r := by
  rw [minpoly.dvd_iff, aeval_def, ← eval_map]
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, map_sum, Polynomial.map_pow,
    map_X, block, total, coeff_map, natDegree_map_eq_of_injective (algebraMap K ℂ).injective]

/-- Auxiliary constant-phase rows. The tests on these rows will follow from the actual data. -/
private def rows (K : Type*) [Field K] [Algebra K ℂ] (a h : ℕ) (M : Finset (ℕ × ℕ)) :=
  (orbitSet K a h M).image fun i ↦ (i, h)

private theorem good_rows (hh : 0 < h) :
    ∀ s ∈ rows K a h M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2) := by
  intro s hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  simp only [hh, Nat.gcd_self, Nat.div_self hh, true_and]
  exact fun _ hq hd ↦ (hq.not_dvd_one hd).elim

private theorem indices_rows (hh : 0 < h) :
    detected false h (rows K a h M) = orbitSet K a h M := by
  ext i
  simp only [detected, Bool.false_eq_true, ↓reduceIte, indices, Finset.mem_biUnion,
    rows, Finset.mem_image, phasePeriod]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, l, hl, rfl⟩
    simpa [Nat.mod_eq_of_lt ((mem_orbitSet K).mp hj).1] using hj
  · intro hi
    exact ⟨_, ⟨_, hi, rfl⟩, 0, Finset.mem_range.mpr (phasePeriod_pos hh h),
      by simp [Nat.mod_eq_of_lt ((mem_orbitSet K).mp hi).1]⟩

private theorem tests_rows (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    Tests a h D M (p.map (algebraMap K ℂ)) ↔
      Tests a h D (rows K a h M) (p.map (algebraMap K ℂ)) := by
  have hr : Allowed false (p.map (algebraMap K ℂ)) := by simp [Allowed]
  have hz : (p.map (algebraMap K ℂ)).coeff 0 = 0 := by simp [coeff_map, hp]
  have hl := (natDegree_map_eq_of_injective (algebraMap K ℂ).injective p).trans_le hD
  rw [Phase.tests_iff_eval ha hh hd hr hz hl, Phase.tests_iff_eval ha hh (good_rows hh) hr hz hl,
    indices_rows hh]
  simp only [eval_block_iff]
  constructor
  · intro ht m hm i hi
    obtain ⟨_, j, hj, he⟩ := (mem_orbitSet K).mp hi
    rw [← he]
    exact ht m hm j hj
  · exact fun ht m hm i hi ↦ ht m hm i (subset_orbitSet K a hh M hi)

/-- The kernel in every degree, including degrees beyond the recovery threshold. -/
theorem tests_iff_dvd (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    Tests a h D M (p.map (algebraMap K ℂ)) ↔ ∀ m ∈ classHeads a D,
      (annihilator K a h M).map (algebraMap K ℂ) ∣ block a h (p.map (algebraMap K ℂ)) m := by
  have hr : Allowed false (p.map (algebraMap K ℂ)) := by simp [Allowed]
  rw [tests_rows ha hh hd hp hD, Phase.tests_iff_dvd ha hh (good_rows hh) hr
    (by simp [coeff_map, hp]) ((natDegree_map_eq_of_injective
      (algebraMap K ℂ).injective p).trans_le hD), indices_rows hh, map_annihilator K ha hh]

theorem cancels_iff_tests (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ (orbitSet K a h M).card ∨ D < a ^ (orbitSet K a h M).card)
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    Cancels (a ^ h) (p.map (algebraMap K ℂ)) ↔ Tests a h D M (p.map (algebraMap K ℂ)) := by
  rw [tests_rows ha hh hd hp hD]
  rw [← indices_rows hh] at hc
  exact Phase.cancels_iff_tests ha hh (good_rows hh) hc (by simp [Allowed])
    (by simp [coeff_map, hp]) ((natDegree_map_eq_of_injective
      (algebraMap K ℂ).injective p).trans_le hD)

/-- Recover any positive chain total by testing the difference. -/
theorem total_eq_of_samples (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hc : h ≤ (orbitSet K a h M).card ∨ D < a ^ (orbitSet K a h M).card)
    (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) (hpD : p.natDegree ≤ D) (hqD : q.natDegree ≤ D)
    (he : ∀ s ∈ M, ∀ j < phasePeriod h s.2 * (D - D / a),
      sample (a ^ h) (p.map (algebraMap K ℂ)) (s.1 + ↑(s.2 * j)) =
        sample (a ^ h) (q.map (algebraMap K ℂ)) (s.1 + ↑(s.2 * j)))
    (hm : 0 < m) (hn : ¬ a ^ h ∣ m) :
    total (a ^ h) (p.map (algebraMap K ℂ)) m = total (a ^ h) (q.map (algebraMap K ℂ)) m := by
  have ht : Tests a h D M ((p - q).map (algebraMap K ℂ)) := by
    intro s hs j hj
    rw [Polynomial.map_sub, sample_sub, he s hs j hj, sub_self]
  have hs := (tests_rows ha hh hd (by simp [hp, hq])
    ((natDegree_sub_le p q).trans (max_le hpD hqD))).mp ht
  rw [← indices_rows hh] at hc
  have hdeg := natDegree_map_eq_of_injective (algebraMap K ℂ).injective
  apply Phase.total_eq_of_samples ha hh (good_rows hh) hc (by simp [Allowed]) (by simp [Allowed])
    (by simp [coeff_map, hp]) (by simp [coeff_map, hq]) ((hdeg p).trans_le hpD)
    ((hdeg q).trans_le hqD) _ hm hn
  simpa only [Tests, Polynomial.map_sub, sample_sub, sub_eq_zero] using hs

/-- Replace each phase monomial of degree `i` in the annihilator by `X ^ (a ^ i)`. -/
def obstruction (K : Type*) [Field K] [Algebra K ℂ] (a h : ℕ) (M : Finset (ℕ × ℕ)) : K[X] :=
  ∑ i ∈ (annihilator K a h M).support, C ((annihilator K a h M).coeff i) * X ^ (a ^ i)

theorem map_obstruction (K : Type*) [Field K] [Algebra K ℂ] (ha : 2 ≤ a) (hh : 0 < h)
    (M : Finset (ℕ × ℕ)) :
    (obstruction K a h M).map (algebraMap K ℂ) = lift a (vanishing a h (orbitSet K a h M)) := by
  rw [← map_annihilator K ha hh]
  simp only [obstruction, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    lift, support_map_of_injective _ (algebraMap K ℂ).injective, coeff_map]

private theorem top_total (ha : 2 ≤ a) {S : Finset ℕ} (hc : S.card < h) :
    total (a ^ h) (lift a (vanishing a h S)) (a ^ S.card) = 1 := by
  rw [total, Finset.sum_eq_single_of_mem 0 (by simp), pow_zero, mul_one, coeff_lift ha]
  · simpa [leadingCoeff, degree_vanishing] using (vanishing_monic a h S).leadingCoeff
  · intro j _ hj
    apply coeff_eq_zero_of_natDegree_lt
    rw [degree_lift ha (vanishing_monic _ _ _).ne_zero, degree_vanishing]
    exact (Nat.pow_lt_pow_right ha hc).trans_le ((show a ^ h ≤ (a ^ h) ^ j by
      simpa using Nat.pow_le_pow_right (by positivity : 0 < a ^ h) (show 1 ≤ j by omega)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))

/-- An explicit algebraic integer obstruction on the entire two-sided menu. Its top
chain has total one. No hypothesis on the strides is needed for this direction. -/
theorem blind (ha : 2 ≤ a) (hh : 0 < h) (hc : (orbitSet K a h M).card < h) :
    let p := obstruction K a h M
    let r := p.map (algebraMap K ℂ)
    (∀ n, IsIntegral ℤ (p.coeff n)) ∧ p.coeff 0 = 0 ∧
      p.natDegree = a ^ (orbitSet K a h M).card ∧
      total (a ^ h) r (a ^ (orbitSet K a h M).card) = 1 ∧ ¬ Cancels (a ^ h) r ∧
      ∀ s ∈ M, ∀ j : ℤ, sample (a ^ h) r (s.1 + ↑s.2 * j) = 0 := by
  dsimp only
  rw [← natDegree_map_eq_of_injective (algebraMap K ℂ).injective, map_obstruction K ha hh,
    degree_lift ha (vanishing_monic _ _ _).ne_zero, degree_vanishing]
  refine ⟨?_, ?_, rfl, top_total ha hc, ?_, ?_⟩
  · intro n
    rw [← isIntegral_algebraMap_iff (B := ℂ), ← coeff_map, map_obstruction K ha hh]
    by_cases hn : ∃ i, n = a ^ i
    · obtain ⟨i, rfl⟩ := hn
      rw [coeff_lift ha]
      exact integral_vanishing ha hh _ i
    · rw [coeff_lift_eq_zero (not_exists.mp hn)]
      exact isIntegral_zero
  · apply (algebraMap K ℂ).injective
    rw [← coeff_map, map_obstruction K ha hh, map_zero (algebraMap K ℂ)]
    exact coeff_lift_eq_zero fun i ↦ (show 0 < a ^ i by positivity).ne
  · intro ht
    have hz := ht _ (by positivity) (Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right ha hc))
    rw [top_total ha hc] at hz
    exact one_ne_zero hz
  · intro s hs j
    obtain ⟨i, hi, he⟩ := row_root ha hh hs j
    rw [sample_lift, ← he, vanishing, eval_prod, Finset.prod_eq_zero
      (subset_orbitSet K a hh M hi) (by simp), zero_div]

/-- Relative conjugacy gives the exact degree threshold over any embedded field. -/
theorem orbit_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ (orbitSet K a h M).card ∨ D < a ^ (orbitSet K a h M).card ↔
      ∀ p : K[X], p.coeff 0 = 0 → p.natDegree ≤ D →
        (Cancels (a ^ h) (p.map (algebraMap K ℂ)) ↔ Tests a h D M (p.map (algebraMap K ℂ))) := by
  refine ⟨fun hc _ ↦ cancels_iff_tests ha hh hd hc, fun ht ↦ ?_⟩
  by_contra! hc
  obtain ⟨_, hp, he, _, hf, hz⟩ := blind ha hh hc.1
  exact hf ((ht _ hp (he.trans_le hc.2)).mpr fun s hs j _ ↦ by simpa using hz s hs j)

/-- Requiring algebraic integer coefficients does not improve the threshold. -/
theorem integral_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    h ≤ (orbitSet K a h M).card ∨ D < a ^ (orbitSet K a h M).card ↔
      ∀ p : K[X], (∀ n, IsIntegral ℤ (p.coeff n)) →
        p.coeff 0 = 0 → p.natDegree ≤ D →
        (Cancels (a ^ h) (p.map (algebraMap K ℂ)) ↔ Tests a h D M (p.map (algebraMap K ℂ))) := by
  refine ⟨fun hc _ _ ↦ cancels_iff_tests ha hh hd hc, fun ht ↦ ?_⟩
  by_contra! hc
  obtain ⟨hi, hp, he, _, hf, hz⟩ := blind ha hh hc.1
  exact hf ((ht _ hi hp (he.trans_le hc.2)).mpr fun s hs j _ ↦ by simpa using hz s hs j)

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative
