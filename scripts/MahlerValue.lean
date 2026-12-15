/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Checks for polynomial power-orbit values and sparse returns
-/

namespace MahlerValueChecks

open ComplexConjugate Filter Polynomial TDCSG.Continuation.ExceptionalReading
  TDCSG.Continuation.Mahler TDCSG.Continuation.PrincipalFloor

open scoped Topology

/-- The algebraic case telescopes at base three. -/
theorem telescoping {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weighted 3 (X - X ^ 3) x = x := by
  have h : (X - X ^ 3 : ℚ[X]) = X - X.comp (X ^ 3) := by rw [X_comp]
  simpa using weighted_of_coboundary (by decide) h hx

/-- Every positive monomial yields transcendental values at the allowed algebraic arguments. -/
theorem monomial_values {b m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ha : IsAlgebraic ℚ x) :
    Transcendental ℚ (weighted b (X ^ m) x) := by
  intro hy
  have hr : (X ^ m : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow, hm.ne]
  obtain ⟨q, hq⟩ := (isAlgebraic_weighted_iff hb hr hx ha).mp hy
  have h := congrArg (aeval (1 : ℝ)) hq
  simp [aeval_comp] at h

/-- The argument zero gives an algebraic value for the dyadic polynomial. -/
theorem endpoint : weighted 2 X (0 : ℝ) = 0 := by
  simp [weighted, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]

/-- A degree-one auxiliary polynomial controls the remainder after the first dyadic term. -/
theorem first_dyadic_remainder :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), |dyadic t - t| ≤ B * t ^ 2 := by
  have hs : partialSum 2 X 2 = (X + X ^ 2 : ℚ[X]) := by
    norm_num [partialSum, Finset.sum_range_succ]
  have h : X ^ 2 ∣ (X - C (X : ℚ[X])).eval (partialSum 2 X 2) := by simp [hs]
  obtain ⟨B, hB, hB'⟩ := exists_auxiliary_bound (by decide) coeff_X_zero h
  exact ⟨B, hB, fun t ht ↦ by
    simpa [weighted, dyadic, eval₂_sub, eval₂_X, eval₂_C] using hB' t ht⟩

/-- The result applies to the actual collision infimum. -/
theorem threshold_value : Transcendental ℚ (sInf collisions) := by
  rw [sInf_collisions]
  exact transcendental_threshold

/-- A single hit is possible in the finite case. -/
theorem isolated_hit {x : ℝ} (hx : 0 < x) :
    {j | (X : (ℚ[X])[X]).eval₂ (aeval (x ^ 2 ^ j)).toRingHom (trail 2 X x 0 j) = 0} =
      ({0} : Set ℕ) := by
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eval₂_X, trail, aeval_X,
    zero_sub, neg_eq_zero]
  constructor
  · intro h
    by_contra hj
    exact (Finset.sum_pos (fun i _ ↦ pow_pos hx _) ⟨0, Finset.mem_range.mpr
      (Nat.pos_of_ne_zero hj)⟩).ne' h
  · rintro rfl
    simp

/-- For the dyadic recurrence a nonzero polynomial can hit only finitely many samples. -/
theorem finite_dyadic_hits {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℝ) {P : (ℚ[X])[X]} (hP : P ≠ 0) :
    {j | P.eval₂ (aeval (x ^ 2 ^ j)).toRingHom (trail 2 X x y j) = 0}.Finite :=
  finite_hits_of_not_coboundary (by decide) coeff_X_zero hx hP
    (fun ⟨q, hq⟩ ↦ X_ne_coboundary (by decide) q hq)

/-- The exact threshold reading determines every character row up to global conjugation. -/
theorem threshold_reading_iff {n m : ℕ} [NeZero n] [NeZero m]
    (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m) :
    reading χ threshold = reading ψ threshold ↔
      (∀ i : ℕ, χ i = ψ i) ∨ ∀ i : ℕ, χ i = conj (ψ i) := by
  constructor
  · intro he
    by_contra h
    exact transcendental_threshold (algebraic_irrational (χ := χ) (ψ := ψ) h
      ⟨threshold_mem, he⟩).1
  · intro h
    by_contra he
    exact inequivalent_of_ne he h

/-- Equal rows at different levels have exactly equal threshold readings. -/
theorem equal_readings_distinct_levels :
    reading (1 : DirichletCharacter ℂ 5) threshold =
      reading (1 : DirichletCharacter ℂ 25) threshold := by
  change principal 5 threshold = principal 25 threshold
  apply (principal_eq_iff (by decide) (by decide) ⟨threshold_mem.1, le_rfl⟩).mpr
  intro p hp
  rw [show 25 = 5 ^ 2 by decide, hp.prime.dvd_pow_iff_dvd (by decide)]

/-- The exact distinction has no uniform positive gap over all levels. -/
theorem no_uniform_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℕ, p.Prime ∧ principal p threshold ≠ principal 1 threshold ∧
      |principal p threshold - principal 1 threshold| < ε := by
  choose p hp hp' using fun N : ℕ ↦ Nat.exists_infinite_primes (N + 1)
  have hc (N i : ℕ) (hi : 0 < i) (hiN : i ≤ N) : i.Coprime (p N) := by
    rw [Nat.coprime_comm, (hp' N).coprime_iff_not_dvd]
    exact fun hd ↦ (Nat.lt_of_succ_le (hp N)).not_ge ((Nat.le_of_dvd hi hd).trans hiN)
  have ht := tendsto_multiples (n := 1) (d := p) (by decide) (fun N ↦ (hp' N).pos) hc
    threshold_mem
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨p N, hp' N, fun he ↦ ?_, ?_⟩
  · have hd := (principal_eq_iff (hp' N).pos (by decide) ⟨threshold_mem.1, le_rfl⟩).mp he
    exact (hp' N).not_dvd_one ((hd _ (hp' N)).mp (dvd_refl _))
  · simpa only [one_mul, Real.norm_eq_abs] using hN

#print axioms isAlgebraic_weighted_iff
#print axioms transcendental_threshold
#print axioms all_of_infinite_hits
#print axioms threshold_reading_iff
#print axioms no_uniform_gap

end MahlerValueChecks
