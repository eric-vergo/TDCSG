/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent checks for the triangle filter and base-512 sample distance -/

namespace TDCSG.Review.FilterSample

open Walls.TriangleFilter

private theorem address_one_I : Function.Injective (address 1 Complex.I) := by
  intro i j h
  apply Prod.ext
  · exact_mod_cast (show (i.1 : ℝ) = (j.1 : ℝ) by
      simpa [address, zsmul_eq_mul, Complex.mul_re] using congrArg Complex.re h)
  · exact_mod_cast (show (i.2 : ℝ) = (j.2 : ℝ) by
      simpa [address, zsmul_eq_mul, Complex.mul_im] using congrArg Complex.im h)

/-- A fixed independent mask with nonconstant phases attains the cubic estimate
and excludes the square estimate with the same residual exponent. -/
theorem fixed_mask_threshold :
    (∃ K : ℝ, 0 < K ∧ Power 1 Complex.I 1 Complex.I (-1) 3 2 K) ∧
    ¬ ∃ K : ℝ, 0 < K ∧ Power 1 Complex.I 1 Complex.I (-1) 2 2 K := by
  have hab : ‖(-1 : ℂ)‖ < ‖(1 : ℂ)‖ + ‖Complex.I‖ := by simp
  have hac : ‖Complex.I‖ < ‖(1 : ℂ)‖ + ‖(-1 : ℂ)‖ := by simp
  have hbc : ‖(1 : ℂ)‖ < ‖Complex.I‖ + ‖(-1 : ℂ)‖ := by simp
  exact ⟨(independent_iff address_one_I hab hac hbc 3 2).mpr (by decide),
    fun h ↦ (by decide : ¬ 3 * 2 ≤ 2 * 2) ((independent_iff address_one_I hab hac hbc 2 2).mp h)⟩

/-- The first two taps cancel at a coincident address, leaving a shift that has
a linear bound. The uniform obstruction does not apply to each fixed mask. -/
theorem coincident_tap_linear_bound : Power 0 1 1 (-1) 1 1 1 1 := by
  intro f ε _ _ he x
  simpa using he (x - 1)

/-- A fixed distinct-site cancellation mask fails the linear bound for every constant. -/
theorem distinct_tap_linear_obstruction (K : ℝ) (hK : 0 < K) :
    ¬ Power 1 2 1 Complex.I (-(1 + Complex.I)) 1 1 K := by
  intro h
  obtain ⟨f, ε, _, hf, hm, he, hfail⟩ :=
    line_lower (u := 1) (v := Complex.I) (w := -(1 + Complex.I))
      (by simp) (m := 1) (d := 1) (by decide) K hK
  exact hfail.not_ge (h (f := f) (ε := ε) hf hm he 0)

/-- The balance estimate applies at zero residual and at every positive order. -/
theorem zero_residual_balance {d : ℕ} (hd : 0 < d) {x M C : ℝ}
    (hx : 0 ≤ x) (hm : x ≤ M) (hC : 0 < C)
    (h : ∀ k : ℕ, x ≤ C * (M / ((2 : ℝ) ^ k) ^ d)) : x = 0 := by
  have hb := balance hd hx hm (ε := 0) le_rfl hC (fun k ↦ by simp only [mul_zero, add_zero]; exact h k)
  rw [zero_pow hd.ne', mul_zero] at hb
  exact (pow_eq_zero_iff (Nat.succ_ne_zero d)).mp (le_antisymm hb (by positivity))

/-- At `L = 2r` distinct frequencies in the support can give the same samples. -/
theorem grid_endpoint_aliasing :
    ∃ P : Poly, Inside P 1 ∧ P ≠ 0 ∧ ∀ j ∈ grid 2, sample (L := 2) (by decide) j P = 0 := by
  let P : Poly := AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (-1, 0) 1
  refine ⟨P, (inside_single (by simp [box])).sub (inside_single (by simp [box])), ?_, ?_⟩
  · intro h
    have hc := congrArg (fun Q : Poly ↦ Q.coeff (1, 0)) h
    norm_num [P, AddMonoidAlgebra.coeff_single] at hc
  · intro j _
    have hz : (root 2 j.1) ^ 2 = 1 := by
      unfold root
      rw [← pow_mul, Nat.mul_comm, pow_mul,
        (Complex.isPrimitiveRoot_exp 2 (by decide)).pow_eq_one, one_pow]
    have hunit : root 2 j.1 * root 2 j.1 = 1 := by simpa [sq] using hz
    have hi : root 2 j.1 = (root 2 j.1)⁻¹ := eq_inv_of_mul_eq_one_left hunit
    simpa [P, sample] using sub_eq_zero.mpr hi

end TDCSG.Review.FilterSample

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.Review

open Polynomial Finset
open scoped Classical

/-- Two candidates each fitting a received word with at most five errors
have the same totals. -/
theorem recover_from_five_errors {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (received : ℕ → ℂ)
    (hpe : (times.filter fun t : ℕ ↦ sample 512 (mapped p) (t : ℤ) ≠ received t).card ≤ 5)
    (hqe : (times.filter fun t : ℕ ↦ sample 512 (mapped q) (t : ℤ) ≠ received t).card ≤ 5) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  classical
  let A := times.filter fun t : ℕ ↦ sample 512 (mapped p) (t : ℤ) ≠ received t
  let B := times.filter fun t : ℕ ↦ sample 512 (mapped q) (t : ℤ) ≠ received t
  have hsub : times.filter (fun t : ℕ ↦ sample 512 (mapped p) (t : ℤ) ≠
      sample 512 (mapped q) (t : ℤ)) ⊆ A ∪ B := by
    intro t ht
    obtain ⟨ht, hne⟩ := mem_filter.mp ht
    by_cases h : sample 512 (mapped p) (t : ℤ) = received t
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, fun h' ↦ hne (h.trans h'.symm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)
  have hdist : sampleDistance p q ≤ 10 :=
    (card_le_card hsub).trans ((card_union_le A B).trans (add_le_add hpe hqe))
  by_contra hne
  exact (by decide : ¬ 12 ≤ 10) ((sample_distance_least.1 p q hp hq hne).trans hdist)

/-- The twelve positions in one congruence class can agree for distinct totals. -/
theorem twelve_explicit_survivors_ambiguous :
    ∃ (T : Finset ℕ) (p q : E[X]), T ⊆ times ∧ T.card = 12 ∧ Valid 8 p ∧ Valid 8 q ∧
      totals 512 (mapped p) ≠ totals 512 (mapped q) ∧
      ∀ t ∈ T, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ) := by
  let T := times.filter fun t ↦ t % 3 = 2
  let p : E[X] := C 1 * pencil 2
  have hp : Valid 8 p := valid_pencil 1 2
  have hq : Valid 8 (0 : E[X]) := by simp [Valid]
  refine ⟨T, p, 0, filter_subset _ _, by decide, hp, hq, ?_, ?_⟩
  · rw [ne_eq, totals_at_cap_iff hp hq]
    intro h
    have hd : sampleDistance p 0 = 12 := pencil_distance (s := 2) (c := 1) (by decide) one_ne_zero
    simp [h, sampleDistance] at hd
  · intro t ht
    apply (difference_eq_zero_iff p 0 t).mp
    rw [sub_zero]
    exact (pencil_zero_iff (s := 2) (c := 1) one_ne_zero).mpr (mem_filter.mp ht).2

/-- A word can lie six errors away from each of two inputs with different totals. -/
theorem six_errors_ambiguous :
    ∃ (p q : E[X]) (received : ℕ → ℂ), Valid 8 p ∧ Valid 8 q ∧
      totals 512 (mapped p) ≠ totals 512 (mapped q) ∧
      (times.filter fun t : ℕ ↦ sample 512 (mapped p) (t : ℤ) ≠ received t).card = 6 ∧
      (times.filter fun t : ℕ ↦ sample 512 (mapped q) (t : ℤ) ≠ received t).card = 6 := by
  obtain ⟨p, q, hp, hq, hne, hd⟩ := sample_distance_least.2
  let D := times.filter fun t : ℕ ↦ sample 512 (mapped p) (t : ℤ) ≠ sample 512 (mapped q) (t : ℤ)
  have hD : D.card = 12 := hd
  obtain ⟨A, hAD, hA⟩ := exists_subset_card_eq (show 6 ≤ D.card by omega)
  let received (t : ℕ) := if t ∈ A then sample 512 (mapped q) (t : ℤ)
    else sample 512 (mapped p) (t : ℤ)
  have hleft : times.filter (fun t : ℕ ↦ sample 512 (mapped p) (t : ℤ) ≠ received t) = A := by
    ext t
    by_cases ht : t ∈ A
    · have h := mem_filter.mp (hAD ht)
      simp [received, ht, h.1, h.2]
    · simp [received, ht]
  have hright : times.filter (fun t : ℕ ↦ sample 512 (mapped q) (t : ℤ) ≠ received t) = D \ A := by
    ext t
    by_cases ht : t ∈ A
    · simp [received, ht]
    · simp [D, received, ht, ne_comm]
  refine ⟨p, q, received, hp, hq, hne, hleft ▸ hA, ?_⟩
  rw [hright, card_sdiff_of_subset hAD, hD, hA]

/-- A seven-position pattern with row counts `3,3,1` has four actual differences. -/
theorem seven_pattern_extreme_row_counts :
    let S : Finset (Fin 12) := {0, 3, 6, 1, 4, 7, 2}
    ∃ hS : SevenPattern S, differences S = {3, 6, 4, 7} ∧
      (differenceMatrix S hS.card_differences).det ≠ 0 := by
  exact ⟨by decide, by decide, difference_certificate _ (by decide) _⟩

/-- Seven specific single-sample agreements force equal totals by producing a whole row
and then using the remaining agreement to distinguish the two phase classes. -/
theorem recover_from_seven_and_opposite {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (hseven : ∀ t : Fin 12, t ∈ ({0, 3, 6, 1, 4, 7, 2} : Finset (Fin 12)) →
      sample 512 (mapped p) (1 + 3 * (t : ℕ)) = sample 512 (mapped q) (1 + 3 * (t : ℕ)))
    (hother : sample 512 (mapped p) 2 = sample 512 (mapped q) 2) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  let S : Finset (Fin 12) := {0, 3, 6, 1, 4, 7, 2}
  have hS : SevenPattern S := by decide
  have hv : Valid 8 (mapped (p - q)) := by
    refine ⟨by simp [mapped, hp.1, hq.1], ?_⟩
    exact natDegree_map_le.trans ((natDegree_sub_le _ _).trans (max_le hp.2 hq.2))
  have hz : ∀ t ∈ S, sample 512 (mapped (p - q)) (1 + 3 * (t : ℕ)) = 0 :=
    fun t ht ↦ (difference_eq_zero_iff p q _).mpr (hseven t ht)
  refine recover_of_row_and_opposite_sample hp hq (s := 1) (t := 2) (by decide) (by decide)
    (fun j ↦ (difference_eq_zero_iff p q _).mp ?_) hother
  have h := whole_row_of_seven difference_certificate hv hS 1 hz (t := 0) (by decide)
    (3 * (j : ℕ)) (by simp)
  convert h using 2
  push_cast
  ring

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512.Review

#print axioms TDCSG.Review.FilterSample.fixed_mask_threshold
#print axioms TDCSG.Review.FilterSample.coincident_tap_linear_bound
#print axioms TDCSG.Review.FilterSample.distinct_tap_linear_obstruction
#print axioms TDCSG.Review.FilterSample.zero_residual_balance
#print axioms TDCSG.Review.FilterSample.grid_endpoint_aliasing

open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512 in
#print axioms Review.recover_from_five_errors
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512 in
#print axioms Review.twelve_explicit_survivors_ambiguous
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512 in
#print axioms Review.six_errors_ambiguous
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512 in
#print axioms Review.seven_pattern_extreme_row_counts
open TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512 in
#print axioms Review.recover_from_seven_and_opposite
