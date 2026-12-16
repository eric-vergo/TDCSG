/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPhaseKernel

/-!
# Algebraic integer obstructions to Mahler sampling
-/

@[expose] public section

open Polynomial Set ComplexConjugate

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase

variable {a b h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p q : ℂ[X]}

variable {realOnly : Bool}

/-- The monic polynomial cutting out the detected phase set. -/
def vanishing (a h : ℕ) (s : Finset ℕ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (root a h i))

theorem vanishing_monic (a h : ℕ) (s : Finset ℕ) : (vanishing a h s).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

theorem degree_vanishing (a h : ℕ) (s : Finset ℕ) : (vanishing a h s).natDegree = s.card := by
  rw [vanishing, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]
  simp

theorem integral_vanishing (ha : 2 ≤ a) (hh : 0 < h) (s : Finset ℕ) (n : ℕ) :
    IsIntegral ℤ ((vanishing a h s).coeff n) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [vanishing, Finset.prod_empty, coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert i s hi ih =>
    have hr : IsIntegral ℤ (root a h i) := by
      apply IsIntegral.of_pow hh
      rw [root, ← term_pow, term_mode (power_base ha hh)]
      exact isIntegral_one
    rw [vanishing, Finset.prod_insert hi, mul_comm, ← vanishing]
    cases n with
    | zero =>
      rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C]
      exact isIntegral_zero.sub ((ih 0).mul hr)
    | succ n =>
      rw [coeff_mul_X_sub_C]
      exact (ih n).sub ((ih _).mul hr)

private theorem mirror_twice {i : ℕ} (hi : i < h) :
    (h - (h - i) % h) % h = i := by
  by_cases he : i = 0
  · simp [he]
  rw [Nat.mod_eq_of_lt (show h - i < h by omega), Nat.sub_sub_self hi.le, Nat.mod_eq_of_lt hi]

theorem allowed_vanishing (ha : 2 ≤ a) (hh : 0 < h) (M : Finset (ℕ × ℕ)) :
    Allowed realOnly (vanishing a h (detected realOnly h M)) := by
  rintro rfl
  have hm (i : ℕ) (hi : i ∈ detected true h M) : (h - i) % h ∈ detected true h M := by
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [mirror_twice (indices_lt hh hj)]
    exact indices_subset true h M hj
  have he : (vanishing a h (detected true h M)).map (conj : ℂ →+* ℂ) =
      vanishing a h (detected true h M) := by
    rw [vanishing, Polynomial.map_prod]
    apply Finset.prod_bij (fun i _ ↦ (h - i) % h) hm
    · intro i hi j hj hij
      simpa only [mirror_twice (detected_lt hh hi), mirror_twice (detected_lt hh hj)]
        using congrArg (fun n ↦ (h - n) % h) hij
    · exact fun i hi ↦ ⟨_, hm i hi, mirror_twice (detected_lt hh hi)⟩
    · intro i hi
      rw [Polynomial.map_sub, map_X, map_C, root_conj ha hh (detected_lt hh hi)]
  intro i
  simpa only [coeff_map] using congrArg (fun r : ℂ[X] ↦ r.coeff i) he

/-- Lift the phase variable to the geometric sequence of exponents. -/
def lift (a : ℕ) (q : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ q.support, C (q.coeff i) * X ^ (a ^ i)

theorem coeff_lift (ha : 2 ≤ a) (q : ℂ[X]) (i : ℕ) :
    (lift a q).coeff (a ^ i) = q.coeff i := by
  have hinj := (pow_right_strictMono₀ (show 1 < a from ha)).injective
  simp only [lift, finsetSum_coeff, coeff_C_mul_X_pow, hinj.eq_iff, Finset.sum_ite_eq,
    mem_support_iff, ne_eq, ite_not, ite_eq_right_iff]
  exact Eq.symm

theorem degree_lift (ha : 2 ≤ a) (hq : q ≠ 0) :
    (lift a q).natDegree = a ^ q.natDegree := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right (by omega) (le_natDegree_of_mem_supp _ hi))
  · apply le_natDegree_of_ne_zero
    rw [coeff_lift ha]
    exact leadingCoeff_ne_zero.mpr hq

theorem coeff_lift_eq_zero (hn : ∀ i : ℕ, m ≠ a ^ i) : (lift a q).coeff m = 0 := by
  rw [lift, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_C_mul_X_pow, ite_eq_right (hn i)]

theorem sample_lift (a b : ℕ) (q : ℂ[X]) (z : ℤ) :
    sample b (lift a q) z = q.eval (term a (mode b z)) / Real.log b := by
  let L : ℂ[X] →ₗ[ℂ] ℂ :=
    lsum fun n ↦ LinearMap.toSpanSingleton ℂ ℂ (residue b (X ^ n) z)
  have he (p : ℂ[X]) : sample b p z = L p := by
    simp [sample, L, lsum_apply, sum_def]
  rw [he, lift, map_sum, eval_eq_sum, sum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [C_mul_X_pow_eq_monomial, ← he]
  simp [sample, support_monomial _ (mem_support_iff.mp hi), residue, dirichlet_X_pow, term_pow,
    mul_div_assoc]

private theorem not_cancels (hp : 0 < p.natDegree) (hD : p.natDegree < b) :
    ¬ Cancels b p := by
  intro ht
  have hc := ht _ hp (Nat.not_dvd_of_pos_of_lt hp hD)
  unfold total at hc
  rw [Finset.sum_eq_single_of_mem 0 (by simp), pow_zero, mul_one] at hc
  · exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp) hc
  · intro j _ hj
    apply coeff_eq_zero_of_natDegree_lt
    apply hD.trans_le
    apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ j by omega)

/-- Algebraic integer amplitudes already witness failure at the first missed degree.
The same input defeats the entire two-sided menu. -/
theorem blind (ha : 2 ≤ a) (hh : 0 < h) (hc : (detected realOnly h M).card < h) :
    ∃ p : ℂ[X], Allowed realOnly p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      p.coeff 0 = 0 ∧ p.natDegree = a ^ (detected realOnly h M).card ∧ ¬ Cancels (a ^ h) p ∧
      ∀ s ∈ M, ∀ j : ℤ, sample (a ^ h) p (s.1 + ↑s.2 * j) = 0 := by
  let s := detected realOnly h M
  have hd := degree_lift ha (vanishing_monic a h s).ne_zero
  rw [degree_vanishing] at hd
  refine ⟨lift a (vanishing a h s), ?_, ?_, coeff_lift_eq_zero (fun i ↦
    (show 0 < a ^ i by positivity).ne), hd, not_cancels (hd.symm ▸ by positivity)
      (hd.trans_lt (Nat.pow_lt_pow_right ha hc)), ?_⟩
  · intro hr n
    by_cases hn : ∃ i, n = a ^ i
    · obtain ⟨i, rfl⟩ := hn
      rw [coeff_lift ha]
      exact allowed_vanishing ha hh M hr i
    · rw [coeff_lift_eq_zero (not_exists.mp hn), map_zero]
  · intro n
    by_cases hn : ∃ i, n = a ^ i
    · obtain ⟨i, rfl⟩ := hn
      rw [coeff_lift ha]
      exact integral_vanishing ha hh s i
    · rw [coeff_lift_eq_zero (not_exists.mp hn)]
      exact isIntegral_zero
  · intro t ht j
    obtain ⟨i, hi, he⟩ := row_root ha hh ht j
    rw [sample_lift, ← he, vanishing, eval_prod, Finset.prod_eq_zero
      (indices_subset realOnly h M hi) (by simp), zero_div]

end TDCSG.Continuation.Mahler.Poles.Stride.Phase
