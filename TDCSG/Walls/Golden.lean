/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenStep

/-!
# Sharp simultaneous minima for the two projections

For a nonzero weight-zero label a and k ≥ 0,
  ‖proj a‖ ≤ shortChord * (φ - 1)^k ∧ ‖internal a‖ < longChord * φ^(k+1)
if and only if a = ± goldenRoot k i for some i : Fin 5.
With the same physical bound and ‖internal a‖ ≤ (5/2) φ^(k+1), the only
possibilities are the signed roots at scales k and k+1.
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Five.Label

/-- A nonzero integral label of weight zero and squared length below four is a root. -/
theorem exists_basis_sub_basis_of_sq_lt_four {a : Label} (hw : weight a = 0)
    (hn : a ≠ 0) (hs : ∑ j, a j ^ 2 < 4) :
    ∃ i j, i ≠ j ∧ a = basis i - basis j := by
  have heven : Even (∑ j, (a j ^ 2 - a j)) := by
    apply Finset.even_sum
    intro j _
    rcases Int.even_or_odd (a j) with h | h
    · exact (h.pow_of_ne_zero (by decide : 2 ≠ 0)).sub h
    · exact h.pow.sub_odd h
  rw [Finset.sum_sub_distrib, ← weight_apply a, hw, sub_zero, Int.even_iff] at heven
  have hpos (b : Label) (hb : weight b = 0) (hne : b ≠ 0) : ∃ i, 0 < b i := by
    by_contra! h
    apply hne
    funext i
    have hi := Finset.single_le_sum (f := fun j ↦ -b j)
      (fun j _ ↦ neg_nonneg.mpr (h j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, ← weight_apply, hb, neg_zero] at hi
    exact le_antisymm (h i) (neg_nonpos.mp hi)
  obtain ⟨i, hi⟩ := hpos a hw hn
  obtain ⟨j, hj⟩ := hpos (-a) (by simp [hw]) (neg_ne_zero.mpr hn)
  change 0 < -a j at hj
  have hij : i ≠ j := by rintro rfl; omega
  refine ⟨i, j, hij, ?_⟩
  have hs' : ∑ k, (a k - (basis i - basis j) k) ^ 2 ≤ 0 := by
    have he (k : Fin 5) :
        (a k - (basis i - basis j) k) ^ 2 = a k ^ 2 +
          (if k = i then 1 - 2 * a k else 0) + (if k = j then 1 + 2 * a k else 0) := by
      simp only [Pi.sub_apply, basis_apply]
      split_ifs with h₁ h₂
      · exact (hij (h₁.symm.trans h₂)).elim
      all_goals ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega
  funext k
  have hk := (Finset.single_le_sum (f := fun l ↦ (a l - (basis i - basis j) l) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hs'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hk (sq_nonneg _)))

/-- The enlarged window still forces a root by the evenness of the lattice. -/
theorem exists_basis_sub_basis_of_window {a : Label} (hw : weight a = 0) (hn : a ≠ 0)
    (hp : ‖proj a‖ ≤ longChord) (hu : ‖internal a‖ ≤ 5 / 2) :
    ∃ i j, i ≠ j ∧ a = basis i - basis j := by
  apply exists_basis_sub_basis_of_sq_lt_four hw hn
  have h := parseval_five a
  rw [hw, Int.cast_zero] at h
  have hφ : φ < 7 / 4 := by nlinarith [Real.goldenRatio_sq]
  have hsq : ∑ j, (a j : ℝ) ^ 2 < 4 := by
    linarith [(sq_le_sq₀ (norm_nonneg _) longChord_pos.le).mpr hp,
      (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 2)).mpr hu, longChord_sq]
  exact_mod_cast hsq

/-- The inverse on the weight-zero layer is identity plus the adjacent shifts. -/
theorem goldenStep_add_goldenStep {a : Label} (hw : weight a = 0) :
    goldenStep (a + goldenStep a) = a := by
  apply eq_of_weight_proj
  · simp only [weight_goldenStep, map_add, hw, add_zero]
  rw [proj_goldenStep, map_add, proj_goldenStep]
  have h : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  linear_combination proj a * h

/-- Pulling back by the inverse scaling enlarges the physical plane and contracts
the internal plane, with exact reciprocal factors. -/
theorem golden_preimage (k : ℕ) {a : Label} (hw : weight a = 0) :
    ∃ b : Label, weight b = 0 ∧ goldenStep^[k] b = a ∧
      ‖proj b‖ = ‖proj a‖ * φ ^ k ∧ ‖internal a‖ = ‖internal b‖ * φ ^ k := by
  induction k with
  | zero => exact ⟨a, hw, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, he, hp, hu⟩ := ih
    have hinv := goldenStep_add_goldenStep hb
    refine ⟨b + goldenStep b, by simp [weight_goldenStep, hb], ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hinv, he]
    · rw [pow_succ, ← mul_assoc, ← hp]
      have h := norm_proj_goldenStep (b + goldenStep b)
      rw [hinv] at h
      rw [h]
      linear_combination -‖proj (b + goldenStep b)‖ * Real.goldenRatio_sq
    · have h := norm_internal_goldenStep (b + goldenStep b)
      rw [hinv] at h
      rw [hu, h, pow_succ]
      ring

private theorem step_diagonal (i : Fin 5) :
    goldenStep (basis i - basis (i + 2)) = -goldenRoot 0 (i + 3) := by
  change goldenStep (basis i - basis (i + 2)) = -(basis (i + 3) - basis (i + 3 + 1))
  revert i
  decide

private theorem step_small {a : Label} (hw : weight a = 0) (hn : a ≠ 0)
    (hp : ‖proj a‖ ≤ longChord) (hu : ‖internal a‖ ≤ 5 / 2) :
    IsGoldenRoot 0 (goldenStep a) ∨ IsGoldenRoot 1 (goldenStep a) := by
  obtain ⟨i, j, hij, rfl⟩ := exists_basis_sub_basis_of_window hw hn hp hu
  have hcases : ∀ x y : Fin 5, x ≠ y →
      y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2 := by decide
  rcases hcases i j hij with rfl | rfl | rfl | rfl
  · exact .inr ⟨i, .inl rfl⟩
  · rw [← neg_sub, map_neg]
    exact .inr ⟨j, .inr rfl⟩
  · exact .inl ⟨i + 3, .inr (step_diagonal i)⟩
  · rw [← neg_sub, map_neg, step_diagonal, neg_neg]
    exact .inl ⟨j + 3, .inl rfl⟩

variable {k : ℕ} {a : Label}

theorem IsGoldenRoot.norm_proj (h : IsGoldenRoot k a) :
    ‖proj a‖ = shortChord * (φ - 1) ^ k := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact norm_proj_goldenRoot k i
  · rw [map_neg, norm_neg, norm_proj_goldenRoot]

theorem IsGoldenRoot.norm_internal (h : IsGoldenRoot k a) :
    ‖internal a‖ = longChord * φ ^ k := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact norm_internal_goldenRoot k i
  · rw [internal_neg, norm_neg, norm_internal_goldenRoot]

theorem IsGoldenRoot.iterate (h : IsGoldenRoot k a) (n : ℕ) :
    IsGoldenRoot (n + k) (goldenStep^[n] a) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_add]
    obtain ⟨i, he | he⟩ := ih
    · exact ⟨i, .inl (by rw [he, goldenRoot_succ])⟩
    · exact ⟨i, .inr (by rw [he, map_neg, goldenRoot_succ])⟩

/-- The wider window captures just two consecutive golden scales. -/
theorem golden_two_minima (k : ℕ) {a : Label} (hw : weight a = 0) (hn : a ≠ 0)
    (hp : ‖proj a‖ ≤ shortChord * (φ - 1) ^ k)
    (hu : ‖internal a‖ ≤ 5 / 2 * φ ^ (k + 1)) :
    IsGoldenRoot k a ∨ IsGoldenRoot (k + 1) a := by
  obtain ⟨b, hb, he, hp', hu'⟩ := golden_preimage (k + 1) hw
  have hφ := Real.goldenRatio_pos
  have hb' : b ≠ 0 := by
    rintro rfl
    rw [Function.iterate_fixed (map_zero goldenStep)] at he
    exact hn he.symm
  have hbp : ‖proj b‖ ≤ longChord := by
    rw [hp']
    refine (mul_le_mul_of_nonneg_right hp (pow_pos hφ _).le).trans_eq ?_
    rw [pow_succ, ← mul_assoc, mul_assoc shortChord, ← mul_pow,
      show (φ - 1) * φ = 1 by nlinarith [Real.goldenRatio_sq], one_pow, mul_one,
      longChord_eq, mul_comm]
  rw [hu'] at hu
  rw [← he, Function.iterate_succ_apply]
  exact (step_small hb hb' hbp (le_of_mul_le_mul_right hu (pow_pos hφ _))).imp
    (fun h ↦ h.iterate k) (fun h ↦ h.iterate k)

/-- Sharp simultaneous projection bounds classify a single signed decagon of labels. -/
theorem golden_minimum_iff (k : ℕ) {a : Label} (hw : weight a = 0) (hn : a ≠ 0) :
    ‖proj a‖ ≤ shortChord * (φ - 1) ^ k ∧ ‖internal a‖ < longChord * φ ^ (k + 1) ↔
      IsGoldenRoot k a := by
  constructor
  · rintro ⟨hp, hu⟩
    have hD : longChord ≤ 5 / 2 := by
      nlinarith [longChord_sq, Real.goldenRatio_lt_two]
    rcases golden_two_minima k hw hn hp (hu.le.trans
      (mul_le_mul_of_nonneg_right hD (pow_pos Real.goldenRatio_pos _).le)) with h | h
    · exact h
    · exact (h.norm_internal.not_lt hu).elim
  · intro h
    rw [h.norm_proj, h.norm_internal, pow_succ]
    exact ⟨le_rfl, mul_lt_mul_of_pos_left
      (lt_mul_of_one_lt_right (pow_pos Real.goldenRatio_pos _) Real.one_lt_goldenRatio)
      longChord_pos⟩

/-- Any strict improvement in physical length forces the next internal scale. -/
theorem internal_lower_of_proj_lt (k : ℕ) {a : Label} (hw : weight a = 0) (hn : a ≠ 0)
    (hp : ‖proj a‖ < shortChord * (φ - 1) ^ k) :
    longChord * φ ^ (k + 1) ≤ ‖internal a‖ := by
  by_contra! hu
  exact ((golden_minimum_iff k hw hn).mp ⟨hp.le, hu⟩).norm_proj.not_lt hp

end TDCSG.Five.Label

end
