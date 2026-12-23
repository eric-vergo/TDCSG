/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # One-site tests for the triangular golden code -/

noncomputable section

open TDCSG.Physics TDCSG.Tiling.Distance
open TDCSG.Physics.Code (overlap)
open TDCSG.Tiling.FactorLeak TDCSG.Tiling.GoldenLeak
open scoped ComplexConjugate

namespace GoldenLeakCheck

variable {m n : ℕ}

/-- Expectation in the encoded input of any matrix on site `k`. -/
def read (V : Bool → (Fin n → Bool) → ℂ) (k : Fin n) (c : Bool → ℂ)
    (A : Bool → Bool → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j *
    ∑ e, ∑ f, A e f * unitGram V {k} (fun _ ↦ e) (fun _ ↦ f) i j

private theorem diagonal {V : Bool → (Fin n → Bool) → ℂ} (h : IsCode V)
    (k : Fin n) (i b : Bool) :
    unitGram V {k} (fun _ ↦ b) (fun _ ↦ b) i i =
      if b then (mass (V i) k : ℂ) else 1 - mass (V i) k := by
  have hd : unitGram V {k} (fun _ ↦ b) (fun _ ↦ b) i i =
      ↑(∑ w, if w k = b then ‖V i w‖ ^ 2 else 0 : ℝ) := by
    have h' := congrFun (congrFun (cylinder_eq V {k} (fun _ ↦ b)) i) i
    rw [show (split {k} (fun _ ↦ b)).1 = (fun _ ↦ b) by rfl] at h'
    simpa only [cylinder, Finset.mem_singleton, forall_eq, Complex.ofReal_sum,
      apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self] using h'.symm
  rw [hd]
  cases b
  · have ht : ∑ w, (if w k = false then ‖V i w‖ ^ 2 else 0) + mass (V i) k = 1 := by
      rw [mass, ← Finset.sum_add_distrib, ← total_mass (show overlap (V i) (V i) = 1 by
        simp [h i i])]
      exact Finset.sum_congr rfl fun w _ ↦ by cases w k <;> simp
    rw [eq_sub_of_add_eq ht, Complex.ofReal_sub, Complex.ofReal_one]
    rfl
  · rfl

theorem read_eq (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) (c : Bool → ℂ)
    (hc : overlap c c = 1) (A : Bool → Bool → ℂ) :
    read (column m n) k c A =
      A false false + (A true true - A false false) *
        mass (mix (column m n false) (column m n true) c) k := by
  have diag (b i : Bool) := diagonal (isCode hm hn) k i b
  have he (b d i j : Bool) : unitGram (column m n) {k} (fun _ ↦ b) (fun _ ↦ d) i j =
      if b = d ∧ i = j then
        (if b then (mass (column m n i) k : ℂ) else 1 - mass (column m n i) k) else 0 := by
    split
    · rename_i h
      rw [← h.1, ← h.2, diag]
    · rename_i h
      apply gram_zero hm hn
      rcases not_and_or.mp h with hb | hi
      · exact Or.inl fun h' ↦ hb (congrFun h' ⟨k, Finset.mem_singleton_self k⟩)
      · exact Or.inr hi
  simp only [overlap, Fintype.sum_bool] at hc
  simp only [read, Fintype.sum_bool, he, Bool.true_eq_false, Bool.false_eq_true,
    true_and, false_and, ite_true, ite_false, mul_zero, zero_add, add_zero,
    mass_mix hm hn, Complex.ofReal_add, Complex.ofReal_mul, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  linear_combination A false false * hc

/-- Any one-site observable, with its gap scaled by the difference of its diagonal entries. -/
theorem read_bound (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) (c d : Bool → ℂ)
    (A : Bool → Bool → ℂ) (hc : overlap c c = 1) (hd : overlap d d = 1) :
    ‖read (column m n) k c A - read (column m n) k d A‖ ≤
      ‖A true true - A false false‖ / (m : ℝ) ^ 2 := by
  rw [read_eq hm hn k c hc, read_eq hm hn k d hd, add_sub_add_left_eq_sub,
    ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (all_inputs hm hn k c d hc hd) (norm_nonneg _)

theorem mass_equal_iff (hm : 0 < m) (k : Fin n) :
    mass (column m n false) k = mass (column m n true) k ↔ 2 * m ≤ k.val := by
  rw [← sub_eq_zero, mass_difference, sub_eq_zero, weight, weight,
    div_left_inj₀ (by positivity), Nat.cast_inj]
  omega

/-- The receiver knows which one site was lost and keeps all other sites. -/
theorem singleton_iff (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) :
    Recoverable (column m n) {k} ↔ 2 * m ≤ k.val := by
  have h := isCode hm hn
  rw [h.recoverable_iff, detects_iff, ← mass_equal_iff hm]
  constructor
  · intro hd
    obtain ⟨z, hz⟩ := hd (fun _ ↦ true) (fun _ ↦ true)
    have h₀ := hz false false
    have h₁ := hz true true
    rw [diagonal h] at h₀ h₁
    simp only [ite_true] at h₀ h₁
    exact Complex.ofReal_inj.mp (h₀.trans h₁.symm)
  intro he e f
  by_cases hef : e = f
  · subst f
    let b := e ⟨k, Finset.mem_singleton_self k⟩
    have hb : e = (fun _ ↦ b) := by
      funext x
      exact congrArg e (Subtype.ext (Finset.mem_singleton.mp x.property))
    rw [hb]
    refine ⟨if b then (mass (column m n true) k : ℂ) else 1 - mass (column m n true) k,
      fun i j ↦ ?_⟩
    split
    · subst j
      rw [diagonal h]
      cases i <;> simp [he]
    · exact gram_zero hm hn _ _ _ _ _ (.inr (by assumption))
  · exact ⟨0, fun i j ↦ by simp [gram_zero hm hn k e f i j (.inl hef)]⟩

/-- A register beyond the sufficient threshold for a quarter gap. -/
theorem length_37 : Quiet 37 (1 / 4) := by
  rw [show (1 : ℝ) / 4 = 1 / (↑(2 : ℕ) : ℝ) ^ 2 by norm_num]
  exact attain (by decide) (by decide)

theorem opposite_signs :
    mass (column 2 37 false) 1 - mass (column 2 37 true) 1 = 1 / 4 ∧
    mass (column 2 37 false) 2 - mass (column 2 37 true) 2 = -1 / 4 := by
  rw [mass_difference, mass_difference]
  norm_num [weight]

theorem last_bad_first_good :
    ¬ Recoverable (column 2 37) {3} ∧ Recoverable (column 2 37) {4} := by
  rw [singleton_iff (by decide) (by decide), singleton_iff (by decide) (by decide)]
  decide

/-- Changing the two phases never changes any one-site bit probability. -/
theorem phase_blind (hm : 0 < m) (hn : 24 * m - 12 ≤ n)
    (k : Fin n) (c d : Bool → ℂ) (h : ∀ i, ‖c i‖ = ‖d i‖) :
    mass (mix (column m n false) (column m n true) c) k =
      mass (mix (column m n false) (column m n true) d) k := by
  rw [mass_mix hm hn, mass_mix hm hn, h, h]

#print axioms cut_injective
#print axioms exists_separates
#print axioms word_record
#print axioms bit_difference
#print axioms word_identify
#print axioms sum_weight
#print axioms weight_step
#print axioms column_record
#print axioms isCode
#print axioms gram_zero
#print axioms mass_difference
#print axioms mass_mix
#print axioms all_inputs
#print axioms first_site
#print axioms attain
#print axioms Quiet.lower
#print axioms inverse_square
#print axioms read_eq
#print axioms read_bound
#print axioms mass_equal_iff
#print axioms singleton_iff
#print axioms length_37
#print axioms opposite_signs
#print axioms last_bad_first_good
#print axioms phase_blind

end GoldenLeakCheck
