/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tiling

/-! # Public checks for the golden Bell decoder -/

noncomputable section

open TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak TDCSG.Tiling.GoldenLeak
open TDCSG.Tiling.GoldenBell
open scoped InnerProductSpace

namespace GoldenBellCheck

/-- The matching interval starts at the first allowed length for `m = 6`. -/
theorem worst_at_threshold :
    ∃ k : Fin 132, (∀ l : Fin 132, bellLoss 6 l ≤ bellLoss 6 k) ∧
      1 / 5184 ≤ bellLoss 6 k ∧ bellLoss 6 k ≤ 1 / 1296 ∧
      ∃ D : Decoder Bool (Survivor k) Bool, Decodes 6 k D ∧
        infidelity (column 6 132) false true bellBasis k D = bellLoss 6 k := by
  obtain ⟨k, hk, hl, hu, D, hD, he⟩ := worst_site (m := 6) (n := 132) (by decide) (by decide)
  norm_num at hl hu
  exact ⟨k, hk, hl, hu, D, hD, he⟩

/-- The converse applies to an arbitrary finite decoder environment, including
one with fewer labels than the exhibited decoder uses. -/
theorem first_site_converse (D : Decoder Bool (Survivor (0 : Fin 133)) Unit) :
    1 / 5184 ≤ infidelity (column 6 133) false true bellBasis 0 D := by
  have h := bellLoss_ge (m := 6) (k := (0 : Fin 133)) (by decide) (by decide) (by decide)
  norm_num at h
  exact h.trans (loss_le_infidelity D)

/-- The last affected site still has nonzero Bell loss a site before the blind tail. -/
theorem last_bad_first_good :
    0 < bellLoss 6 (11 : Fin 133) ∧ bellLoss 6 (12 : Fin 133) = 0 := by
  constructor
  · exact lt_of_lt_of_le (by norm_num)
      (bellLoss_ge (by decide : 0 < 6) (by decide) (by decide))
  · exact (bellLoss_eq_zero_iff (by decide : 0 < 6) (by decide) _).2 (by decide)

/-- A degenerate cut has only two occupied branches. Its optimal Bell loss is one half. -/
theorem degenerate_cut :
    bellLoss 1 (0 : Fin 12) = 1 / 2 ∧
      ∃ D : Decoder Bool (Survivor (0 : Fin 12)) Bool,
        infidelity (column 1 12) false true bellBasis 0 D = 1 / 2 := by
  have hd := mass_difference 1 (0 : Fin 12)
  norm_num [weight] at hd
  have ht (i : Bool) := probability_total (m := 1) (by decide) (by decide) (0 : Fin 12) i
  have hp : probability 1 (0 : Fin 12) false true - probability 1 (0 : Fin 12) true true = 1 := by
    simpa only [probability_true] using hd
  have h₀ : probability 1 (0 : Fin 12) false false = 0 := by
    linarith only [hp, ht false, probability_nonneg 1 (0 : Fin 12) true true,
      probability_nonneg 1 (0 : Fin 12) false false]
  have h₁ : probability 1 (0 : Fin 12) true true = 0 := by
    linarith only [hp, ht false, probability_nonneg 1 (0 : Fin 12) true true,
      probability_nonneg 1 (0 : Fin 12) false false]
  have h : bellLoss 1 (0 : Fin 12) = 1 / 2 := by
    rw [bellLoss_eq_coherence (by decide) (by decide)]
    simp [coherence, h₀, h₁]
  obtain ⟨D, hD⟩ := exists_decodes (m := 1) (by decide) (by decide) (0 : Fin 12)
  exact ⟨h, D, hD.infidelity_eq.trans h⟩

/-- An off-diagonal reference entry sees the same attenuation as a logical cross term. -/
theorem cross_with_reference {D : Decoder Bool (Survivor (0 : Fin 133)) Bool} (hD : Decodes 6 0 D)
    (X : (Bool × Fin 3) → (Bool × Fin 3) → ℂ) :
    (∑ i : Bool, ∑ j : Bool, X (i, 0) (j, 2) *
      ⟪env D (branch (column 6 133) {0}) j true,
        env D (branch (column 6 133) {0}) i false⟫_ℂ) =
      X (false, 0) (true, 2) * ((1 - 2 * bellLoss 6 (0 : Fin 133) : ℝ) : ℂ) := by
  have hc : coherence 6 (0 : Fin 133) false true = 1 - 2 * bellLoss 6 (0 : Fin 133) := by
    rw [bellLoss_eq_coherence (by decide) (by decide)]
    ring
  simpa only [hc] using hD.reference X false true 0 2

#print axioms exists_word_bit
#print axioms probability_eq_sum
#print axioms probability_lower
#print axioms exists_decodes
#print axioms Decodes.matrix_units
#print axioms Decodes.reference
#print axioms loss_le_infidelity
#print axioms Decodes.infidelity_eq
#print axioms bellLoss_eq_sum
#print axioms bellLoss_eq_coherence
#print axioms bellLoss_le
#print axioms bellLoss_eq_zero_iff
#print axioms bellLoss_ge
#print axioms inverse_fourth
#print axioms worst_site
#print axioms worst_at_threshold
#print axioms first_site_converse
#print axioms last_bad_first_good
#print axioms degenerate_cut
#print axioms cross_with_reference

end GoldenBellCheck
