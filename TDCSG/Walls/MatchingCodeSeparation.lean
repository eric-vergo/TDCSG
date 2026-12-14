/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeBridge
import Mathlib.Tactic.IntervalCases

/-!
# Opposite quarter phases separate the three-letter occupancies on six sites
-/

@[expose] public section

noncomputable section

open Finset Complex

namespace TDCSG.MatchingCode.Five

variable {α : Type*} [DecidableEq α]

/-- Opposite quarter phases on two distinct sites. -/
def pairPhase (a b x : α) : ℂ := if x = a then I else if x = b then -I else 1

private def count (f : TripleWord α) (a : α) : ℕ := #{i | f i = a}

private theorem count_le (f : TripleWord α) (a : α) : count f a ≤ 3 := by
  exact (card_filter_le _ _).trans (by simp [Color])

private theorem same_counts (f g : TripleWord α) (h : ∀ a, count f a = count g a) :
    ∃ r : Row, g = f ∘ read r := by
  let p (a : α) : {i // g i = a} ≃ {i // f i = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact (h a).symm)
  let π := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv f))
  obtain ⟨s, hs⟩ := exists_row π
  have he : read s = π := funext hs
  refine ⟨s, ?_⟩
  rw [he]
  funext i
  exact (p (g i) ⟨i, rfl⟩).property.symm

private theorem gain_pair (f : TripleWord α) {a b : α} (h : a ≠ b) :
    gain (pairPhase a b) f = I ^ count f a / I ^ count f b := by
  have he (x : α) :
      pairPhase a b x = (if x = a then I else 1) / (if x = b then I else 1) := by
    by_cases hx : x = a
    · simp [pairPhase, hx, h]
    by_cases hy : x = b
    · rw [pairPhase, ite_eq_right hx, ite_eq_left hy, ite_eq_right hx, ite_eq_left hy,
        eq_div_iff I_ne_zero, neg_mul, I_mul_I, neg_neg]
    simp [pairPhase, hx, hy]
  have hm (a : α) : (∏ i, if f i = a then I else 1) = I ^ count f a := by
    rw [prod_ite]
    simp [count]
  simp only [gain, he, prod_div_distrib, hm]

private theorem power_inj {m n : ℕ} (hm : m ≤ 3) (hn : n ≤ 3) (h : I ^ m = I ^ n) : m = n := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  interval_cases m <;> interval_cases n <;> norm_num [I_pow_three, I_sq] at *

variable [Fintype α]

private theorem total (f : TripleWord α) : ∑ a, count f a = 3 := by
  simp only [count, card_filter]
  rw [sum_comm]
  simp [Color]

/-- On six sites the diagonal kernel only needs to supply the ordered phase
pairs i and −i. Every two distinct multisets of three letters are separated. -/
theorem exists_separating_pair (h : Fintype.card α = 6) (f g : TripleWord α)
    (hne : ¬ ∃ r : Row, g = f ∘ read r) :
    ∃ a b : α, a ≠ b ∧ gain (pairPhase a b) f ≠ gain (pairPhase a b) g := by
  by_contra! he
  have he' (a b : α) :
      I ^ count f a * I ^ count g b = I ^ count g a * I ^ count f b := by
    by_cases hab : a = b
    · rw [hab, mul_comm]
    have ht := he a b hab
    rw [gain_pair _ hab, gain_pair _ hab] at ht
    exact (div_eq_div_iff (pow_ne_zero _ I_ne_zero) (pow_ne_zero _ I_ne_zero)).mp ht
  obtain ⟨a, ha⟩ : ∃ a, count f a + count g a ≤ 1 := by
    by_contra! hn
    have hu : (univ : Finset α).Nonempty := card_pos.mp (by rw [card_univ, h]; decide)
    have hl := sum_lt_sum_of_nonempty hu (fun a _ ↦ hn a)
    rw [sum_add_distrib, total, total, sum_const, card_univ, h] at hl
    norm_num at hl
  have hc := prod_congr (s₁ := univ) (s₂ := univ) rfl (fun b _ ↦ he' a b)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, h,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, total, total] at hc
  have hh := mul_right_cancel₀ (pow_ne_zero 3 I_ne_zero) hc
  have h₁ : count f a = count g a := by
    have hf : count f a ≤ 1 := by omega
    have hg : count g a ≤ 1 := by omega
    have hi6 : I ^ 6 = -1 := by rw [show 6 = 4 + 2 by rfl, pow_add, I_pow_four, I_sq, one_mul]
    interval_cases count f a <;> interval_cases count g a <;> norm_num [hi6] at *
  apply hne
  apply same_counts
  intro b
  have ht := he' b a
  rw [h₁] at ht
  exact power_inj (count_le _ _) (count_le _ _)
    (mul_right_cancel₀ (pow_ne_zero _ I_ne_zero) ht)

omit [DecidableEq α] in
/-- All collective monomials on six sites meet the obstruction hypotheses. -/
theorem rich_monomial (h : Fintype.card α = 6) :
    Rich (fun (_ : Equiv.Perm α) (φ : α → ℂ) ↦ ∀ a, ‖φ a‖ = 1) := by
  classical
  constructor
  · simp
  · intro π φ hφ a
    exact norm_ne_zero_iff.mp (by rw [hφ]; exact one_ne_zero)
  · intro f hf ρ
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f (f ∘ ρ) hf (hf.comp ρ.injective)
    exact ⟨π, fun _ ↦ 1, by simp, hπ⟩
  · intro f g hfg
    obtain ⟨a, b, _, hp⟩ := exists_separating_pair h f g hfg
    refine ⟨_, hp, fun π φ hφ x ↦ ?_⟩
    rw [norm_mul, hφ, one_mul]
    unfold pairPhase
    split_ifs <;> simp

end TDCSG.MatchingCode.Five
