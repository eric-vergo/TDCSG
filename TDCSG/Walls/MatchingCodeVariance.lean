/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeFive

/-!
# The remaining sector with two pairs and one singleton

Fix the first occurrence of a doubled symbol. Sum each row according to the
second occurrence. A transposition test gives the variance of three row entries
at a time. Combining the four tests isolates the Gram matrix of one entry.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.MatchingCode.Five

private def half (x y : Column) : Column := fun i ↦ (x i - y i) / 2

private def Variance (x y z : Column) : Prop :=
  Triple (half x z) (half z y) (half y x)

private theorem isolate (x y z t : Column) (hs : x + y + z + t = 0)
    (h₁ : Variance y z t) (h₂ : Variance x z t) (h₃ : Variance x y t)
    (h₄ : Variance x y z) : x = 0 := by
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs)] at h₁ h₂ h₃
  apply zero_of_rank_one
  unfold Variance Triple ScalarForm gram half at h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.neg_apply, map_div₀, map_sub, map_add, map_neg, map_ofNat]
    at h₁ h₂ h₃ h₄
  unfold ScalarForm gram
  constructor
  · linear_combination 3 * (h₁.1 + h₂.1 + h₃.1 + h₄.1) / 8 - h₁.1
  · linear_combination 3 * (h₁.2 + h₂.2 + h₃.2 + h₄.2) / 8 - h₁.2

variable {α : Type*} {V : Code α}

local macro "perm5" p:term:max : term =>
  `(order $p (by unfold Function.Injective; decide +kernel))

private theorem difference (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    test V σ a b a b c - test V σ a b c b a =
      half (test V σ a b a b c + test V σ a b a c b + test V σ a c a b b)
        (test V σ a b b c a + test V σ a b c b a + test V σ a c b b a) := by
  have h₁ := h.cycle (σ.trans (perm5 ![0, 2, 3, 4, 1])) a b a b c hab hac hbc
  have h₂ := h.cycle (σ.trans (perm5 ![0, 2, 1, 3, 4])) a b a c b hac hab hbc.symm
  have h₃ := h.cycle σ a b a b c hab hac hbc
  have h₄ := h.cycle σ a b a c b hac hab hbc.symm
  funext i
  have e₁ := congrFun h₁ i
  have e₂ := congrFun h₂ i
  have e₃ := congrFun h₃ i
  have e₄ := congrFun h₄ i
  simp only [reindex, Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, half]
    at e₁ e₂ e₃ e₄ ⊢
  linear_combination (e₂ + e₃ - e₁ - e₄) / 2

private theorem variance (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Variance (test V σ a b a b c + test V σ a b a c b + test V σ a c a b b)
      (test V σ a b b a c + test V σ a b c a b + test V σ a c b a b)
      (test V σ a b b c a + test V σ a b c b a + test V σ a c b b a) := by
  have h₁ := difference h σ a b c hab hac hbc
  have h₂ := difference h (σ.trans (perm5 ![0, 1, 3, 4, 2])) a b c hab hac hbc
  have h₃ := difference h (σ.trans (perm5 ![0, 1, 4, 2, 3])) a b c hab hac hbc
  have ht := (h.sector σ a b a b c hab hac hbc).2
  simp only [reindex, Matrix.cons_val] at h₂ h₃
  rw [h₁, h₂, h₃] at ht
  unfold Variance
  simpa only [add_comm, add_left_comm, add_assoc] using ht

private theorem regroup (a b c d e f g h i j k l : Column)
    (h₁ : c + i + e = 0) (h₂ : a + k + f = 0)
    (h₃ : b + l + g = 0) (h₄ : d + j + h = 0) :
    a + b + c + (d + e + f) + (g + h + i) + (j + k + l) = 0 := by
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄

private theorem row_zero (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    test V σ a a b b c + test V σ a a b c b + test V σ a a c b b = 0 := by
  refine isolate _ (test V σ a b a b c + test V σ a b a c b + test V σ a c a b b)
    (test V σ a b b a c + test V σ a b c a b + test V σ a c b a b)
    (test V σ a b b c a + test V σ a b c b a + test V σ a c b b a) ?_
    (variance h σ a b c hab hac hbc) ?_ ?_ ?_
  · have h₁ := h.cycle (σ.trans (perm5 ![0, 2, 3, 4, 1])) a b a c b hac hab hbc.symm
    have h₂ := h.cycle (σ.trans (perm5 ![0, 2, 3, 1, 4])) a b a b c hab hac hbc
    have h₃ := h.cycle (σ.trans (perm5 ![0, 2, 1, 3, 4])) a b a c b hac hab hbc.symm
    have h₄ := h.cycle σ a b a b c hab hac hbc
    simp only [reindex, Matrix.cons_val] at h₁ h₂ h₃
    apply regroup
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  · have hh := variance h (σ.trans (perm5 ![0, 2, 1, 3, 4])) a b c hab hac hbc
    simp only [reindex, Matrix.cons_val] at hh
    simpa only [add_comm, add_left_comm, add_assoc] using hh
  · have hh := variance h (σ.trans (perm5 ![0, 2, 3, 1, 4])) a b c hab hac hbc
    simp only [reindex, Matrix.cons_val] at hh
    simpa only [add_comm, add_left_comm, add_assoc] using hh
  · have hh := variance h (σ.trans (perm5 ![0, 2, 3, 4, 1])) a b c hab hac hbc
    simp only [reindex, Matrix.cons_val] at hh
    simpa only [add_comm, add_left_comm, add_assoc] using hh

private theorem difference_zero (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    test V σ a b a b c = test V σ a b c b a := by
  have h₁ := row_zero h (σ.trans (perm5 ![0, 2, 1, 3, 4])) a b c hab hac hbc
  have h₂ := row_zero h (σ.trans (perm5 ![0, 2, 3, 4, 1])) a b c hab hac hbc
  simp only [reindex, Matrix.cons_val] at h₁ h₂
  apply sub_eq_zero.mp
  rw [difference h σ a b c hab hac hbc, h₁, h₂]
  funext i
  simp [half]

theorem Tests.two_pairs (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    test V σ a b a b c = 0 := by
  have h₁ := difference_zero h σ a b c hab hac hbc
  have h₂ := difference_zero h (σ.trans (perm5 ![2, 1, 0, 3, 4])) a b c hab hac hbc
  have h₃ := row_zero h (σ.trans (perm5 ![2, 0, 3, 1, 4])) b a c hab.symm hbc hac
  simp only [reindex, Matrix.cons_val] at h₂ h₃
  rw [← h₁, ← h₂] at h₃
  funext i
  have he := congrFun h₃ i
  simp only [Pi.add_apply, Pi.zero_apply] at he ⊢
  linear_combination he / 3

end TDCSG.MatchingCode.Five
