/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarField

/-!
# A simultaneous estimate with a second, small grid error
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Finset Matrix

noncomputable section

variable {F J I C : Type*} [Fintype F] [Fintype J] [Nonempty J] [Fintype I]
    (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

open Classical in
/-- Charge a second error at any one available cut. -/
theorem recovery_rank (T : J → (∀ x, L (p x)) → ℂ) {S : C → Set F} (i : C)
    (n : ℕ) (hn : 2 ≤ n) (hs : Compatible S) (E : (∀ x, L (p x)) → ℂ)
    (he : ∀ a, ∃ z : ℤ, (shared ℂ p L - ∑ j, T j - E) a = n * (z : ℂ)) :
    Recovery (shared ℂ p L) T S
      (1 - ((flatten E (S i)).rank : ℝ) / Fintype.card (Crossing p L (S i))) := by
  refine simultaneous p L T S _ fun c ↦ ?_
  let T' : J ⊕ Unit → (∀ x, L (p x)) → ℂ := Sum.elim T (fun _ ↦ E)
  let c' : J ⊕ Unit → C := Sum.elim c (fun _ ↦ i)
  have h := assigned_mod p L T' (S := S ∘ c') n hn (fun a b ↦ hs (c' a) (c' b)) (by
    simpa only [T', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      ← sub_sub] using he)
  rw [sub_le_iff_le_add]
  simp only [T', c', Function.comp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique] at h
  convert! h using 3

variable {D : F → Type*} [∀ x, Fintype (D x)]

open Classical in
/-- The number of occupied rows is at most the number of nonzero entries. -/
theorem rank_support (E : (∀ x, D x) → ℂ) (U : Set F) :
    (flatten E U).rank ≤ #{a | E a ≠ 0} := by
  let A : Finset (∀ x, D x) := {a | E a ≠ 0}
  refine ((flatten E U).rank_le_card_of_support_subset
    (A.image fun a (i : U) ↦ a i) ?_).trans card_image_le
  intro r hr
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hr
  exact mem_image.mpr ⟨merge U r b, mem_filter.mpr ⟨mem_univ _, hb⟩,
    funext fun i ↦ dite_eq_left i.2⟩

open Classical in
/-- A nonzero grid entry has squared magnitude at least the squared mesh. -/
theorem rank_grid (E : (∀ x, D x) → ℂ) (U : Set F) (b : ℕ)
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z) :
    ((flatten E U).rank : ℝ) ≤ ((2 : ℝ) ^ b) ^ 2 * mass E := by
  refine (Nat.cast_le.mpr (rank_support E U)).trans ?_
  let A : Finset (∀ x, D x) := {a | E a ≠ 0}
  have h (a) (ha : a ∈ A) : (1 : ℝ) ≤ ((2 : ℝ) ^ b) ^ 2 * ‖E a‖ ^ 2 := by
    obtain ⟨z, hz⟩ := hg a
    have hn : (z : ℂ) ≠ 0 := hz ▸ mul_ne_zero (by norm_num) (mem_filter.mp ha).2
    have hz' : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
      have hi : 1 ≤ |z| := Int.one_le_abs (by exact_mod_cast hn)
      rw [Complex.norm_intCast]
      exact_mod_cast hi
    rw [← mul_pow]
    apply one_le_pow₀
    simpa [norm_mul] using (hz.symm ▸ hz' : (1 : ℝ) ≤ ‖(2 : ℂ) ^ b * E a‖)
  unfold mass
  rw [mul_sum]
  have hl := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, mul_one] at hl
  exact hl.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity))

open Classical in
/-- Two errors: an unbounded divisible term and a Frobenius-small dyadic term.
The retained fraction can be vacuous for a fine mesh. -/
theorem recovery_grid (T : J → (∀ x, L (p x)) → ℂ) {S : C → Set F} (i : C)
    (n b : ℕ) (hn : 2 ≤ n) (hs : Compatible S) (E : (∀ x, L (p x)) → ℂ) (ε : ℝ)
    (he : ∀ a, ∃ z : ℤ, (shared ℂ p L - ∑ j, T j - E) a = n * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    (hm : mass E ≤ ε ^ 2 * mass (shared ℂ p L)) :
    Recovery (shared ℂ p L) T S
      (1 - ((2 : ℝ) ^ b) ^ 2 * (ε ^ 2 * mass (shared ℂ p L)) /
        Fintype.card (Crossing p L (S i))) := by
  obtain ⟨j, hj⟩ := recovery_rank p L T i n hn hs E he
  refine ⟨j, fun k ↦ le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right ?_ (by positivity)) _) (by positivity)) (hj k)⟩
  exact (rank_grid E (S i) b hg).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end

end TDCSG.Tensor.Laminar.Arithmetic
