/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarFieldEstimate
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Simultaneous rank recovery with arbitrarily large divisible error
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Finset Matrix

noncomputable section

section
variable {K F I J C : Type*} [Field K] [Fintype F] [Fintype I] [Fintype J]
    (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

/-- A place killing the prescribed integer and all its integer multiples.
A composite modulus works just as well as a prime. -/
theorem exists_place (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : ValuationSubring K, ∀ z : ℤ, A.valuation (n * (z : K)) < 1 := by
  let f := Int.castRingHom K
  let m := f.rangeRestrict (n : ℤ)
  have h : Ideal.span {m} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨⟨y, z, hz⟩, hy⟩ := isUnit_iff_exists_inv.mp hu
    have he : f (n * z) = 1 := by
      rw [map_mul, hz]
      exact congrArg Subtype.val hy
    have hz' : (n : ℤ) * z = 1 := Int.cast_injective (α := K) (by simpa [f] using he)
    have hu' := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨z, hz'⟩)
    omega
  obtain ⟨A, _, ha⟩ := Ideal.image_subset_nonunits_valuationSubring _ h
  refine ⟨A, fun z ↦ A.mem_nonunits_iff.mp (ha ⟨m * f.rangeRestrict z, ?_, ?_⟩)⟩
  · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · change f (n : ℤ) * f z = _
    simp [f]

open Classical in
/-- Arbitrary integral multiples entrywise. No arithmetic assumptions on the summands. -/
theorem assigned_mod [CharZero K] (T : J → (∀ x, L (p x)) → K) {S : J → Set F}
    (n : ℕ) (hn : 2 ≤ n) (hs : Compatible S)
    (he : ∀ a, ∃ z : ℤ, (shared K p L - ∑ j, T j) a = n * (z : K)) :
    1 ≤ ∑ j, ((flatten (T j) (S j)).rank : ℝ) / Fintype.card (Crossing p L (S j)) := by
  obtain ⟨A, h⟩ := exists_place K n hn
  refine assigned p L A.valuation T hs fun a ↦ ?_
  obtain ⟨z, hz⟩ := he a
  rw [hz]
  exact h z

variable [Nonempty J]

open Classical in
/-- Pass from an assigned lower bound to a simultaneous one by contradiction. -/
theorem simultaneous (T : J → (∀ x, L (p x)) → K) (S : C → Set F) (ρ : ℝ)
    (h : ∀ c : J → C, ρ ≤ ∑ j, ((flatten (T j) (S (c j))).rank : ℝ) /
      Fintype.card (Crossing p L (S (c j)))) :
    ∃ j, ∀ i, ρ * (flatten (shared K p L) (S i)).rank ≤
      (Fintype.card J : ℝ) * (flatten (T j) (S i)).rank := by
  by_contra! hn
  choose c hc using hn
  have hm : 0 < (Fintype.card J : ℝ) := by positivity
  have ht (j : J) (_ : j ∈ univ) :
      ((flatten (T j) (S (c j))).rank : ℝ) / Fintype.card (Crossing p L (S (c j))) <
        ρ / Fintype.card J := by
    rw [div_lt_div_iff₀ (by positivity) hm, mul_comm]
    simpa only [(shared_blocks K p L (S (c j))).rank] using hc j
  have he := sum_lt_sum_of_nonempty univ_nonempty ht
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne'] at he
  exact (h c).not_gt he

end

variable {K F I J C : Type*} [Field K] [Fintype F] [Finite I] [Fintype J] [Nonempty J]
    (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

open Classical in
/-- One term retains the reciprocal term-count fraction on every cut over any field. -/
theorem recovery_exact (T : J → (∀ x, L (p x)) → K) {S : C → Set F}
    (hs : Compatible S) (he : shared K p L = ∑ j, T j) :
    ∃ j, ∀ i, (flatten (shared K p L) (S i)).rank ≤
      Fintype.card J * (flatten (T j) (S i)).rank := by
  let := Fintype.ofFinite I
  obtain ⟨j, hj⟩ := simultaneous p L T S 1 fun c ↦
    assigned_exact p L T (S := S ∘ c) (fun i k ↦ hs (c i) (c k)) he
  refine ⟨j, fun i ↦ ?_⟩
  specialize hj i
  rw [one_mul] at hj
  exact_mod_cast hj

/-- The ordinary simultaneous recovery conclusion with an unbounded divisible error. -/
theorem recovery_mod (T : J → (∀ x, L (p x)) → ℂ) {S : C → Set F}
    (n : ℕ) (hn : 2 ≤ n) (hs : Compatible S)
    (he : ∀ a, ∃ z : ℤ, (shared ℂ p L - ∑ j, T j) a = n * (z : ℂ)) :
    Recovery (shared ℂ p L) T S 1 := by
  let := Fintype.ofFinite I
  exact simultaneous p L T S 1 fun c ↦
    assigned_mod p L T (S := S ∘ c) n hn (fun i k ↦ hs (c i) (c k)) he

end

end TDCSG.Tensor.Laminar.Arithmetic
