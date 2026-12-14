/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarFieldGrid
public import TDCSG.Tensor.LaminarExamples
public import Mathlib.Algebra.Field.ZMod

/-!
# A three-register diagonal over a finite field and with two grid errors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Examples

private theorem split_single (i : Fin 3) : Split label {i} () := by
  obtain ⟨k, hk⟩ := exists_ne i
  exact ⟨⟨i, rfl, rfl⟩, k, hk, rfl⟩

private abbrev uniqueSplit (i : Fin 3) : Unique {u // Split label {i} u} :=
  { default := ⟨(), split_single i⟩, uniq := fun _ ↦ Subsingleton.elim .. }

private theorem card_label (i : Unit) : Fintype.card (alphabet i) = 11 := Fintype.card_fin _

open Classical in
private theorem mass_target : mass target = 11 := by
  let e (x : alphabet ()) (_ : Fin 3) := x
  have hi : Function.Injective e := fun _ _ h ↦ congrFun h 0
  have h := Fintype.sum_of_injective e hi (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖target a‖ ^ 2)
    (by
      intro a hn
      have he : ¬∃ d : ∀ i, alphabet i, ∀ x, d (label x) = a x := by
        rintro ⟨d, hd⟩
        exact hn ⟨d (), funext hd⟩
      simp [target, shared, he])
    (by
      intro x
      have he : ∃ d : ∀ i, alphabet i, ∀ i, d (label i) = e x i :=
        ⟨fun _ ↦ x, fun _ ↦ rfl⟩
      simp [target, shared, he])
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_label] at h
  norm_num at h
  unfold mass
  convert! h.symm using 2
  ext
  simp

open Classical in
private theorem card_crossing (b : Fintype (Crossing label alphabet {(0 : Fin 3)})) :
    @Fintype.card _ b = 11 := by
  let := uniqueSplit 0
  have h : Fintype.card (∀ i : {i // Split label {(0 : Fin 3)} i}, alphabet i) = 11 := by
    have he := @Fintype.card_pi _ (fun i : {i // Split label {(0 : Fin 3)} i} ↦ alphabet i) _ _ _
    rw [Fintype.prod_unique, card_label] at he
    convert! he using 2
  convert! h using 1

open Classical in
/-- An eleven-valued shared index with coefficients in characteristic two. -/
theorem three_binary_field (T : Fin 2 → (∀ x, alphabet (label x)) → ZMod 2)
    (ht : shared (ZMod 2) label alphabet = ∑ j, T j) :
    ∃ j, ∀ i : Fin 3, 6 ≤ (flatten (T j) {i}).rank := by
  obtain ⟨j, hj⟩ := recovery_exact label alphabet T compatible_singleton ht
  refine ⟨j, fun i ↦ ?_⟩
  specialize hj i
  let := uniqueSplit i
  rw [rank_shared, Fintype.prod_unique, card_label, Fintype.card_fin] at hj
  convert! (show ∀ n : ℕ, 11 ≤ 2 * n → 6 ≤ n from by omega) _ hj using 2

-- Even very large cancellation and a composite modulus are allowed.
example (z : (∀ x, alphabet (label x)) → ℤ) (a : (∀ x, alphabet (label x)) → ℂ) :
    Recovery target (fun j : Fin 2 ↦ if j = 0 then a else target - a - fun x ↦ 6 * (z x : ℂ))
      (fun i : Fin 3 ↦ {i}) 1 := by
  apply recovery_mod label alphabet _ 6 (by decide) compatible_singleton
  intro x
  refine ⟨z x, ?_⟩
  simp [Fin.sum_univ_two, target]
  ring

open Classical in
/-- Half-integral small error and an independent multiple of four. -/
theorem three_grid (T : Fin 2 → (∀ x, alphabet (label x)) → ℂ)
    (E : (∀ x, alphabet (label x)) → ℂ)
    (he : ∀ x, ∃ z : ℤ, (target - ∑ j, T j - E) x = 4 * (z : ℂ))
    (hg : ∀ x, ∃ z : ℤ, 2 * E x = z)
    (hm : mass E ≤ (1 / 4 : ℝ) ^ 2 * mass target) :
    ∃ j, ∀ i : Fin 3, 5 ≤ (flatten (T j) {i}).rank := by
  obtain ⟨j, hj⟩ := recovery_grid label alphabet T (S := fun i : Fin 3 ↦ {i}) 0 4 1
    (by decide) compatible_singleton E (1 / 4) (by simpa [target] using he)
    (by simpa using hg) hm
  refine ⟨j, fun i ↦ ?_⟩
  specialize hj i
  let := uniqueSplit i
  rw [← show target = shared ℂ label alphabet from rfl, mass_target, target,
    rank_shared, Fintype.prod_unique, card_label, Fintype.card_fin] at hj
  simp only [card_crossing] at hj
  norm_num at hj
  have hl (n : ℕ) (h : 33 / 4 ≤ 2 * (n : ℝ)) : 5 ≤ n := by
    by_contra! hn
    have h4 : (n : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hn
    linarith
  convert! hl _ hj using 2

end TDCSG.Tensor.Laminar.Arithmetic
