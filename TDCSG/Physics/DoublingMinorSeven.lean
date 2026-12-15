/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DoublingMinorSupport

/-!
# Sixteen forest edges for nonlifting at seven

With fifteen edges, the remaining cases have only pairs or one triple
and pairs in each partition. An odd section of reduction modulo seven
automatically balances every pair. Choose it to balance one triple too.
Every other triple has that same sum, the total weight.
-/

@[expose] public section

namespace TDCSG.Physics.DoublingMinor

open Finset Fintype

private def residue (z : ℤ) : Fin 7 := ⟨(z % 7).toNat, by omega⟩

/-- Signed representatives, with optional replacement of ±1 by ∓6 or ±3 by ∓4. -/
private def rep (t : Fin 3) (i : Fin 7) : ℤ :=
  let z : ℤ := if i.val ≤ 3 then i.val else (i.val : ℤ) - 7
  if t = 1 ∧ z = 1 then -6 else if t = 1 ∧ z = -1 then 6 else
  if t = 2 ∧ z = 3 then -4 else if t = 2 ∧ z = -3 then 4 else z

private def adjust (t : Fin 3) (z : ℤ) := rep t (residue z)

private theorem agrees (t : Fin 3) (z : ℤ) : 7 ∣ adjust t z - z := by
  have check : ∀ t : Fin 3, ∀ i : Fin 7, (7 : ℤ) ∣ rep t i - i.val := by decide
  have h := check t (residue z)
  unfold adjust
  have hz : (7 : ℤ) ∣ ((residue z).val : ℤ) - z := by unfold residue; dsimp; omega
  simpa using dvd_add h hz

private theorem pair (t : Fin 3) (x y : ℤ) (h : 7 ∣ x + y) :
    adjust t x + adjust t y = 0 := by
  have check : ∀ t : Fin 3, ∀ i j : Fin 7, 7 ∣ i.val + j.val → rep t i + rep t j = 0 :=
    by decide
  exact check t (residue x) (residue y) (by unfold residue; dsimp; omega)

private theorem triple (x y z : ℤ) (h : 7 ∣ x + y + z) :
    ∃ t : Fin 3, adjust t x + adjust t y + adjust t z = 0 := by
  have check : ∀ i j k : Fin 7, 7 ∣ i.val + j.val + k.val →
      ∃ t : Fin 3, rep t i + rep t j + rep t k = 0 := by decide
  exact check (residue x) (residue y) (residue z) (by unfold residue; dsimp; omega)

variable {ι α β γ : Type*} [Fintype ι] [DecidableEq α] (a : ι → α) {y : ι → ℤ}

private def fiber (x : α) : Finset ι := univ.filter fun i => a i = x

private theorem fiber_sum (x : α) :
    block a y x = ∑ i ∈ fiber a x, y i := by
  simp [fiber, sum_filter, block, eq_comm]

private theorem crowded (ha : Function.Surjective a) (hy : ∀ i, ¬7 ∣ y i)
    (h : ∀ x, 7 ∣ block a y x) (x : α) : 2 ≤ (fiber a x).card := by
  obtain ⟨i, hi⟩ := ha x
  have hh : 0 < (fiber a x).card := card_pos.mpr ⟨i, by simp [fiber, hi]⟩
  by_contra! hlt
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (fiber a x).card = 1 by omega)
  have hz := h x
  rw [fiber_sum, hj, sum_singleton] at hz
  exact hy j hz

private theorem pair_zero (h : ∀ x, 7 ∣ block a y x) (t : Fin 3) (x : α)
    (hx : (fiber a x).card = 2) : block a (adjust t ∘ y) x = 0 := by
  classical
  obtain ⟨i, j, hij, he⟩ := card_eq_two.mp hx
  have hz := h x
  simp only [fiber_sum, he, mem_singleton, hij, not_false_eq_true, sum_insert, sum_singleton,
    Function.comp_apply] at hz ⊢
  exact pair t _ _ hz

private theorem triple_zero (h : ∀ x, 7 ∣ block a y x) (x : α)
    (hx : (fiber a x).card = 3) : ∃ t : Fin 3, block a (adjust t ∘ y) x = 0 := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := card_eq_three.mp hx
  have hz := h x
  simp only [fiber_sum, he, mem_insert, hij, mem_singleton, hik, or_self, not_false_eq_true,
    sum_insert, hjk, sum_singleton, ← add_assoc, Function.comp_apply] at hz ⊢
  exact triple _ _ _ hz


variable [Fintype α]

private theorem total (z : ι → ℤ) :
    ∑ x, block a z x = ∑ i, z i := by
  simp only [fiber_sum, fiber, Finset.sum_fiberwise]

private theorem excess (h₂ : ∀ x, 2 ≤ (fiber a x).card) :
    (∑ x, ((fiber a x).card - 2)) + 2 * card α = card ι := by
  have h : ∑ x, (fiber a x).card = card ι := by
    simpa [fiber] using Finset.sum_fiberwise univ a (fun _ => (1 : ℕ))
  rw [← h, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => Nat.sub_add_cancel (h₂ x)

private theorem shape (h₂ : ∀ x, 2 ≤ (fiber a x).card) (hsize : card ι ≤ 2 * card α + 1)
    (x : α) (hx : (fiber a x).card ≠ 2) :
    (fiber a x).card = 3 ∧ ∀ z, z ≠ x → (fiber a z).card = 2 := by
  have he := excess a h₂
  have hs := sum_erase_add univ (fun z => (fiber a z).card - 2) (mem_univ x)
  have hh := h₂ x
  refine ⟨by omega, ?_⟩
  intro z hz
  have hl := single_le_sum (f := fun t => (fiber a t).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hz, mem_univ z⟩)
  have := h₂ z
  omega

private theorem normalize (h₂ : ∀ x, 2 ≤ (fiber a x).card) (hsize : card ι ≤ 2 * card α + 1)
    (h : ∀ x, 7 ∣ block a y x) : ∃ t, ∑ i, adjust t (y i) = 0 := by
  by_cases hall : ∀ x, (fiber a x).card = 2
  · refine ⟨0, (total a (adjust 0 ∘ y)).symm.trans ?_⟩
    exact sum_eq_zero fun x _ => pair_zero a h _ _ (hall x)
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨ht, hp⟩ := shape a h₂ hsize x hx
    obtain ⟨t, hz⟩ := triple_zero a h x ht
    refine ⟨t, (total a (adjust t ∘ y)).symm.trans ?_⟩
    rw [sum_eq_single_of_mem x (mem_univ x) (fun z _ hzx => pair_zero a h _ _ (hp z hzx))]
    exact hz

private theorem balanced_blocks (h₂ : ∀ x, 2 ≤ (fiber a x).card)
    (hsize : card ι ≤ 2 * card α + 1) (h : ∀ x, 7 ∣ block a y x)
    {t : Fin 3} (ht : ∑ i, adjust t (y i) = 0) : block a (adjust t ∘ y) = 0 := by
  funext x
  by_cases hx : (fiber a x).card = 2
  · exact pair_zero a h _ _ hx
  have hp := (shape a h₂ hsize x hx).2
  have he := (total a (adjust t ∘ y)).trans ht
  rw [sum_eq_single_of_mem x (mem_univ x) (fun z _ hzx => pair_zero a h _ _ (hp z hzx))] at he
  exact he

variable [DecidableEq β] [DecidableEq γ] [Fintype β] [Fintype γ] [Nonempty ι]
  (b : ι → β) (c : ι → γ)

/-- On the support of a nonlifting mod-seven relation, joining the blocks of
the three partitions costs at least sixteen edges. Index the partition with
the greatest number of blocks last. -/
theorem sixteen (h : Obstruction a b c 7 y) (hy : ∀ i, ¬7 ∣ y i)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (hc : Function.Surjective c)
    (hac : card α ≤ card γ) (hbc : card β ≤ card γ) :
    16 + card α + card β + card γ ≤ 3 * card ι := by
  obtain ⟨hk, hf⟩ := seven_cost a b c h hc hac hbc
  have h₁ := crowded a ha hy h.first
  have h₂ := crowded b hb hy h.second
  have h₃ := crowded c hc hy h.third
  have e₁ := excess a h₁
  have e₂ := excess b h₂
  have e₃ := excess c h₃
  by_contra! hlt
  have hcases : card ι = 9 ∨ card ι = 10 := by omega
  have s₁ : card ι ≤ 2 * card α + 1 := by omega
  have s₂ : card ι ≤ 2 * card β + 1 := by omega
  have s₃ : card ι ≤ 2 * card γ + 1 := by omega
  obtain ⟨t, ht⟩ := normalize a h₁ s₁ h.first
  exact h.noLift ⟨adjust t ∘ y, fun i => agrees _ _, balanced_blocks a h₁ s₁ h.first ht,
    balanced_blocks b h₂ s₂ h.second ht, balanced_blocks c h₃ s₃ h.third ht⟩

end TDCSG.Physics.DoublingMinor
