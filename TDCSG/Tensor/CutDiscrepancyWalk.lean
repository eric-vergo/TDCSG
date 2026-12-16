/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutSynthesisRank
import Mathlib.Combinatorics.Hall.Finite

/-! # Hamming distance along walks that flip every bit twice -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {m : ℕ}

/-- The two occurrences of each letter have distinct positions in the switch order.
The state after the first `k` switches includes either, both or neither of these flips. -/
def walk (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) (k : ℕ) : Word m :=
  fun j ↦ (v j ^^ decide ((e (j, false)).val < k)) ^^ decide ((e (j, true)).val < k)

/-- Consecutive pairs in chronological order. -/
def consecutive (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm _ _))

/-- Select one switch per letter and one per consecutive pair, even when both switches
of a letter belong to the same pair. Here `p` sends letters to chronological pairs. -/
private theorem transversal (p : Equiv.Perm (Fin m × Bool)) :
    ∃ g h : Word m, ∀ x : Fin m × Bool, x.2 = g x.1 ↔ (p x).2 = h (p x).1 := by
  let t (i : Fin m) := Finset.univ.image fun b ↦ (p (i, b)).1
  have hc (s : Finset (Fin m)) : s.card ≤ (s.biUnion t).card := by
    have hs : (s ×ˢ Finset.univ).image p ⊆ s.biUnion t ×ˢ Finset.univ := by
      intro x hx
      obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨i, (Finset.mem_product.mp hi).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩,
        Finset.mem_univ _⟩
    have := Finset.card_le_card hs
    simpa [Finset.card_image_of_injective _ p.injective] using this
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  choose g hg using fun i ↦ (Finset.mem_image.mp (ht i)).imp fun _ h ↦ h.2
  have hs := Finite.surjective_of_injective hf
  choose u hu using hs
  refine ⟨g, fun j ↦ (p (u j, g (u j))).2, ?_⟩
  rintro ⟨i, b⟩
  change b = g i ↔ _
  constructor
  · rintro rfl
    simp only [hg, show u (f i) = i from hf (hu _)]
  · intro h
    have he : (i, b) = (u (p (i, b)).1, g (u (p (i, b)).1)) :=
      p.injective (Prod.ext (by rw [hg, hu]) h)
    exact (congrArg (fun x : Fin m × Bool ↦ x.2 = g x.1) he).mpr rfl

private def charge (g : Word m) (x : Fin m × Bool) : ℤ :=
  if x.2 = g x.1 then 1 else -1

private def partialCharge (e : Fin m × Bool ≃ Fin (2 * m)) (g : Word m)
    (k : ℕ) (x : Fin m × Bool) : ℤ :=
  if (e x).val < k then charge g x else 0

private theorem pair_bound (h : Word m) (k : ℕ) (i : Fin m) :
    |∑ b, partialCharge (consecutive m) h k (i, b)| ≤
      if i.val = k / 2 then 1 else 0 := by
  rw [Fintype.sum_bool]
  have h₀ : (consecutive m (i, false)).val = 0 + 2 * i.val := rfl
  have h₁ : (consecutive m (i, true)).val = 1 + 2 * i.val := rfl
  simp only [partialCharge, h₀, h₁, charge]
  cases h i <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    split_ifs <;> first | decide | omega

private theorem partial_bound (h : Word m) (k : ℕ) :
    |∑ x, partialCharge (consecutive m) h k x| ≤ 1 := by
  rw [Fintype.sum_prod_type]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ ↦ pair_bound h k i)).trans
  by_cases hk : k / 2 < m
  · let j : Fin m := ⟨k / 2, hk⟩
    change (∑ i : Fin m, if i.val = j.val then (1 : ℤ) else 0) ≤ 1
    simp [← Fin.ext_iff]
  · simp [show ∀ i : Fin m, i.val ≠ k / 2 from fun i ↦ by omega]

private theorem exists_charge (e : Fin m × Bool ≃ Fin (2 * m)) :
    ∃ g : Word m, ∀ k, |∑ x, partialCharge e g k x| ≤ 1 := by
  let p := e.trans (consecutive m).symm
  obtain ⟨g, h, hp⟩ := transversal p
  refine ⟨g, fun k ↦ ?_⟩
  have he (x) : partialCharge e g k x = partialCharge (consecutive m) h k (p x) := by
    simp only [partialCharge, charge, hp, show consecutive m (p x) = e x by simp [p]]
  simp_rw [he]
  rw [Equiv.sum_comp]
  exact partial_bound h k


private def initial (e : Fin m × Bool ≃ Fin (2 * m)) (v g : Word m) : Word m :=
  fun i ↦ v i ^^ decide ((e (i, g i)).val < (e (i, !g i)).val)

private theorem letter_change (e : Fin m × Bool ≃ Fin (2 * m)) (v g : Word m)
    (k : ℕ) (i : Fin m) :
    (if initial e v g i ≠ v i then (1 : ℤ) else 0) -
      (if initial e v g i ≠ walk e v k i then 1 else 0) =
      ∑ b, partialCharge e g k (i, b) := by
  rw [Fintype.sum_bool]
  have hn : (e (i, false)).val ≠ (e (i, true)).val := by
    intro h
    exact Bool.false_ne_true (congrArg Prod.snd (e.injective (Fin.ext h)))
  simp only [initial, walk, partialCharge, charge]
  rcases Bool.eq_false_or_eq_true (g i) with hg | hg <;>
    rcases Bool.eq_false_or_eq_true (v i) with hv | hv <;> simp [hg, hv] <;> grind

private theorem distance_change (e : Fin m × Bool ≃ Fin (2 * m)) (v g : Word m)
    (k : ℕ) :
    (mismatches (initial e v g) v : ℤ) - mismatches (initial e v g) (walk e v k) =
      ∑ x, partialCharge e g k x := by
  simp only [mismatches, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ letter_change e v g k i

/-- Two-color interval discrepancy in Hamming form. Distances to a single word stay
within one of the initial distance throughout the walk. -/
theorem exists_balanced_word (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∃ w : Word m, ∀ k, |(mismatches w v : ℤ) - mismatches w (walk e v k)| ≤ 1 := by
  obtain ⟨g, hg⟩ := exists_charge e
  exact ⟨initial e v g, fun k ↦ by rw [distance_change]; exact hg k⟩

private theorem flip_distance (w v : Word m) :
    mismatches w v + mismatches (fun i ↦ !w i) v = m := by
  have hs (u t : Word m) : mismatches u t = mismatches t u := by
    simp [mismatches, ne_comm]
  rw [hs w v, hs _ v, mismatches_flip]

/-- Every menu contained in a walk flipping each letter twice admits one word at
distance at least `(m - 1) / 2` from every state, with truncated natural division. -/
theorem walk_floor (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∃ w : Word m, ∀ k, (m - 1) / 2 ≤ mismatches w (walk e v k) := by
  obtain ⟨w, hw⟩ := exists_balanced_word e v
  by_cases h : m ≤ 2 * mismatches w v
  · refine ⟨w, fun k ↦ ?_⟩
    have := (abs_le.mp (hw k)).2
    omega
  · refine ⟨fun i ↦ !w i, fun k ↦ ?_⟩
    have := (abs_le.mp (hw k)).1
    have := flip_distance w (walk e v k)
    omega

end TDCSG.Tensor.CrossingPower.CutSynthesis
