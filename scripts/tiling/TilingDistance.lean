/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Exact losses on the marked six-cycle -/

open TDCSG.Tiling.Distance TDCSG.Tiling.Parity TDCSG.Physics.Code
open scoped ComplexConjugate

namespace TilingDistance

private def zeroWord : Site → Bool := fun _ ↦ false

private theorem zero_eq : zeroWord = word (false, false, false) :=
  funext (by decide : ∀ l, zeroWord l = word (false, false, false) l)

private theorem norm_uniform : conj (uniform Mask) * uniform Mask = 1 / 4 := by
  have h := uniform_normalized Mask
  change (4 : ℂ) * (conj (uniform Mask) * uniform Mask) = 1 at h
  linear_combination h / 4

/-- Reading at least one copy of each bit distinguishes the basis states. -/
theorem lost_zero (s : Finset Site) (hs : ∀ j, j ∈ s ∨ j + 3 ∈ s) :
    cylinder column s zeroWord false false = 1 / 4 ∧
      cylinder column s zeroWord true true = 0 := by
  have h (a : Bool) : cylinder column s zeroWord a a =
      conj (column a zeroWord) * column a zeroWord := by
    rw [cylinder, Finset.sum_eq_single zeroWord]
    · simp
    · intro x _ hx
      by_cases h0 : column a x = 0
      · simp [h0]
      obtain ⟨p, rfl⟩ := exists_row a x h0
      refine ite_eq_right fun he ↦ hx (funext fun l ↦ ?_)
      rcases hs l with hl | hl
      · exact he _ hl
      have hr : ∀ p j, word p (j + 3) = word p j := by decide
      exact (hr p l).symm.trans (he _ hl)
    · simp
  rw [h, h, zero_eq, column_word, column_word]
  simp only [ket, ite_true, Bool.false_eq_true, ite_false, one_mul, zero_mul, map_zero,
    norm_uniform, and_self]

private theorem amplitude (i : Bool) (x : Site → Bool) :
    column i x = 0 ∨ column i x = uniform Mask := by
  by_cases h : column i x = 0
  · exact Or.inl h
  obtain ⟨p, rfl⟩ := exists_row i x h
  rw [column_word, ket]
  split <;> simp

/-- A complete opposite pair leaves a collision between the two logical letters.
All terms in its erased matrix entry have the same sign. -/
theorem opposite_subset (s : Finset Site) (j : Site) (hj : j ∈ s) (hk : j + 3 ∈ s) :
    ¬ Detects column s := by
  intro hd
  have h : ∀ j, ∃ z, ∀ l : Site, l ≠ j → l ≠ j + 3 → word (true, z) l = false :=
    by decide +kernel
  obtain ⟨z, hz⟩ := h j
  let e := (TDCSG.Tiling.Distance.split s zeroWord).1
  let f := (TDCSG.Tiling.Distance.split s (word (true, z))).1
  let r := (TDCSG.Tiling.Distance.split s zeroWord).2
  have hr : r = (TDCSG.Tiling.Distance.split s (word (true, z))).2 := by
    funext l
    exact (hz l (fun he ↦ l.property (he.symm ▸ hj))
      (fun he ↦ l.property (he.symm ▸ hk))).symm
  have h0 : branch column s false e r = uniform Mask := by
    simp only [branch, e, r, Prod.mk.eta, Equiv.symm_apply_apply, zero_eq, column_word, ket,
      ite_true, one_mul]
  have h1 : branch column s true f r = uniform Mask := by
    rw [hr]
    simp only [branch, f, Prod.mk.eta, Equiv.symm_apply_apply, column_word, ket, ite_true, one_mul]
  obtain ⟨c, hc⟩ := detects_iff.mp hd e f
  have hpos : 0 < (unitGram column s e f false true).re := by
    rw [unitGram, overlap, Complex.re_sum]
    apply Finset.sum_pos'
    · intro t _
      unfold branch
      rcases amplitude false _ with ha | ha <;> rcases amplitude true _ with hb | hb <;>
        rw [ha, hb] <;> norm_num [norm_uniform]
    · exact ⟨r, Finset.mem_univ _, by rw [h0, h1, norm_uniform]; norm_num⟩
  simp [hc] at hpos

/-- Every loss of three or more sites fails. -/
theorem not_recoverable (s : Finset Site) (hs : 3 ≤ s.card) : ¬ Recoverable column s := by
  have cases' : ∀ s : Finset Site, 3 ≤ s.card →
      (∀ j, j ∈ s ∨ j + 3 ∈ s) ∨ ∃ j, j ∈ s ∧ j + 3 ∈ s := by decide +kernel
  intro h
  rcases cases' s hs with hall | ⟨j, hj, hk⟩
  · obtain ⟨c, hc⟩ := h.detects.cylinder zeroWord
    have he := lost_zero s hall
    rw [hc, hc] at he
    norm_num at he
    exact (by norm_num : (1 : ℂ) / 4 ≠ 0) (he.1.symm.trans he.2)
  exact opposite_subset s j hj hk h.detects

example : family.card = 8 := by decide +kernel

example : Recoverable column {5, 0} := recoverable_adjacent (Or.inl (by decide))

example : ¬ Recoverable column {1, 4} := (recoverable_iff 1 4).not.mpr (by decide)

example : ¬ Recoverable column {5, 0, 1} := not_recoverable _ (by decide)

/-- All 64 erasure patterns on this register satisfy the same criterion. -/
theorem classify (s : Finset Site) :
    Recoverable column s ↔ s.card ≤ 2 ∧ ∀ j ∈ s, j + 3 ∉ s := by
  constructor
  · intro h
    exact ⟨le_of_not_gt fun hgt ↦ not_recoverable s hgt h,
      fun j hj hk ↦ opposite_subset s j hj hk h.detects⟩
  · rintro ⟨hc, hn⟩
    interval_cases h : s.card
    · rw [Finset.card_eq_zero.mp h]
      exact isCode.recoverable_iff.mpr isCode.detects_empty
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h
      exact recoverable_single k
    · obtain ⟨j, k, _, rfl⟩ := Finset.card_eq_two.mp h
      exact recoverable j k fun he ↦ hn j (by simp) (by simp [← he])

/-- The bound produces an actual decoder obstruction for every supported qubit. -/
example {S : Type} [DecidableEq S] [Fintype S] (V : Bool → (S → Bool) → ℂ) (h : IsCode V)
    (F : Finset (Finset S)) (hF : ∀ i x, V i x ≠ 0 → occupied x ∈ F) :
    ∃ s : Finset S, s.card ≤ F.vcDim ∧ ¬ Recoverable V s := by
  obtain ⟨s, hs, hbad⟩ := h.exists_bad
  exact ⟨s, hs.trans_le (h.distance_le_vcDim hF), fun hr ↦ hbad hr.detects⟩

/-- One qutrit attains the finite-alphabet bound on a single site. -/
example :
    let V : Fin 3 → (Unit → Fin 3) → ℂ := fun i ↦ ket (fun _ ↦ i)
    distance V = dsDim (Set.univ : Set (Unit → Fin 3)) := by
  intro V
  have h : IsCode V := by
    intro i j
    simp [V, overlap_ket, funext_iff]
  refine le_antisymm (h.distance_le_dsDim (fun _ _ _ ↦ Set.mem_univ _)) ?_
  apply Finset.sup_le
  intro s _
  exact (Finset.card_le_univ s).trans (by simp only [Fintype.card_unit]; exact h.distance_pos)

end TilingDistance
