/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutNine

/-!
# The 315 representatives in the nine-slot converse

The opposite pair returns force one occurrence of zero and four each of
two other letters on every long string. Mark the site carrying zero and
the three positions matching a chosen nonzero anchor.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift
open scoped Fin.CommRing

namespace TDCSG.Physics.ActionReadout.Square.Nine

private def positions (y : X) (s : Site) : Finset (Fin 9) :=
  Finset.univ.filter fun i ↦ y i = s

private def count (y : X) (s : Site) := (positions y s).card

private theorem count_sum (y : X) : ∑ s, count y s = 9 := by
  simpa [count, positions] using Finset.sum_card_fiberwise_eq_card_filter
    Finset.univ Finset.univ y

private theorem sum_character (y : X) (d : Exponents) :
    root (∑ i, d (y i)) = character y d := by
  let f : Fin 8 →+ Additive ℂ :=
    { toFun := fun a ↦ Additive.ofMul (root a)
      map_zero' := root_zero
      map_add' := root_add }
  exact congrArg Additive.toMul (map_sum f (fun i ↦ d (y i)) Finset.univ)

private theorem count_residue (y : X) (hy : Occupied y) (s : Site) (hs : s ≠ 0) :
    (count y s + 1) % 4 = count y 0 % 4 := by
  let d : Exponents := fun j ↦ (if j = s then 2 else 0) + (if j = 0 then 6 else 0)
  have hd : d ∈ diagonal := by
    obtain ⟨w, hw⟩ := pair_loop s 0 hs
    refine ⟨w, fun i ↦ (hw i).1, funext fun i ↦ ?_⟩
    rw [(hw i).2]
    by_cases e : i = s <;> simp [d, e, hs]
  have he : (∑ i, d (y i)) = ∑ i, d (origin i) :=
    root_injective ((sum_character _ _).trans ((hy ⟨d, hd⟩).trans (sum_character _ _).symm))
  have he' : (count y s : Fin 8) * 2 + count y 0 * 6 = 6 := by
    simp only [d, origin, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul] at he
    unfold count positions
    rw [he]
    simp [Ne.symm hs]
  have hv := congrArg Fin.val he'
  simp only [Fin.val_add, Fin.val_mul, Fin.val_natCast, show (2 : Fin 8).val = 2 by rfl,
    show (6 : Fin 8).val = 6 by rfl] at hv
  omega

private theorem counts (y : X) (hy : Occupied y) :
    count y 0 % 4 = 1 ∧ ∀ t, t ≠ 0 → count y t % 4 = 0 := by
  have h (t : Site) (ht : t ≠ 0) := count_residue y hy t ht
  have hz : count y 0 % 4 = 1 := by
    have he := count_sum y
    simp only [Site, Fin.sum_univ_succ] at he
    have ha := h 1 (by decide)
    have hb := h 2 (by decide)
    have hc := h 3 (by decide)
    have hd := h 4 (by decide)
    have hf := h 5 (by decide)
    change count y 0 + (count y 1 + (count y 2 + (count y 3 + (count y 4 +
      (count y 5 + 0))))) = 9 at he
    omega
  exact ⟨hz, fun t ht ↦ by have := h t ht; omega⟩

private theorem count_pos (y : X) (i : Fin 9) : 0 < count y (y i) :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private theorem three_counts (y : X) (hy : Occupied y)
    (t u : Site) (ht : t ≠ 0) (hu : u ≠ 0) (hne : u ≠ t)
    (ht' : 0 < count y t) (hu' : 0 < count y u) :
    count y 0 = 1 ∧ count y t = 4 ∧ ∀ i, y i = 0 ∨ y i = t ∨ y i = u := by
  let S : Finset Site := {0, t, u}
  have he : count y 0 + (count y t + count y u) ≤ 9 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f := count y) (fun _ _ _ ↦ Nat.zero_le _)
    rw [count_sum] at h
    simpa [S, Ne.symm ht, Ne.symm hu, Ne.symm hne] using h
  obtain ⟨h₀, h⟩ := counts y hy
  have hm := h t ht
  have hn := h u hu
  refine ⟨by omega, by omega, fun i ↦ ?_⟩
  by_contra! heq
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert (y i) S))
    (f := count y) (fun _ _ _ ↦ Nat.zero_le _)
  rw [count_sum, Finset.sum_insert (by simp [S, heq.1, heq.2.1, heq.2.2])] at hle
  simp only [S, Finset.sum_insert (show (0 : Site) ∉ ({t, u} : Finset Site) by
    simp [Ne.symm ht, Ne.symm hu]), Finset.sum_insert (show t ∉ ({u} : Finset Site) by
    simp [Ne.symm hne]), Finset.sum_singleton] at hle
  have := count_pos y i
  omega

private def anchor (z : Fin 9) := if z = 0 then (1 : Fin 9) else 0

private theorem anchor_ne (z : Fin 9) : anchor z ≠ z := by revert z; decide +kernel

private def shape (z : Fin 9) (S : Finset (Fin 9)) : X := fun i ↦
  if i = z then 0 else if i = anchor z ∨ i ∈ S then 1 else 2

private def menu (z : Fin 9) : Finset X :=
  (Finset.powersetCard 3 ((Finset.univ.erase z).erase (anchor z))).image (shape z)

private theorem menu_card (z : Fin 9) : (menu z).card ≤ 35 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (by simp [anchor_ne]),
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  decide

private theorem normalize (t u : Site) (ht : t ≠ 0) (hu : u ≠ 0) (hne : u ≠ t) :
    ∃ w, perm w 0 = 0 ∧ perm w t = 1 ∧ perm w u = 2 := by
  have hi : ∀ t u : Site, t ≠ 0 → u ≠ 0 → u ≠ t →
      Function.Injective (![0, t, u] : Fin 3 → Site) := by
    unfold Function.Injective
    decide +kernel
  obtain ⟨w, hw⟩ := three_transitive ![0, t, u] ![0, 1, 2] (hi t u ht hu hne)
    (by unfold Function.Injective; decide +kernel)
  exact ⟨w, hw 0, hw 1, hw 2⟩

/-- The list of representatives needs only the position of the single zero
and the three companions of the anchor among seven remaining positions. -/
theorem cover : ∃ T : Finset X, Covers T ∧ T.card ≤ 315 := by
  refine ⟨Finset.univ.biUnion menu, ?_, ?_⟩
  · intro y hy
    by_cases h : ∃ t : Site, t ≠ 0 ∧ ∀ i, y i = 0 ∨ y i = t
    · exact Or.inl h
    push Not at h
    obtain ⟨a, ha, _⟩ := h 1 (by decide)
    obtain ⟨b, hb, hba⟩ := h _ ha
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
      (show (positions y 0).card = 1 from
        (three_counts y hy _ _ ha hb hba (count_pos y a) (count_pos y b)).1)
    have hzero (i : Fin 9) : y i = 0 ↔ i = z := by
      simpa [positions] using (show i ∈ positions y 0 ↔ i ∈ ({z} : Finset (Fin 9)) by rw [hz])
    let t := y (anchor z)
    have ht : t ≠ 0 := mt (hzero _).mp (anchor_ne z)
    obtain ⟨j, hj, hjt⟩ := h _ ht
    obtain ⟨_, hcount, hall⟩ := three_counts y hy _ _ ht hj hjt (count_pos y _) (count_pos y j)
    obtain ⟨w, hw, hwt, hwj⟩ := normalize t _ ht hj hjt
    let S := (positions y t).erase (anchor z)
    have hm : shape z S ∈ menu z := by
      refine Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, rfl⟩
      · intro i hi
        obtain ⟨hia, him⟩ := Finset.mem_erase.mp hi
        have hit := (Finset.mem_filter.mp him).2
        exact Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr
          ⟨fun e ↦ ht (hit.symm.trans ((hzero i).mpr e)), Finset.mem_univ _⟩⟩
      · unfold S
        rw [Finset.card_erase_of_mem (show anchor z ∈ positions y t from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
        exact congrArg (· - 1) hcount
    have he : perm w ∘ y = shape z S := by
      funext i
      have he' : i = anchor z ∨ i ∈ S ↔ y i = t := by
        simp only [S, positions, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases e : i = anchor z
        · simp [e, t]
        · simp [e]
      simp only [Function.comp_apply, shape, ← hzero, he']
      rcases hall i with h | h | h
      · simp [h, hw]
      · simp [h, ht, hwt]
      · simp [h, hj, hjt, hwj]
    right
    refine ⟨perm w ∘ y, Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, he.symm ▸ hm⟩,
      occupied_move hy w hw, undo w, ?_, ?_⟩
    · rw [perm_undo]
      exact (perm w).symm_apply_eq.mpr hw.symm
    · exact funext fun i ↦ dest_undo w (y i)
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ menu 35 fun z _ ↦ menu_card z

/-- The sharp upper bound applies to every isometric subspace code. -/
theorem upper {I : Type*} [Fintype I] {J : I → Space X} (h : Readout projective J) :
    Fintype.card I ≤ 52 :=
  nine_upper h cover

end TDCSG.Physics.ActionReadout.Square.Nine
