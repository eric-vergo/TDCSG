/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleNodes

/-!
# Indexed pairs within the six sample rows
-/

@[expose] public section

open Complex Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

/-- The row starts in increasing order. -/
def rowStart (r : Fin 6) : ℕ := ![1, 2, 4, 5, 7, 8] r

/-- The row containing an indexed pair. -/
def pairRow (e : Fin 36) : Fin 6 := ⟨e.val / 6, by omega⟩

def pairOffsets (e : Fin 36) : ℕ × ℕ :=
  (![ (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : Fin 6 → ℕ × ℕ)
    ⟨e.val % 6, by omega⟩

/-- The two sample indices of an increasing pair within a row. -/
def pairTimes (e : Fin 36) : Fin 36 × Fin 36 :=
  let r := rowStart (pairRow e)
  (⟨r + 9 * (pairOffsets e).1, by
      have hr : ∀ u, rowStart u ≤ 8 := by decide
      have hi : ∀ u, (pairOffsets u).1 ≤ 3 := by decide
      have := hr (pairRow e)
      have := hi e
      dsimp [r]
      omega⟩,
    ⟨r + 9 * (pairOffsets e).2, by
      have hr : ∀ u, rowStart u ≤ 8 := by decide
      have hj : ∀ u, (pairOffsets u).2 ≤ 3 := by decide
      have := hr (pairRow e)
      have := hj e
      dsimp [r]
      omega⟩)

theorem pairTimes_lt (e : Fin 36) : (pairTimes e).1 < (pairTimes e).2 :=
  (by decide : ∀ e, (pairTimes e).1 < (pairTimes e).2) e

theorem pairTimes_mod (e : Fin 36) :
    (pairTimes e).1.val % 9 = rowStart (pairRow e) ∧
      (pairTimes e).2.val % 9 = rowStart (pairRow e) :=
  (by decide : ∀ e, (pairTimes e).1.val % 9 = rowStart (pairRow e) ∧
    (pairTimes e).2.val % 9 = rowStart (pairRow e)) e

theorem pairTimes_injective : Function.Injective pairTimes :=
  (by decide : ∀ a b, pairTimes a = pairTimes b → a = b)

theorem exists_pair (a b : Fin 36) (ha : a.val % 3 ≠ 0) (hab : a < b)
    (hrow : a.val % 9 = b.val % 9) : ∃ e, pairTimes e = (a, b) :=
  (by decide +kernel : ∀ a b : Fin 36, a.val % 3 ≠ 0 → a < b →
    a.val % 9 = b.val % 9 → ∃ e, pairTimes e = (a, b)) a b ha hab hrow

/-- A four-edge pattern that takes at most two edges per row, from a common anchor. -/
def GoodEdges (a b c d : Fin 36) : Prop :=
  pairRow a ≠ pairRow c ∧ pairRow b ≠ pairRow d ∧
    (pairRow a = pairRow b → (pairTimes a).1 = (pairTimes b).1) ∧
    (pairRow b = pairRow c → (pairTimes b).1 = (pairTimes c).1) ∧
    (pairRow c = pairRow d → (pairTimes c).1 = (pairTimes d).1)

instance (a b c d : Fin 36) : Decidable (GoodEdges a b c d) := by
  unfold GoodEdges
  infer_instance

private def row (S : Finset (Fin 36)) (t : Fin 36) : Finset (Fin 36) :=
  S.filter fun v ↦ v.val % 9 = t.val % 9

private def anchor (S : Finset (Fin 36)) (t : Fin 36) : Fin 36 :=
  if h : (row S t).Nonempty then (row S t).min' h else 0

private theorem anchor_in_row {S : Finset (Fin 36)} {t : Fin 36} (ht : t ∈ S) :
    anchor S t ∈ row S t := by
  have h : (row S t).Nonempty := ⟨t, mem_filter.mpr ⟨ht, rfl⟩⟩
  rw [anchor, dite_eq_left h]
  exact min'_mem _ h

private theorem anchor_le {S : Finset (Fin 36)} {t : Fin 36} (ht : t ∈ S) :
    anchor S t ≤ t := by
  have hm : t ∈ row S t := mem_filter.mpr ⟨ht, rfl⟩
  rw [anchor, dite_eq_left ⟨t, hm⟩]
  exact min'_le _ _ hm

private theorem anchor_eq (S : Finset (Fin 36)) {t u : Fin 36}
    (h : t.val % 9 = u.val % 9) : anchor S t = anchor S u := by
  have he : row S t = row S u := by simp [row, h]
  unfold anchor
  rw [he]

private def selectedEdges (S : Finset (Fin 36)) : Finset (Fin 36) :=
  univ.filter fun e ↦ (pairTimes e).2 ∈ S ∧ (pairTimes e).1 = anchor S (pairTimes e).2

private theorem selected_ends {S : Finset (Fin 36)} {e : Fin 36}
    (he : e ∈ selectedEdges S) : (pairTimes e).1 ∈ S ∧ (pairTimes e).2 ∈ S := by
  have ⟨h₂, h₁⟩ := (mem_filter.mp he).2
  exact ⟨h₁ ▸ (mem_filter.mp (anchor_in_row h₂)).1, h₂⟩

private theorem card_selectedEdges {S : Finset (Fin 36)}
    (hvalid : ∀ t ∈ S, t.val ∈ times) (hc : 10 ≤ S.card) : 4 ≤ (selectedEdges S).card := by
  let A := S.filter fun t ↦ t = anchor S t
  let D := S.filter fun t ↦ t ≠ anchor S t
  have hcard : A.card + D.card = S.card := card_filter_add_card_filter_not _
  have hA : A.card ≤ 6 := by
    have hinj : Set.InjOn (fun t : Fin 36 ↦ t.val % 9) A := by
      intro t ht u hu htu
      exact (mem_filter.mp ht).2.trans ((anchor_eq S htu).trans (mem_filter.mp hu).2.symm)
    have hsub : A.image (fun t : Fin 36 ↦ t.val % 9) ⊆ starts := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
      exact (by decide : ∀ t : Fin 36, t.val ∈ times → t.val % 9 ∈ starts) t
        (hvalid _ (mem_filter.mp ht).1)
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by decide)
  have hD : D ⊆ (selectedEdges S).image (fun e ↦ (pairTimes e).2) := by
    intro t ht
    obtain ⟨hm, hne⟩ := mem_filter.mp ht
    have har := (mem_filter.mp (anchor_in_row hm)).2
    have halt := lt_of_le_of_ne (anchor_le hm) (Ne.symm hne)
    have h3 := (mem_filter.mp (hvalid _ hm)).2
    have ha3 : (anchor S t).val % 3 ≠ 0 := by omega
    obtain ⟨e, he⟩ := exists_pair (anchor S t) t ha3 halt har
    apply mem_image.mpr
    refine ⟨e, ?_, by rw [he]⟩
    exact mem_filter.mpr ⟨mem_univ _, by rw [he]; exact ⟨hm, rfl⟩⟩
  have hd := (card_le_card hD).trans card_image_le
  omega

private theorem row_card_le_three {S : Finset (Fin 36)} {t : Fin 36}
    (ht : t.val % 9 ∈ starts)
    (hrow : ∀ s ∈ starts, ¬ ∀ k : Fin 4, ∃ v ∈ S, v.val = s + 9 * k.val) :
    (row S t).card ≤ 3 := by
  by_contra! hc
  have hu := (by decide : ∀ t : Fin 36, (row univ t).card = 4) t
  have hall : row S t = row univ t :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _)) (hu ▸ hc)
  apply hrow (t.val % 9) ht
  intro k
  let v : Fin 36 := ⟨t.val % 9 + 9 * k.val, by omega⟩
  have hv : v ∈ row univ t := mem_filter.mpr ⟨mem_univ _, show v.val % 9 = t.val % 9 by
    dsimp [v]
    omega⟩
  rw [← hall] at hv
  exact ⟨v, (mem_filter.mp hv).1, rfl⟩

private theorem common_anchor {S : Finset (Fin 36)} {e f : Fin 36}
    (he : e ∈ selectedEdges S) (hf : f ∈ selectedEdges S) (h : pairRow e = pairRow f) :
    (pairTimes e).1 = (pairTimes f).1 := by
  rw [(mem_filter.mp he).2.2, (mem_filter.mp hf).2.2]
  exact anchor_eq S ((pairTimes_mod e).2.trans (h ▸ (pairTimes_mod f).2.symm))

private theorem no_three_edges {S : Finset (Fin 36)} {a b c : Fin 36}
    (ha : a ∈ selectedEdges S) (hb : b ∈ selectedEdges S) (hc : c ∈ selectedEdges S)
    (hab : a < b) (hbc : b < c)
    (hrow : ∀ s ∈ starts, ¬ ∀ k : Fin 4, ∃ v ∈ S, v.val = s + 9 * k.val) :
    pairRow a ≠ pairRow c := by
  intro he
  have hmono : Monotone pairRow := fun _ _ h ↦ Nat.div_le_div_right h
  have hr : pairRow a = pairRow b :=
    le_antisymm (hmono hab.le) (he ▸ hmono hbc.le)
  have h₁ := common_anchor ha hb hr
  have h₂ := common_anchor ha hc he
  let u := (pairTimes a).1
  let x := (pairTimes a).2
  let y := (pairTimes b).2
  let z := (pairTimes c).2
  have hux : u < x := pairTimes_lt a
  have huy : u < y := by
    change (pairTimes a).1 < (pairTimes b).2
    rw [h₁]
    exact pairTimes_lt b
  have huz : u < z := by
    change (pairTimes a).1 < (pairTimes c).2
    rw [h₂]
    exact pairTimes_lt c
  have hne {e f : Fin 36} (h : e ≠ f) (hlo : (pairTimes e).1 = (pairTimes f).1) :
      (pairTimes e).2 ≠ (pairTimes f).2 := by
    intro hhi
    exact h (pairTimes_injective (Prod.ext hlo hhi))
  have hxy : x ≠ y := hne hab.ne h₁
  have hxz : x ≠ z := hne (hab.trans hbc).ne h₂
  have hyz : y ≠ z := hne hbc.ne (h₁.symm.trans h₂)
  have hm : ({u, x, y, z} : Finset (Fin 36)) ⊆ row S u := by
    have hu : u.val % 9 = rowStart (pairRow a) := (pairTimes_mod a).1
    have hx : x ∈ row S u := mem_filter.mpr
      ⟨(selected_ends ha).2, (pairTimes_mod a).2.trans hu.symm⟩
    have hy : y ∈ row S u := mem_filter.mpr
      ⟨(selected_ends hb).2, (pairTimes_mod b).2.trans (hr ▸ hu.symm)⟩
    have hz : z ∈ row S u := mem_filter.mpr
      ⟨(selected_ends hc).2, (pairTimes_mod c).2.trans (he ▸ hu.symm)⟩
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨(selected_ends ha).1, rfl⟩, hx, hy, hz⟩
  have hcard : ({u, x, y, z} : Finset (Fin 36)).card = 4 := by
    simp [card_insert_of_notMem, hux.ne, huy.ne, huz.ne, hxy, hxz, hyz]
  have hstart : u.val % 9 ∈ starts := by
    rw [(pairTimes_mod a).1]
    exact (by decide : ∀ r : Fin 6, rowStart r ∈ starts) _
  have hl := card_le_card hm
  have hu := row_card_le_three (S := S) hstart hrow
  omega

/-- Ten positions without a complete row supply four ordered anchored differences. -/
theorem exists_four_good_edges {S : Finset (Fin 36)}
    (hvalid : ∀ t ∈ S, t.val ∈ times) (hc : 10 ≤ S.card)
    (hrow : ∀ s ∈ starts, ¬ ∀ k : Fin 4, ∃ v ∈ S, v.val = s + 9 * k.val) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ GoodEdges a b c d ∧
      ∀ i : Fin 4, (pairTimes (![a, b, c, d] i)).1 ∈ S ∧
        (pairTimes (![a, b, c, d] i)).2 ∈ S := by
  obtain ⟨Q, hQ, hcard⟩ := exists_subset_card_eq (card_selectedEdges hvalid hc)
  let f := Q.orderEmbOfFin hcard
  have hmem (i : Fin 4) : f i ∈ selectedEdges S := hQ (orderEmbOfFin_mem _ _ _)
  have hab : f 0 < f 1 := f.strictMono (by decide)
  have hbc : f 1 < f 2 := f.strictMono (by decide)
  have hcd : f 2 < f 3 := f.strictMono (by decide)
  refine ⟨f 0, f 1, f 2, f 3, hab, hbc, hcd, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact no_three_edges (hmem 0) (hmem 1) (hmem 2) hab hbc hrow
  · exact no_three_edges (hmem 1) (hmem 2) (hmem 3) hbc hcd hrow
  · exact common_anchor (hmem 0) (hmem 1)
  · exact common_anchor (hmem 1) (hmem 2)
  · exact common_anchor (hmem 2) (hmem 3)
  · intro i
    fin_cases i
    · exact selected_ends (hmem 0)
    · exact selected_ends (hmem 1)
    · exact selected_ends (hmem 2)
    · exact selected_ends (hmem 3)

end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
