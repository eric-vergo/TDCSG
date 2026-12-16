/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimDeletionChecksum

/-!
# Packing by insertions which respect the transition rule
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.Deletion

variable {α β : Type} {k r s m : ℕ}

/-- A code of intact words indexed by messages. Even equal words must
have the same message. -/
def Corrects (f : β → List α) : Prop := ∀ x y, Collision (f x) (f y) → x = y

private theorem commute (z : List α) {i j : ℕ} (h : i ≤ j) :
    (z.eraseIdx i).eraseIdx j = (z.eraseIdx (j + 1)).eraseIdx i := by
  induction z generalizing i j with
  | nil => simp
  | cons a z ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j => simp [ih (Nat.le_of_succ_le_succ h)]

private def Extends (l z : List α) : Prop :=
  z.length = l.length + 1 ∧ ∃ i < z.length, z.eraseIdx i = l

private theorem common {x y z : List α} (hx : Extends x z) (hy : Extends y z)
    (hn : 0 < x.length) : Collision x y := by
  obtain ⟨h, i, hi, rfl⟩ := hx
  obtain ⟨h', j, hj, rfl⟩ := hy
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ⟨j - 1, by omega, i, by omega, by
      rw [commute z (by omega : i ≤ j - 1), Nat.sub_add_cancel (by omega)]⟩
  · exact ⟨0, hn, 0, hn, rfl⟩
  · exact ⟨j, by omega, i - 1, by omega, by
      rw [commute z (by omega : j ≤ i - 1), Nat.sub_add_cancel (by omega)]⟩

variable [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

/-- Lower bounds for distinct choices before, inside and after a nonempty word.
Except at the end require a change from the letter immediately to the right. -/
structure Choices (r k s : ℕ) : Prop where
  first : ∀ a, r ≤ (Finset.univ.filter fun b ↦ R b a ∧ b ≠ a).card
  inner : ∀ a b, R a b → k ≤ (Finset.univ.filter fun c ↦ R a c ∧ R c b ∧ c ≠ b).card
  last : ∀ a, s ≤ (Finset.univ.filter fun b ↦ R a b).card

omit [Fintype α] [DecidableEq α] in
private theorem join {P : List α → Prop} {a : α} {l : List α} (S : Finset α)
    (B : Finset (List α)) (hf : ∀ c ∈ S, c ≠ a ∧ P (c :: a :: l))
    (hb : ∀ y ∈ B, Extends l y ∧ P (a :: y)) :
    ∃ C : Finset (List α), S.card + B.card ≤ C.card ∧
      ∀ z ∈ C, Extends (a :: l) z ∧ P z := by
  classical
  let f := fun c ↦ c :: a :: l
  have hd : Disjoint (S.image f) (B.image (List.cons a)) := by
    apply Finset.disjoint_left.mpr
    intro z hz he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, _, hy⟩ := Finset.mem_image.mp he
    exact (hf c hc).1 (List.cons.inj hy).1.symm
  refine ⟨S.image f ∪ B.image (List.cons a), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (show Function.Injective f by
      intro x y h; exact (List.cons.inj h).1),
      Finset.card_image_of_injective _ List.cons_injective]
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨⟨rfl, 0, Nat.succ_pos _, rfl⟩, (hf c hc).2⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨⟨hl, i, hi, hi'⟩, hp⟩ := hb y hy
      exact ⟨⟨by simp [hl], i + 1, Nat.succ_lt_succ hi, by simp [hi']⟩, hp⟩

private theorem after_first (hc : Choices R r k s) {a : α} {l : List α}
    (h : (a :: l).IsChain R) :
    ∃ B : Finset (List α), l.length * k + s ≤ B.card ∧
      ∀ y ∈ B, Extends l y ∧ (a :: y).IsChain R := by
  induction l generalizing a with
  | nil =>
    refine ⟨(Finset.univ.filter fun b ↦ R a b).image (fun b ↦ [b]), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (by intro x y h; exact (List.cons.inj h).1)]
      simpa using hc.last a
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨rfl, 0, by simp, rfl⟩, by simp [(Finset.mem_filter.mp hb).2]⟩
  | cons b l ih =>
    obtain ⟨B, hB, hb⟩ := ih h.tail
    obtain ⟨C, hC, h'⟩ := join (a := b) (l := l) (P := fun y ↦ (a :: y).IsChain R)
      (Finset.univ.filter fun c ↦ R a c ∧ R c b ∧ c ≠ b) B (by
        intro c hc
        obtain ⟨h₁, h₂, hn⟩ := (Finset.mem_filter.mp hc).2
        exact ⟨hn, List.isChain_cons_cons.mpr ⟨h₁, List.isChain_cons_cons.mpr ⟨h₂, h.tail⟩⟩⟩)
      (fun y hy ↦ ⟨(hb _ hy).1, List.isChain_cons_cons.mpr ⟨h.rel, (hb _ hy).2⟩⟩)
    refine ⟨C, le_trans ?_ hC, h'⟩
    rw [List.length_cons, Nat.succ_mul, add_comm _ k, add_assoc]
    exact Nat.add_le_add (hc.inner a b h.rel) hB

private theorem sphere (hc : Choices R r k s) {x : List α} (hx : x.IsChain R)
    (hn : x.length = m + 1) :
    ∃ B : Finset (List α), r + (m * k + s) ≤ B.card ∧
      ∀ y ∈ B, Extends x y ∧ y.IsChain R := by
  cases x with
  | nil => simp at hn
  | cons a l =>
    obtain ⟨B, hB, hb⟩ := after_first R hc hx
    obtain ⟨C, hC, h'⟩ := join (a := a) (l := l) (P := List.IsChain R)
      (Finset.univ.filter fun c ↦ R c a ∧ c ≠ a) B (by
        intro c hc
        obtain ⟨h₁, hn⟩ := (Finset.mem_filter.mp hc).2
        exact ⟨hn, List.isChain_cons_cons.mpr ⟨h₁, hx⟩⟩) hb
    rw [show m = l.length from (Nat.succ.inj hn).symm]
    exact ⟨C, (Nat.add_le_add (hc.first a) hB).trans hC, h'⟩

/-- Disjoint insertion families in the same constrained language, one letter longer. -/
theorem packing [Fintype β] (hc : Choices R r k s) (f : β → List α) (hf : Corrects f)
    (hn : ∀ b, (f b).length = m + 1) (hl : ∀ b, (f b).IsChain R) :
    ∃ B : Finset (List α), Fintype.card β * (r + (m * k + s)) ≤ B.card ∧
      ∀ y ∈ B, y.length = m + 2 ∧ y.IsChain R := by
  classical
  choose B hB hb using fun b ↦ sphere R hc (hl b) (hn b)
  refine ⟨Finset.univ.biUnion B, ?_, ?_⟩
  · have hd : (↑(Finset.univ : Finset β) : Set β).PairwiseDisjoint B := by
      intro i _ j _ hne
      exact Finset.disjoint_left.mpr fun z hi hj ↦
        hne (hf i j (common (hb i z hi).1 (hb j z hj).1 (by rw [hn]; omega)))
    rw [Finset.card_biUnion hd]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ hB b)
  · intro z hz
    obtain ⟨b, _, h⟩ := Finset.mem_biUnion.mp hz
    exact ⟨by rw [(hb b z h).1.1, hn], (hb b z h).2⟩

end TDCSG.Smoothing.Horseshoe.Rim.Deletion
