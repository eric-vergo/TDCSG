/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimShiftPacking

/-!
# Recovering every legal record on the smooth rim
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] [Nonempty α] {h ε : ℝ} {n m : ℕ}
  {f : Option Bool → α} {e : Itinerary ≃ₜ layer h}

/-- The intact count at all lengths, expressed with the calibrated alphabet. -/
def Full (f : Option Bool → α) (h ε : ℝ) (n : ℕ) : Prop :=
  ∀ m, SampleMaximum h ε n (Finset.range (m + 1))
    (Fintype.card (Deletion.Letter α) * (links f false).card ^ m)

omit [Nonempty α] in
theorem all_records (hc : Calibrated f ε n e) (ha : Full f h ε n) (m : ℕ) :
    ∃ B : Finset (List (Deletion.Letter α)),
      B.card = Fintype.card (Deletion.Letter α) * (links f false).card ^ m ∧
      (∀ x, x ∈ B ↔ x.length = m + 1 ∧ x.IsChain (Next f)) ∧
      ∀ x ∈ B, ∃ p, record f p (m + 1) = x := by
  classical
  obtain ⟨A, hA, hs, hsep⟩ := (ha m).1
  let p := fun x : A ↦ e.symm ⟨x.val, hs x.property⟩
  let g := fun x : A ↦ record f (p x) (m+1)
  have hinj : Function.Injective g := by
    intro x y he
    by_contra hne
    obtain ⟨i, hi, hd⟩ := hsep x.property y.property (fun h ↦ hne (Subtype.ext h))
    have ht := (hc (p x) (p y) i i).mpr
      (congrFun (List.ofFn_injective he) ⟨i, Finset.mem_range.mp hi⟩)
    exact hd.not_ge (by simpa [p] using ht)
  let B := Finset.univ.image g
  have hb : B.card = Fintype.card (Deletion.Letter α) * (links f false).card ^ m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hA]
  have ht (x) (hx : x ∈ B) : ∃ q, record f q (m + 1) = x := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p y, rfl⟩
  have hl (x) (hx : x ∈ B) : x.length = m + 1 ∧ x.IsChain (Next f) := by
    obtain ⟨q, rfl⟩ := ht x hx
    exact ⟨length_record _ _ _, record_chain _ _ _⟩
  refine ⟨B, hb, fun x ↦ ⟨hl x, fun hx ↦ ?_⟩, ht⟩
  by_contra hn
  have hu := chain_bound f (m := m) (insert x B) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact hl z hz)
  rw [Finset.card_insert_of_notMem hn, hb] at hu
  omega

omit [Nonempty α] in
/-- Realize an arbitrary legal symbolic code by a physical code of the same size. -/
theorem realize (hc : Calibrated f ε n e) (ha : Full f h ε n)
    (C : Finset (List (Deletion.Letter α))) (hC : Code C)
    (hl : ∀ z ∈ C, z.length = m + 1 ∧ z.IsChain (Next f)) :
    ∃ A, Separated h ε n m A ∧ A.card = C.card ∧
      ((∀ z ∈ C, ∀ t, (z.rotate t).IsChain (Next f)) → Closed f h ε n m A) := by
  classical
  obtain ⟨B, _, hb, ht⟩ := all_records hc ha m
  choose p hp using fun x : C ↦ ht x ((hb x).mpr (hl _ x.property))
  let g (x : C) := (e (p x)).val
  have hg : Function.Injective g := by
    intro x y he
    have he' := e.injective (show e (p x) = e (p y) from Subtype.ext he)
    exact Subtype.ext (by rw [← hp x, ← hp y, he'])
  let A := Finset.univ.image g
  have hm (x : A) : ∃ z : C, g z = x := by simpa [A] using x.property
  have hs : ↑A ⊆ layer h := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e (p z)).property
  refine ⟨A, (corrects_iff hc hs m).mpr ?_, ?_, ?_⟩
  · intro x y hcl
    obtain ⟨u, hu⟩ := hm x
    obtain ⟨v, hv⟩ := hm y
    rw [show (⟨x.val, hs x.property⟩ : layer h) = e (p u) from Subtype.ext hu.symm,
      show (⟨y.val, hs y.property⟩ : layer h) = e (p v) from Subtype.ext hv.symm,
      e.symm_apply_apply, e.symm_apply_apply, hp, hp] at hcl
    have he : u = v := Subtype.ext (by
      by_contra hne
      exact hC u.property v.property hne hcl)
    exact Subtype.ext (hu.symm.trans ((congrArg g he).trans hv))
  · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe]
  · intro hh
    refine ⟨e, hc, ?_⟩
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p z, rfl, by rw [hp]; exact hh z z.property⟩

/-- One-symbol bridges and two repeatable guards with a forbidden closing edge. -/
def Guards (R : α → α → Prop) : Prop :=
  (∀ a b, ∃ c, R a c ∧ R c b) ∧ ∃ a b, R a a ∧ R b b ∧ ¬R b a

end

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
