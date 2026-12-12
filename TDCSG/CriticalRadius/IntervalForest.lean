/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalSystem
public import Mathlib.Order.RelClasses
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
# Counting ordered edge occurrences in finite components

Keep each occurrence whose endpoints are disconnected using the earlier occurrences.
The number kept in a finite component is one less than the number of vertices, allowing
loops and parallel occurrences.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Relation Set
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- The occurrences in `E` strictly earlier than `p` in the relation `r`. -/
def earlier (E : Set (κ × ℝ)) (r : κ × ℝ → κ × ℝ → Prop) (p : κ × ℝ) :
    Set (κ × ℝ) := {q ∈ E | r q p}

/-- The occurrences whose endpoints are disconnected using the earlier occurrences. -/
def kept (E : Set (κ × ℝ)) (r : κ × ℝ → κ × ℝ → Prop) : Set (κ × ℝ) :=
  {p ∈ E | ¬ G.Reach (earlier E r p) (G.left p) (G.right p)}

/-- The occurrences of `F` whose source vertex is `v`. -/
def outgoing (F : Set (κ × ℝ)) (v : ι × ℝ) : Set (κ × ℝ) :=
  {p ∈ F | G.left p = v}

/-- Only finitely many occurrences have a given source if there are finitely many types. -/
theorem finite_outgoing [Finite κ] (F : Set (κ × ℝ)) (v : ι × ℝ) :
    (G.outgoing F v).Finite := by
  refine (finite_range fun e : κ ↦ (e, v.2)).subset ?_
  rintro ⟨e, x⟩ ⟨_, h⟩
  exact ⟨e, Prod.ext rfl (congrArg Prod.snd h).symm⟩

variable {G} {E : Set (κ × ℝ)} {p : κ × ℝ} {u v : ι × ℝ}

private theorem reach_insert_iff :
    G.Reach (insert p E) u v ↔
      G.Reach E u v ∨
      (G.Reach E u (G.left p) ∧ G.Reach E (G.right p) v) ∨
      (G.Reach E u (G.right p) ∧ G.Reach E (G.left p) v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl ReflTransGen.refl
    | tail _ hs ih =>
      obtain ⟨q, hq, hends⟩ := hs
      rcases mem_insert_iff.1 hq with rfl | hq
      · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inl ⟨h, ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h, ReflTransGen.refl⟩)
          · exact Or.inl h
        · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr (Or.inr ⟨h, ReflTransGen.refl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h, ReflTransGen.refl⟩)
      · have hstep := reach_of_step (show G.Step E _ _ from ⟨q, hq, hends⟩)
        exact ih.elim (fun h ↦ Or.inl (h.trans hstep)) fun h ↦ Or.inr
          (h.imp (fun ⟨ha, hb⟩ ↦ ⟨ha, hb.trans hstep⟩)
            (fun ⟨ha, hb⟩ ↦ ⟨ha, hb.trans hstep⟩))
  · intro h
    have hsubset : E ⊆ insert p E := subset_insert p E
    have hp : G.Reach (insert p E) (G.left p) (G.right p) :=
      reach_of_step ⟨p, mem_insert _ _, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h.mono hsubset
    · exact (ha.mono hsubset).trans (hp.trans (hb.mono hsubset))
    · exact (ha.mono hsubset).trans (hp.symm.trans (hb.mono hsubset))

private theorem comp_insert_of_reach (h : G.Reach E (G.left p) (G.right p)) :
    G.comp (insert p E) = G.comp E := by
  funext u
  ext v
  change G.Reach (insert p E) u v ↔ G.Reach E u v
  rw [reach_insert_iff]
  constructor
  · rintro (huv | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact huv
    · exact hu.trans (h.trans hv)
    · exact hu.trans (h.symm.trans hv)
  · exact Or.inl

open scoped Classical in
private theorem comp_insert_eq (u : ι × ℝ) :
    G.comp (insert p E) u =
      if u ∈ G.comp E (G.left p) ∪ G.comp E (G.right p) then
        G.comp E (G.left p) ∪ G.comp E (G.right p)
      else G.comp E u := by
  classical
  split_ifs with hu
  · have hleft : u ∈ G.comp (insert p E) (G.left p) :=
      reach_insert_iff.mpr (hu.elim Or.inl (fun h ↦ Or.inr (Or.inl ⟨ReflTransGen.refl, h⟩)))
    rw [comp_eq_of_mem hleft]
    ext v
    change G.Reach (insert p E) (G.left p) v ↔
      G.Reach E (G.left p) v ∨ G.Reach E (G.right p) v
    rw [reach_insert_iff]
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨ReflTransGen.refl, h⟩)
  · ext v
    change G.Reach (insert p E) u v ↔ G.Reach E u v
    rw [reach_insert_iff]
    exact ⟨fun h ↦ h.elim id (fun h ↦ h.elim (fun h ↦ (hu (Or.inl h.1.symm)).elim)
      (fun h ↦ (hu (Or.inr h.1.symm)).elim)), Or.inl⟩

private theorem ncard_comp_image_insert_add_one {V : Set (ι × ℝ)} (hV : V.Finite)
    (hl : G.left p ∈ V) (hr : G.right p ∈ V) (h : ¬ G.Reach E (G.left p) (G.right p)) :
    (G.comp (insert p E) '' V).ncard + 1 = (G.comp E '' V).ncard := by
  classical
  let A := G.comp E (G.left p)
  let B := G.comp E (G.right p)
  -- The other components appear unchanged in both images.
  let P := G.comp E '' V \ {A, B}
  have hAB : A ≠ B := by
    intro heq
    apply h
    change G.right p ∈ A
    rw [heq]
    exact mem_comp_self
  have hA : A ∈ G.comp E '' V := ⟨_, hl, rfl⟩
  have hB : B ∈ G.comp E '' V := ⟨_, hr, rfl⟩
  have hfin : P.Finite := (hV.image _).sdiff
  have hOld : G.comp E '' V = insert A (insert B P) := by
    ext W
    dsimp only [P]
    simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · intro hW
      by_cases ha : W = A
      · exact Or.inl ha
      by_cases hb : W = B
      · exact Or.inr (Or.inl hb)
      exact Or.inr (Or.inr ⟨hW, by simp [ha, hb]⟩)
    · rintro (rfl | rfl | hW)
      · exact hA
      · exact hB
      · exact hW.1
  have hav (w : ι × ℝ) : w ∈ A ∪ B ↔ G.comp E w ∈ ({A, B} : Set (Set (ι × ℝ))) := by
    change (w ∈ A ∨ w ∈ B) ↔ _
    rw [mem_insert_iff, mem_singleton_iff]
    constructor
    · exact fun h ↦ h.imp comp_eq_of_mem comp_eq_of_mem
    · rintro (heq | heq)
      · exact Or.inl (by rw [← heq]; exact mem_comp_self)
      · exact Or.inr (by rw [← heq]; exact mem_comp_self)
  have hNew : G.comp (insert p E) '' V = insert (A ∪ B) P := by
    ext W
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [comp_insert_eq]
      change (if w ∈ A ∪ B then A ∪ B else G.comp E w) ∈ _
      split_ifs with hmem
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨⟨w, hw, rfl⟩, mt (hav w).2 hmem⟩
    · rw [mem_insert_iff]
      rintro (rfl | ⟨⟨w, hw, rfl⟩, hwP⟩)
      · have hleft : G.left p ∈ A ∪ B := Or.inl mem_comp_self
        exact ⟨_, hl, by rw [comp_insert_eq, ite_eq_left hleft]⟩
      · exact ⟨w, hw, by rw [comp_insert_eq, ite_eq_right (mt (hav w).1 hwP)]⟩
  have hmerged : A ∪ B ∉ P := by
    rintro ⟨⟨w, _, heq⟩, _⟩
    have hleft : G.left p ∈ G.comp E w := by
      rw [heq]
      exact Or.inl mem_comp_self
    have hright : G.right p ∈ G.comp E w := by
      rw [heq]
      exact Or.inr mem_comp_self
    exact h (Reach.trans (Reach.symm hleft) hright)
  have hBP : B ∉ P := fun hb ↦ hb.2 (by simp)
  have hAP : A ∉ insert B P := fun ha ↦ (mem_insert_iff.mp ha).elim hAB
    (fun ha ↦ ha.2 (mem_insert _ _))
  rw [hOld, hNew, ncard_insert_of_notMem hmerged hfin, ncard_insert_of_notMem hAP (hfin.insert _),
    ncard_insert_of_notMem hBP hfin]

open scoped Classical in
private theorem kept_insert_of_last (r : κ × ℝ → κ × ℝ → Prop)
    [IsStrictTotalOrder (κ × ℝ) r] (hp : ∀ q ∈ E, r q p) :
    G.kept (insert p E) r =
      if G.Reach E (G.left p) (G.right p) then G.kept E r else insert p (G.kept E r) := by
  classical
  have hearlier : earlier (insert p E) r p = E := by
    ext q
    exact ⟨fun h ↦ (mem_insert_iff.mp h.1).elim
      (fun heq ↦ (irrefl_of r p (heq ▸ h.2)).elim) id,
      fun h ↦ ⟨mem_insert_of_mem _ h, hp q h⟩⟩
  have hnot : p ∉ E := fun h ↦ irrefl_of r p (hp p h)
  have hnew : p ∈ G.kept (insert p E) r ↔ ¬ G.Reach E (G.left p) (G.right p) := by
    simp [kept, hearlier]
  have hold (q : κ × ℝ) (hq : q ≠ p) :
      q ∈ G.kept (insert p E) r ↔ q ∈ G.kept E r := by
    have heq (h : q ∈ E) : earlier (insert p E) r q = earlier E r q := by
      ext x
      exact ⟨fun hx ↦ ⟨(mem_insert_iff.mp hx.1).elim
        (fun heq ↦ (asymm_of r (hp q h) (heq ▸ hx.2)).elim) id, hx.2⟩,
        fun hx ↦ ⟨mem_insert_of_mem _ hx.1, hx.2⟩⟩
    constructor
    · intro h
      have hqE := (mem_insert_iff.mp h.1).resolve_left hq
      exact ⟨hqE, heq hqE ▸ h.2⟩
    · intro h
      exact ⟨mem_insert_of_mem _ h.1, (heq h.1).symm ▸ h.2⟩
  ext q
  by_cases hq : q = p
  · subst q
    rw [hnew]
    by_cases h : G.Reach E (G.left p) (G.right p)
    · simp [h, kept, hnot]
    · simp [h]
  · rw [hold q hq]
    split_ifs <;> simp [hq]

/-- On finite sets of vertices and occurrences, the kept occurrences and the components
together count the vertices. The vertex set must contain both endpoints of every occurrence. -/
theorem ncard_kept_add_ncard_comp_image (E : Set (κ × ℝ)) (hE : E.Finite)
    (V : Set (ι × ℝ)) (hV : V.Finite) (hEV : ∀ q ∈ E, G.left q ∈ V ∧ G.right q ∈ V)
    (r : κ × ℝ → κ × ℝ → Prop) [IsStrictTotalOrder (κ × ℝ) r] :
    (G.kept E r).ncard + (G.comp E '' V).ncard = V.ncard := by
  classical
  let : LinearOrder (κ × ℝ) := linearOrderOfSTO r
  lift E to Finset (κ × ℝ) using hE
  induction E using Finset.induction_on_max with
  | empty =>
    have hcomp : G.comp ∅ = fun v ↦ {v} := by
      funext u
      refine Subset.antisymm (comp_subset_of_step (mem_singleton u) ?_) ?_
      · rintro a b _ ⟨q, hq, _⟩
        exact hq.elim
      · exact singleton_subset_iff.mpr mem_comp_self
    have hkept : G.kept ∅ r = ∅ := by ext q; simp [kept]
    rw [Finset.coe_empty, hkept, ncard_empty, zero_add, hcomp]
    exact ncard_image_of_injective V singleton_injective
  | insert p F hp ih =>
    rw [Finset.coe_insert] at hEV ⊢
    have hlast : ∀ q ∈ (F : Set (κ × ℝ)), r q p := hp
    have hprev := ih fun q hq ↦ hEV q (mem_insert_of_mem _ hq)
    have hpV := hEV p (mem_insert _ _)
    rw [kept_insert_of_last r hlast]
    split_ifs with h
    · rwa [comp_insert_of_reach h]
    · have hprevFin : (G.kept (F : Set (κ × ℝ)) r).Finite :=
        F.finite_toSet.subset fun _ hq ↦ hq.1
      have hpnot : p ∉ G.kept (F : Set (κ × ℝ)) r :=
        fun hq ↦ irrefl_of r p (hlast p hq.1)
      rw [ncard_insert_of_notMem hpnot hprevFin]
      have hmerge := ncard_comp_image_insert_add_one hV hpV.1 hpV.2 h
      omega

private theorem reach_restrict_component {F : Set (κ × ℝ)} {w : ι × ℝ}
    (hFE : F ⊆ E) (hu : u ∈ G.comp E w) (h : G.Reach F u v) :
    G.Reach (F ∩ {q | G.left q ∈ G.comp E w}) u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail v z hv hz ih =>
    have hvC := Reach.trans hu (Reach.mono hv hFE)
    obtain ⟨q, hq, hends⟩ := hz
    have hl : G.left q ∈ G.comp E w := by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvC
      · exact Reach.trans hvC (reach_of_step ⟨q, hFE hq, Or.inr ⟨rfl, rfl⟩⟩)
    exact ReflTransGen.tail ih ⟨q, ⟨hq, hl⟩, hends⟩

/-- In a finite component, the total number of kept occurrences, counted at their sources,
plus one is the number of vertices. -/
theorem sum_ncard_outgoing_kept_add_one [Finite κ] (G : IntervalSystem ι κ)
    (E : Set (κ × ℝ)) (r : κ × ℝ → κ × ℝ → Prop) [IsStrictTotalOrder (κ × ℝ) r]
    {u : ι × ℝ} (hfin : (G.comp E u).Finite) :
    (∑ v ∈ hfin.toFinset, (G.outgoing (G.kept E r) v).ncard) + 1 =
      (G.comp E u).ncard := by
  let C := G.comp E u
  let E' := E ∩ {q | G.left q ∈ C}
  have hsub : E' ⊆ E := inter_subset_left
  have hfinE' : E'.Finite := by
    refine (hfin.biUnion fun v _ ↦ G.finite_outgoing E v).subset ?_
    intro q hq
    exact mem_iUnion₂.mpr ⟨_, hq.2, ⟨hq.1, rfl⟩⟩
  have hend (q : κ × ℝ) (hq : q ∈ E') : G.left q ∈ C ∧ G.right q ∈ C :=
    ⟨hq.2, Reach.trans hq.2 (reach_of_step ⟨q, hq.1, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hcomponent : G.comp E' u = C :=
    Subset.antisymm (fun _ h ↦ Reach.mono h hsub)
      (fun _ h ↦ reach_restrict_component Subset.rfl mem_comp_self h)
  have himage : G.comp E' '' C = {C} := by
    ext S
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_singleton_iff.mpr ((comp_eq_of_mem (hcomponent.symm ▸ hv)).trans hcomponent)
    · rintro (rfl : S = C)
      exact ⟨u, mem_comp_self, hcomponent⟩
  have hkept (q : κ × ℝ) (hq : G.left q ∈ C) :
      q ∈ G.kept E' r ↔ q ∈ G.kept E r := by
    have hearlier : earlier E' r q = earlier E r q ∩ {p | G.left p ∈ C} := by
      ext p
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    have hreach : G.Reach (earlier E' r q) (G.left q) (G.right q) ↔
        G.Reach (earlier E r q) (G.left q) (G.right q) := by
      rw [hearlier]
      exact ⟨fun h ↦ h.mono inter_subset_left, fun h ↦
        reach_restrict_component (fun _ h ↦ h.1) hq h⟩
    exact and_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq⟩⟩ (not_congr hreach)
  have hunion : (⋃ v ∈ C, G.outgoing (G.kept E r) v) = G.kept E' r := by
    ext q
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨v, hv, hkeep, hq⟩
      exact (hkept q (hq ▸ hv)).2 hkeep
    · intro h
      have hq : G.left q ∈ C := h.1.2
      exact ⟨_, hq, (hkept q hq).1 h, rfl⟩
  have hdisj : C.PairwiseDisjoint (G.outgoing (G.kept E r)) := by
    intro v _ w _ hvw
    exact Set.disjoint_left.mpr fun _ hqv hqw ↦ hvw (hqv.2.symm.trans hqw.2)
  have hsum := hfin.ncard_biUnion (fun v _ ↦ G.finite_outgoing (G.kept E r) v) hdisj
  rw [hunion, finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  rw [← hsum]
  have hcount := G.ncard_kept_add_ncard_comp_image E' hfinE' C hfin hend r
  rwa [himage, ncard_singleton] at hcount

end TDCSG.CriticalRadius.IntervalSystem
