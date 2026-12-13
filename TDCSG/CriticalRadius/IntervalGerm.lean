/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalClosure
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# One-sided germs of interval components

A one-sided germ keeps the vertices and edges that survive every sufficiently small
translation in the specified direction. A finite germ component is the translate of the
whole closed-window component throughout a small one-sided neighborhood of its root.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter Relation Set
open scoped Topology

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- The filter of small translations to the right or left, according to `positive`. -/
def germFilter (positive : Bool) : Filter ℝ :=
  if positive then 𝓝[>] 0 else 𝓝[<] 0

/-- The right germ closes the lower endpoint, and the left germ closes the upper endpoint. -/
def GermActive (positive : Bool) (t : ℝ) (v : ι × ℝ) : Prop :=
  if positive then G.lo v.1 + t ≤ v.2 ∧ v.2 < G.hi v.1 - t
  else G.lo v.1 + t < v.2 ∧ v.2 ≤ G.hi v.1 - t

/-- Edge occurrences whose endpoints both survive small translations in the given direction. -/
def germEdges (positive : Bool) (t : ℝ) : Set (κ × ℝ) :=
  G.edgesOn {v | G.GermActive positive t v}

/-- Translating the root a little in the specified direction tests exactly germ activity. -/
theorem eventually_active_move_iff_germ (positive : Bool) (t : ℝ) (v : ι × ℝ) :
    ∀ᶠ s in germFilter positive, G.Active t (move s v) ↔ G.GermActive positive t v := by
  let lo := G.lo v.1 + t
  let hi := G.hi v.1 - t
  cases positive
  · change ∀ᶠ s in 𝓝[<] (0 : ℝ), lo ≤ v.2 + s ∧ v.2 + s ≤ hi ↔ lo < v.2 ∧ v.2 ≤ hi
    have hlo : ∀ᶠ s in 𝓝[<] (0 : ℝ), lo ≤ v.2 + s ↔ lo < v.2 := by
      by_cases h : lo < v.2
      · filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 h)] with s hs
        exact iff_of_true (by linarith only [hs.1]) h
      · filter_upwards [eventually_mem_nhdsWithin (s := Iio (0 : ℝ))] with s hs
        exact iff_of_false (by linarith only [hs.out, le_of_not_gt h]) h
    have hhi : ∀ᶠ s in 𝓝[<] (0 : ℝ), v.2 + s ≤ hi ↔ v.2 ≤ hi := by
      by_cases h : v.2 ≤ hi
      · filter_upwards [eventually_mem_nhdsWithin (s := Iio (0 : ℝ))] with s hs
        exact iff_of_true (by linarith only [hs.out, h]) h
      · filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 (lt_of_not_ge h))] with s hs
        exact iff_of_false (by linarith only [hs.1]) h
    exact (hlo.and hhi).mono fun _ h ↦ and_congr h.1 h.2
  · change ∀ᶠ s in 𝓝[>] (0 : ℝ), lo ≤ v.2 + s ∧ v.2 + s ≤ hi ↔ lo ≤ v.2 ∧ v.2 < hi
    have hlo : ∀ᶠ s in 𝓝[>] (0 : ℝ), lo ≤ v.2 + s ↔ lo ≤ v.2 := by
      by_cases h : lo ≤ v.2
      · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
        exact iff_of_true (by linarith only [hs.out, h]) h
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (lt_of_not_ge h))] with s hs
        exact iff_of_false (by linarith only [hs.2]) h
    have hhi : ∀ᶠ s in 𝓝[>] (0 : ℝ), v.2 + s ≤ hi ↔ v.2 < hi := by
      by_cases h : v.2 < hi
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with s hs
        exact iff_of_true (by linarith only [hs.2]) h
      · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
        exact iff_of_false (by linarith only [hs.out, le_of_not_gt h]) h
    exact (hlo.and hhi).mono fun _ h ↦ and_congr h.1 h.2

/-- Each edge occurrence in the germ remains available after every sufficiently small
translation in the specified direction. -/
theorem eventually_mem_edges_move_of_mem_germEdges (positive : Bool) (t : ℝ) {p : κ × ℝ}
    (hp : p ∈ G.germEdges positive t) : ∀ᶠ s in germFilter positive, move s p ∈ G.edges t := by
  filter_upwards [G.eventually_active_move_iff_germ positive t (G.left p),
    G.eventually_active_move_iff_germ positive t (G.right p)] with s hl hr
  change G.Active t (G.left (move s p)) ∧ G.Active t (G.right (move s p))
  rw [left_move, right_move]
  exact ⟨hl.2 hp.1, hr.2 hp.2⟩

/-- A finite germ walk persists after a sufficiently small translation in its direction. -/
theorem Reach.eventually_move_of_germ {G : IntervalSystem ι κ} {positive : Bool}
    {t : ℝ} {u v : ι × ℝ}
    (h : G.Reach (G.germEdges positive t) u v) :
    ∀ᶠ s in germFilter positive,
      G.Reach (G.edges t) (IntervalSystem.move s u) (IntervalSystem.move s v) := by
  induction h with
  | refl => exact Eventually.of_forall fun _ ↦ ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨p, hp, hends⟩ := hstep
    filter_upwards [ih, G.eventually_mem_edges_move_of_mem_germEdges positive t hp]
      with s hreach hp
    refine ReflTransGen.tail hreach ⟨IntervalSystem.move s p, hp, ?_⟩
    simp only [left_move, right_move]
    exact hends.imp (fun h ↦ ⟨congrArg (IntervalSystem.move s) h.1,
      congrArg (IntervalSystem.move s) h.2⟩) (fun h ↦ ⟨congrArg (IntervalSystem.move s) h.1,
        congrArg (IntervalSystem.move s) h.2⟩)

/-- A finite germ component translates to the entire component of the shifted root for all
sufficiently small translations in its direction. -/
theorem eventually_comp_move_eq_of_finite_germ [Finite κ] (positive : Bool) {t : ℝ}
    {v : ι × ℝ} (hfin : (G.comp (G.germEdges positive t) v).Finite) :
    ∀ᶠ s in germFilter positive,
      G.comp (G.edges t) (move s v) = move s '' G.comp (G.germEdges positive t) v := by
  let C := G.comp (G.germEdges positive t) v
  let N := C ∪ ⋃ w ∈ C, {z | G.Step univ w z}
  have hN : N.Finite := hfin.union (hfin.biUnion fun _ _ ↦ finite_neighbors)
  have htest : ∀ᶠ s in germFilter positive, ∀ z ∈ N,
      G.Active t (move s z) ↔ G.GermActive positive t z :=
    hN.eventually_all.2 fun z _ ↦ G.eventually_active_move_iff_germ positive t z
  have hwalk : ∀ᶠ s in germFilter positive, ∀ w ∈ C,
      G.Reach (G.edges t) (move s v) (move s w) :=
    hfin.eventually_all.2 fun _ hw ↦ Reach.eventually_move_of_germ hw
  filter_upwards [htest, hwalk] with s hs hwalk
  apply Subset.antisymm
  · refine comp_subset_of_step ⟨v, mem_comp_self, rfl⟩ ?_
    rintro a b ⟨w, hw, rfl⟩ hstep
    let z := move (-s) b
    have hzb : move s z = b := by simpa only [neg_neg] using move_neg_move (-s) b
    have hstep' : G.Step univ w z := by
      simpa only [move_neg_move] using hstep.move (s := -s) (F := univ) fun _ _ ↦ mem_univ _
    have hz : z ∈ N := Or.inr (mem_iUnion₂.2 ⟨w, hw, hstep'⟩)
    have hwa := (hs w (Or.inl hw)).1 hstep.mem_of_edgesOn.1
    have hza := (hs z hz).1 (hzb.symm ▸ hstep.mem_of_edgesOn.2)
    exact ⟨z, Reach.trans hw (reach_of_step (hstep'.to_edgesOn hwa hza)), hzb⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hwalk w hw

private theorem exists_move_mem_component_of_Ioo_subset {t : ℝ} {u : ι × ℝ} {i : ι}
    {a b x : ℝ} (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    {positive : Bool} {P : ℝ → Prop} (hP : ∀ᶠ s in germFilter positive, P s) :
    ∃ s, P s ∧ move s (i, x) ∈ G.comp (G.edges t) u := by
  cases positive
  · obtain ⟨δ, hδ, hP⟩ := (nhdsLT_basis (0 : ℝ)).mem_iff.1 hP
    let l := max (x + δ) a
    have hl : l < x := max_lt (by linarith only [hδ]) hx.1
    obtain ⟨y, hy⟩ := exists_between hl
    have hy' : y ∈ Ioo a b := ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans hx.2⟩
    obtain ⟨z, hz, hmem⟩ := mem_closure_iff_nhds.1 (hsub hy') (Ioo l x)
      (isOpen_Ioo.mem_nhds hy)
    refine ⟨z - x, hP ⟨?_, sub_neg.2 hz.2⟩, ?_⟩
    · linarith only [(le_max_left (x + δ) a).trans_lt hz.1]
    · simpa only [move, add_sub_cancel, componentSlice, mem_ofPred_eq] using hmem
  · obtain ⟨δ, hδ, hP⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hP
    let r := min (x + δ) b
    have hr : x < r := lt_min (by linarith only [hδ]) hx.2
    obtain ⟨y, hy⟩ := exists_between hr
    have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2.trans_le (min_le_right _ _)⟩
    obtain ⟨z, hz, hmem⟩ := mem_closure_iff_nhds.1 (hsub hy') (Ioo x r)
      (isOpen_Ioo.mem_nhds hy)
    refine ⟨z - x, hP ⟨sub_pos.2 hz.1, ?_⟩, ?_⟩
    · linarith only [hz.2.trans_le (min_le_left (x + δ) b)]
    · simpa only [move, add_sub_cancel, componentSlice, mem_ofPred_eq] using hmem

/-- Every point in an open interval contained in the closure of one infinite slice has an
infinite germ component in both directions. -/
theorem germ_comp_infinite_of_Ioo_subset_closure_componentSlice [Finite κ] {t : ℝ}
    {u : ι × ℝ} {i : ι} {a b x : ℝ} (hinf : (G.comp (G.edges t) u).Infinite)
    (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    (positive : Bool) : (G.comp (G.germEdges positive t) (i, x)).Infinite := by
  intro hfin
  obtain ⟨s, heq, hmem⟩ := G.exists_move_mem_component_of_Ioo_subset hsub hx
    (G.eventually_comp_move_eq_of_finite_germ positive hfin)
  rw [comp_eq_of_mem hmem] at heq
  exact hinf (heq.symm ▸ hfin.image (move s))

end TDCSG.CriticalRadius.IntervalSystem
