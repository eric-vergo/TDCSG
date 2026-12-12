/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalSystem
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Finite components at fixed interval windows

A finite component with no endpoint can be translated until it contains an upper endpoint
or a neighbor of a lower endpoint. At that translation it is a component of the graph on
the corresponding left-open, right-closed windows. There are only finitely many such
anchor vertices.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Set

variable {ι κ : Type*} (G : IntervalSystem ι κ) (t : ℝ)

private def lowerVertex (i : ι) : ι × ℝ := (i, G.lo i + t)

private def upperVertex (i : ι) : ι × ℝ := (i, G.hi i - t)

private def endpoints : Set (ι × ℝ) := range (G.lowerVertex t) ∪ range (G.upperVertex t)

private def halfOpen : Set (ι × ℝ) := {v | G.lo v.1 + t < v.2 ∧ v.2 ≤ G.hi v.1 - t}

private def halfOpenAnchors : Set (ι × ℝ) :=
  range (G.upperVertex t) ∪ ⋃ i, {v | G.Step univ (G.lowerVertex t i) v}

private theorem comp_eq_singleton_of_not_active {u : ι × ℝ} (hu : ¬ G.Active t u) :
    G.comp (G.edges t) u = {u} := by
  refine Subset.antisymm (comp_subset_of_step (mem_singleton u) ?_) (singleton_subset_iff.2
    mem_comp_self)
  intro v w hv hstep
  obtain rfl := mem_singleton_iff.1 hv
  exact (hu hstep.mem_of_edgesOn.1).elim

private theorem exists_halfOpen_anchor [Finite κ] {u : ι × ℝ}
    (hC : (G.comp (G.edges t) u).Finite)
    (hinterior : ∀ v ∈ G.comp (G.edges t) u, G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t) :
    ∃ s a, a ∈ G.halfOpenAnchors t ∧
      G.comp (G.edgesOn (G.halfOpen t)) a = move s '' G.comp (G.edges t) u := by
  let C := G.comp (G.edges t) u
  let N := ⋃ v ∈ C, {w | G.Step univ v w}
  let below := {w ∈ N | w.2 < G.lo w.1 + t}
  let upperSlacks := (fun v : ι × ℝ ↦ G.hi v.1 - t - v.2) '' C
  let lowerSlacks := (fun w : ι × ℝ ↦ G.lo w.1 + t - w.2) '' below
  have hN : N.Finite := hC.biUnion fun _ _ ↦ finite_neighbors
  have hbelow : below.Finite := hN.subset fun _ hw ↦ hw.1
  have hslacks : (upperSlacks ∪ lowerSlacks).Finite := (hC.image _).union (hbelow.image _)
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image _ id hslacks
    ⟨G.hi u.1 - t - u.2, Or.inl ⟨u, mem_comp_self, rfl⟩⟩
  have hsnonneg : 0 ≤ s := by
    rcases hs with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · exact sub_nonneg.mpr (hinterior v hv).2.le
    · exact sub_nonneg.mpr hw.2.le
  have hupper (v : ι × ℝ) (hv : v ∈ C) : s ≤ G.hi v.1 - t - v.2 :=
    hmin _ (Or.inl ⟨v, hv, rfl⟩)
  have hlower (w : ι × ℝ) (hw : w ∈ below) : s ≤ G.lo w.1 + t - w.2 :=
    hmin _ (Or.inr ⟨w, hw, rfl⟩)
  have hmoved (v : ι × ℝ) (hv : v ∈ C) : move s v ∈ G.halfOpen t := by
    change G.lo v.1 + t < v.2 + s ∧ v.2 + s ≤ G.hi v.1 - t
    exact ⟨lt_of_lt_of_le (hinterior v hv).1 (le_add_of_nonneg_right hsnonneg),
      by simpa only [add_comm s v.2] using (le_sub_iff_add_le.mp (hupper v hv))⟩
  have htranslated :
      G.comp (G.edgesOn (G.halfOpen t)) (move s u) = move s '' C := by
    refine Subset.antisymm (comp_subset_of_step ⟨u, mem_comp_self, rfl⟩ ?_) ?_
    · intro a b ha hab
      obtain ⟨v, hv, rfl⟩ := ha
      let w := move (-s) b
      have hwb : move s w = b := by simpa only [neg_neg] using move_neg_move (-s) b
      have hwstep : G.Step univ v w := by
        simpa only [move_neg_move] using hab.move (s := -s) (F := univ) (fun _ _ ↦ mem_univ _)
      have hwN : w ∈ N := mem_iUnion₂.2 ⟨v, hv, hwstep⟩
      have hb := hab.mem_of_edgesOn.2
      rw [← hwb] at hb
      change G.lo w.1 + t < w.2 + s ∧ w.2 + s ≤ G.hi w.1 - t at hb
      have hwactive : G.Active t w := by
        refine ⟨le_of_not_gt fun hlt ↦ ?_, le_trans (le_add_of_nonneg_right hsnonneg) hb.2⟩
        have hwbLo : w.2 + s ≤ G.lo w.1 + t := by
          simpa only [add_comm s w.2] using le_sub_iff_add_le.mp (hlower w ⟨hwN, hlt⟩)
        exact (not_lt_of_ge hwbLo) hb.1
      have hclosed := hwstep.to_edgesOn (S := {v | G.Active t v})
        ⟨(hinterior v hv).1.le, (hinterior v hv).2.le⟩ hwactive
      exact ⟨w, Reach.trans hv (reach_of_step hclosed), hwb⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact Reach.move_edgesOn hv hmoved
  suffices ∃ a ∈ move s '' C, a ∈ G.halfOpenAnchors t by
    obtain ⟨a, ha, haAnchor⟩ := this
    exact ⟨s, a, haAnchor, (comp_eq_of_mem (htranslated ▸ ha)).trans htranslated⟩
  rcases hs with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
  · refine ⟨move _ v, ⟨v, hv, rfl⟩, Or.inl ⟨v.1, Prod.ext rfl ?_⟩⟩
    change G.hi v.1 - t = v.2 + (G.hi v.1 - t - v.2)
    simp
  · obtain ⟨v, hv, hvw⟩ := mem_iUnion₂.1 hw.1
    refine ⟨move _ v, ⟨v, hv, rfl⟩, Or.inr (mem_iUnion.2 ⟨w.1, ?_⟩)⟩
    have hwEq : move (G.lo w.1 + t - w.2) w = G.lowerVertex t w.1 :=
      Prod.ext rfl (by simp [move, lowerVertex])
    rw [← hwEq]
    exact hvw.symm.move fun _ _ ↦ mem_univ _

/-- At fixed closed windows, all finite components have uniformly bounded size. -/
theorem exists_uniform_bound_finite_components [Finite ι] [Finite κ] :
    ∃ M : ℕ, ∀ v, (G.comp (G.edges t) v).Finite → (G.comp (G.edges t) v).ncard ≤ M := by
  classical
  let closedSizes := (fun a ↦ (G.comp (G.edges t) a).ncard) '' G.endpoints t
  let halfOpenSizes := (fun a ↦ (G.comp (G.edgesOn (G.halfOpen t)) a).ncard) '' G.halfOpenAnchors t
  have hfinClosed : (G.endpoints t).Finite := (finite_range _).union (finite_range _)
  have hfinHalfOpen : (G.halfOpenAnchors t).Finite :=
    (finite_range _).union (finite_iUnion fun _ ↦ finite_neighbors)
  have hfinSizes : (insert 1 (closedSizes ∪ halfOpenSizes)).Finite :=
    ((hfinClosed.image _).union (hfinHalfOpen.image _)).insert 1
  obtain ⟨M, hM⟩ := hfinSizes.bddAbove
  refine ⟨M, fun u hC ↦ ?_⟩
  by_cases hu : G.Active t u
  · by_cases hend : ∃ a ∈ G.comp (G.edges t) u, a ∈ G.endpoints t
    · obtain ⟨a, ha, haEnd⟩ := hend
      rw [← comp_eq_of_mem ha]
      exact hM (mem_insert_of_mem _ (Or.inl ⟨a, haEnd, rfl⟩))
    · have hinside : G.comp (G.edges t) u ⊆ {v | G.Active t v} :=
        comp_subset_of_step hu fun _ _ _ hstep ↦ hstep.mem_of_edgesOn.2
      have hinterior (v : ι × ℝ) (hv : v ∈ G.comp (G.edges t) u) :
          G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t := by
        have hvActive : G.Active t v := hinside hv
        constructor
        · exact lt_of_le_of_ne hvActive.1 fun heq ↦
            hend ⟨v, hv, Or.inl ⟨v.1, Prod.ext rfl heq⟩⟩
        · exact lt_of_le_of_ne hvActive.2 fun heq ↦
            hend ⟨v, hv, Or.inr ⟨v.1, Prod.ext rfl heq.symm⟩⟩
      obtain ⟨s, a, ha, hcomp⟩ := G.exists_halfOpen_anchor t hC hinterior
      have hcard : (G.comp (G.edgesOn (G.halfOpen t)) a).ncard =
          (G.comp (G.edges t) u).ncard := by
        rw [hcomp, ncard_image_of_injective _ (move_injective s)]
      rw [← hcard]
      exact hM (mem_insert_of_mem _ (Or.inr ⟨a, ha, rfl⟩))
  · rw [G.comp_eq_singleton_of_not_active t hu, ncard_singleton]
    exact hM (mem_insert 1 _)

end TDCSG.CriticalRadius.IntervalSystem
