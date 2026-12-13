/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalLevel

/-!
# Walks avoiding two portal cuts

Between two portal levels, a walk avoiding the portals cannot leave the
slab by more than one step if the start and its neighbours lie inside it.
Every edge crossing the slab boundary has a leaf end in the restricted graph.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

/-- The centre graph with edges incident to either portal set removed. -/
def offPortalGraph (x : ℂ) (ε : ℝ) (lo hi : ℤ) : SimpleGraph Label where
  Adj a b := (centerGraph R x).Adj a b ∧ ¬(IsPortal x ε lo a ∨ IsPortal x ε hi a) ∧
    ¬(IsPortal x ε lo b ∨ IsPortal x ε hi b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

variable {x : ℂ} {ε : ℝ} {lo hi : ℤ} {a b : Label}

private theorem PortalLevel.crossing (hlo : PortalLevel x ε lo) (hhi : PortalLevel x ε hi)
    (he : CenterEdge R x a b) (ha : ¬(IsPortal x ε lo a ∨ IsPortal x ε hi a))
    (hc : (lo < a 0 ∧ a 0 ≤ hi) ↔ ¬(lo < b 0 ∧ b 0 ≤ hi)) :
    (∀ w, (centerGraph R x).Adj a w → w = b) ∨
      (∀ w, (centerGraph R x).Adj b w → w = a) := by
  obtain ⟨j, rfl⟩ := he.2.1
  simp only [Pi.add_apply, basis_apply] at hc
  split_ifs at hc with hj
  · subst j
    obtain h | h : a 0 = lo ∨ a 0 = hi := by omega
    · exact hlo a h he (fun hp ↦ ha (.inl hp))
    · exact hhi a h he (fun hp ↦ ha (.inr hp))
  · rw [add_zero] at hc
    exact (iff_not_self hc).elim

/-- A crossing that avoids both portal sets must end in a leaf, in one
orientation or the other. -/
theorem PortalLevel.leaf_of_crossing (hlo : PortalLevel x ε lo) (hhi : PortalLevel x ε hi)
    (ha : lo < a 0 ∧ a 0 ≤ hi) (hb : ¬(lo < b 0 ∧ b 0 ≤ hi))
    (he : (offPortalGraph x ε lo hi).Adj a b) :
    (∀ w, (centerGraph R x).Adj a w → w = b) ∨
      (∀ w, (centerGraph R x).Adj b w → w = a) := by
  rcases centerGraph_adj.mp he.1 with h | h
  · exact hlo.crossing hhi h he.2.1 (iff_of_true ha hb)
  · exact (hlo.crossing hhi h he.2.2 (iff_of_false hb (not_not_intro ha))).symm

/-- A walk starting at least one step inside the two cuts and avoiding their
portals can end at most one step outside the slab. -/
theorem PortalLevel.confined (hlo : PortalLevel x ε lo) (hhi : PortalLevel x ε hi)
    (hl : lo + 1 < a 0) (hh : a 0 < hi)
    (hp : (offPortalGraph x ε lo hi).Reachable a b) :
    lo ≤ b 0 ∧ b 0 ≤ hi + 1 := by
  let S := {u : Label | lo < u 0 ∧ u 0 ≤ hi}
  have ha : a ∈ S := by change lo < a 0 ∧ a 0 ≤ hi; omega
  have hstart : (offPortalGraph x ε lo hi).neighborSet a ⊆ S := by
    intro u hu
    have h := abs_le.mp (abs_sub_le_one_of_adj hu.1 0)
    change lo < u 0 ∧ u 0 ≤ hi
    omega
  have hcross : ∀ u v, u ∈ S → v ∉ S → (offPortalGraph x ε lo hi).Adj u v →
      (offPortalGraph x ε lo hi).neighborSet u ⊆ {v} ∨
      (offPortalGraph x ε lo hi).neighborSet v ⊆ {u} := by
    intro u v hu hv he
    rcases hlo.leaf_of_crossing hhi hu hv he with h | h
    · exact .inl fun w hw ↦ h w hw.1
    · exact .inr fun w hw ↦ h w hw.1
  rcases hp.mem_or_exists_adj_of_leaf ha hstart hcross with hb | ⟨u, hu, hub⟩
  · exact ⟨hb.1.le, hb.2.trans (by omega)⟩
  · have h := abs_le.mp (abs_sub_le_one_of_adj hub.1 0)
    change lo < u 0 ∧ u 0 ≤ hi at hu
    omega

end TDCSG.Five.Label
