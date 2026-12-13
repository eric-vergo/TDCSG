/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepCoverContact
public import TDCSG.Walls.DeepClearance
public import TDCSG.Walls.DeepRing
import all TDCSG.Walls.DeepRing
import all TDCSG.Walls.PentagridCorners

/-!
# Two sharp exposure thresholds in each one-sided tiling

Every middle-level vertex has a contact clear of all other middle-level disks
exactly below twice the inverse golden ratio. Some vertex has such a contact
exactly below two.
-/

@[expose] public section

open Filter Topology
open scoped goldenRatio

namespace TDCSG.Five.Label

/-- An exposed contact in a point set, with physical centres scaled by two. -/
def HasClearContact (S : Set ℂ) (p : ℂ) (r : ℝ) : Prop :=
  ∃ z : ℂ, ‖z - 2 * p‖ = r ∧ ∀ q ∈ S, q ≠ p → r < ‖z - 2 * q‖

private theorem GenericShift.incident_of_deep {u : ℂ} (hu : GenericShift u) {a : Label}
    (hd : Deep a) (ha : proj a ∈ penroseWindow u) : ∃ x, GridClosed u x a := by
  rw [hu.penroseWindow_eq_pentagrid] at ha
  obtain ⟨b, he, x, hb⟩ := ha
  have hw := weight_congr he
  have hn := hu.gridClosed_weight hb.closed
  unfold Deep at hd
  have h : b = a := eq_of_weight_proj (by omega) he
  exact ⟨x, h ▸ hb.closed⟩

/-- The same horizontal direction works for all other sites of the one-sided model. -/
theorem deep_side_clearance (k : ℕ) {a b : Label} (ha : proj a ∈ penroseSide k)
    (hb : proj b ∈ penroseSide k) (hda : Deep a) (hdb : Deep b)
    (hne : a ≠ b) {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1)) :
    r < ‖2 * (proj b - proj a) - r * deepGap a‖ := by
  unfold penroseSide at ha hb
  simp only [Set.mem_ofPred_eq] at ha hb
  obtain ⟨ε, hε, h₁, h₂⟩ := (frequently_genericShift.and_eventually (ha.and hb)).exists
  have hu : GenericShift ((-1 : ℂ) ^ k * ε) := by
    rcases Nat.even_or_odd k with h | h
    · simpa [h.neg_one_pow] using hε
    · simpa [h.neg_one_pow] using hε.neg
  obtain ⟨x, hx⟩ := hu.incident_of_deep hda h₁
  obtain ⟨y, hy⟩ := hu.incident_of_deep hdb h₂
  exact deep_clearance hu hx hy hda hdb hne hr hr'

private theorem all_clear (k : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1))
    (p : ℂ) (hp : p ∈ deepVertices (penroseSide k)) :
    HasClearContact (deepVertices (penroseSide k)) p r := by
  obtain ⟨ha, a, hda, rfl⟩ := hp
  refine ⟨2 * proj a + r * deepGap a, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_mul, norm_deepGap, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  · rintro _ ⟨hb, b, hdb, rfl⟩ hne
    rw [norm_sub_rev, show 2 * proj b - (2 * proj a + r * deepGap a) =
      2 * (proj b - proj a) - r * deepGap a by ring]
    exact deep_side_clearance k ha hb hda hdb (fun he ↦ hne (congrArg proj he.symm)) hr hr'

private theorem ring_unit_chain :
    (deepRing.map proj).IsChain (fun x y ↦ ‖x - y‖ = 1) := by
  rw [List.isChain_map]
  refine deepRing_chain.imp ?_
  rintro a b ⟨i, rfl | rfl⟩
  · rw [norm_sub_rev, map_add, proj_basis, add_sub_cancel_left, norm_dir]
  · rw [map_add, proj_basis, add_sub_cancel_left, norm_dir]

theorem deep_side_walk_exposure_iff (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ (l : List ℂ) (p : ℂ), (∀ q ∈ l ++ [p], q ∈ deepVertices (penroseSide k)) →
      (l ++ [p]).IsChain (fun x y ↦ ‖x - y‖ = 1) → (l ++ [p]).Nodup →
      ∃ z : ℂ, ‖z - 2 * p‖ = r ∧ ∀ q ∈ l, r < ‖z - 2 * q‖) ↔ r < 2 * (φ - 1) := by
  constructor
  · intro h
    by_contra! hr'
    have he : deepRing.dropLast.map proj ++ [proj deepRingCenter] = deepRing.map proj := by
      rw [← List.map_singleton, ← List.map_append, deepRing_append_endpoint]
    have hm : ∀ q ∈ deepRing.map proj, q ∈ deepVertices (penroseSide k) := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact ⟨deepRing_penroseSide k ha, a, deepRing_deep ha, rfl⟩
    obtain ⟨z, hz, ht⟩ := h (deepRing.dropLast.map proj) (proj deepRingCenter)
      (by rw [he]; exact hm) (by rw [he]; exact ring_unit_chain)
      (by rw [he]; exact deepRing_nodup_proj)
    obtain ⟨b, hb, hh⟩ := deepRing_covered hr' hz
    exact (ht _ (List.mem_map.mpr ⟨b, hb, rfl⟩)).not_ge hh
  · intro hr' l p h _ hn
    obtain ⟨z, hz, ht⟩ := all_clear k hr hr' p (h _ (by simp))
    exact ⟨z, hz, fun q hq ↦ ht q (h _ (List.mem_append_left _ hq))
      ((List.nodup_append.mp hn).2.2 q hq p (by simp))⟩

theorem deep_all_exposure_iff (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ p ∈ deepVertices (penroseSide k), HasClearContact (deepVertices (penroseSide k)) p r) ↔
      r < 2 * (φ - 1) := by
  refine ⟨fun h ↦ (deep_side_walk_exposure_iff k hr).mp ?_, all_clear k hr⟩
  intro l p hs _ hn
  obtain ⟨z, hz, ht⟩ := h p (hs _ (by simp))
  exact ⟨z, hz, fun q hq ↦ ht q (hs _ (List.mem_append_left _ hq))
    ((List.nodup_append.mp hn).2.2 q hq p (by simp))⟩

theorem deep_some_exposure_iff (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∃ p ∈ deepVertices (penroseSide k), HasClearContact (deepVertices (penroseSide k)) p r) ↔
      r < 2 := by
  rw [← not_le, ← deep_contacts_covered_iff k hr]
  unfold HasClearContact
  push Not
  rfl

end TDCSG.Five.Label

end
