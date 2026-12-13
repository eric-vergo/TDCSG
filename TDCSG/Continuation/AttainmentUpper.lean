/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.NormalForm
public import TDCSG.Supercritical.Descent
import TDCSG.Continuation.AttainmentWalk
import TDCSG.DiskUnion

/-!
# Global reachability at large radii

Once the endpoints have been moved into the core of radius two, a bounded lattice walk
realizes the conjugated motion. Undoing the second descent yields the prescribed map
on the whole plane. Only membership of the two endpoints remains to be checked.
-/

public section

open scoped ENNReal
open Metric TDCSG.Supercritical TDCSG.Family

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x : ℂ} {g : ℂ → ℂ}

/-- A sufficient bound to realize motions with both endpoints in the core. -/
theorem active_of_norm_le_three (hn : 4 ≤ n) (hr : 8 * (n : ℝ) + 21 ≤ r)
    (w : List Letter) (hx : ‖x‖ ≤ 3) (hy : ‖globalWord n w x‖ ≤ 3) :
    Active n r (globalWord n w) x := by
  obtain ⟨u, b, hu, hu', he⟩ := exists_normalForm hn w x
  let f := globalWord n u
  let P (z : ℂ) := Active n r (fun y ↦ f y + (z - f x)) x
  have hp : P (f x) := by
    have h : Active n r f x :=
      ⟨u, rfl, (wordCost_le_iff (by linarith : 0 ≤ r)).mp (by linarith)⟩
    simpa [P] using h
  have step (z : ℂ) (hz : P z) (hb : ‖z‖ ≤ 5 + 2 * n * (4 : ℝ)) (j : Fin n) :
      P (z + translationVector n j) ∧ P (z - translationVector n j) := by
    have hb' : ‖f x + (z - f x)‖ + 16 ≤ r := by rw [add_sub_cancel]; linarith
    obtain ⟨ha, hs⟩ := active_translationVector hn j hb'
    constructor
    · convert Active.comp hz ha using 1
      funext y
      simp only [Function.comp_apply]
      abel
    · convert Active.comp hz hs using 1
      funext y
      simp only [Function.comp_apply]
      abel
  have h := bounded_lattice_walk (by norm_num : (0 : ℝ) ≤ 4) (norm_translationVector_le n)
    P step b (f x) hp (by unfold f; linarith) (by unfold f; rw [← he]; linarith)
  unfold P at h
  simp only [add_sub_cancel_left] at h
  simpa only [f, ← he] using h

private theorem active_descent (hn : 4 ≤ n) (hr : 2 ≤ r) (hx : x ∈ closedUnion r) :
    ∃ g, Active n r g x ∧ ‖g x‖ ≤ 3 := by
  obtain ⟨y, hy, hcore⟩ := orbit_meets_closedUnion (m := n) (n := n) (r := 2)
    (by omega) (by omega) (by omega) le_rfl hr hx
  obtain ⟨g, hg, rfl⟩ := (mem_orbit_iff_active (by omega : n ≠ 0)).mp hy
  exact ⟨g, hg, by linarith [norm_le_of_mem_diskUnion hcore, max_self (2 : ℝ)]⟩

/-- All represented motions between points in the two disks are active at large radius. -/
theorem active_of_mem_closedUnion (hn : 4 ≤ n) (hr : 8 * (n : ℝ) + 21 ≤ r)
    (hg : ∃ w, globalWord n w = g) (hx : x ∈ closedUnion r) (hy : g x ∈ closedUnion r) :
    Active n r g x := by
  obtain ⟨w, rfl⟩ := hg
  obtain ⟨a, ha, hx'⟩ := active_descent hn (by linarith) hx
  obtain ⟨b, hb, hy'⟩ := active_descent hn (by linarith) hy
  obtain ⟨a', ha', he, -⟩ := ha.exists_inverse
  obtain ⟨b', hb', hf, -⟩ := hb.exists_inverse
  obtain ⟨u, hu, -⟩ := ha'
  obtain ⟨v, hv, -⟩ := hb
  have heq : globalWord n (u ++ w ++ v) = b ∘ globalWord n w ∘ a' := by
    funext z
    rw [globalWord_append, globalWord_append, hu, hv]
    rfl
  have hm := active_of_norm_le_three hn hr (u ++ w ++ v) hx' (by
    simpa only [heq, Function.comp_apply, he x] using hy')
  rw [heq] at hm
  have ha'' := ha.comp hm
  have he' : (b ∘ globalWord n w ∘ a') ∘ a = b ∘ globalWord n w :=
    funext fun z ↦ by simp only [Function.comp_apply, he z]
  rw [he'] at ha''
  have ht := ha''.comp hb'
  rwa [show b' ∘ b ∘ globalWord n w = globalWord n w from funext fun z ↦ hf _] at ht

theorem Active.endpoints (ha : Active n r g x) (hg : g ≠ id) :
    x ∈ closedUnion r ∧ g x ∈ closedUnion r := by
  have hx : x ∈ closedUnion r := by
    obtain ⟨w, rfl, hw⟩ := ha
    cases w with
    | nil => exact (hg rfl).elim
    | cons l w => cases l <;> first | exact Or.inl hw.1 | exact Or.inr hw.1
  obtain ⟨f, hf, he⟩ := ha.mem_orbit
  exact ⟨hx, he ▸ apply_mem_diskUnion hf hx⟩

private theorem closedUnion_iff : x ∈ closedUnion r ↔
    min (dist x leftCenter) (dist x rightCenter) ≤ r := by rw [min_le_iff]; rfl

private theorem openUnion_iff : x ∈ openUnion r ↔
    min (dist x leftCenter) (dist x rightCenter) < r := by rw [min_lt_iff]; rfl

/-- There are no missed infima at or above the large-radius bound. -/
theorem active_of_radius_le_of_large (hn : 4 ≤ n) (hr : 8 * (n : ℝ) + 21 ≤ r)
    (h : radius n g x ≤ ENNReal.ofReal r) : Active n r g x := by
  by_cases hg : g = id
  · exact ⟨[], hg.symm, trivial⟩
  have ha := (radius_le_iff (by linarith : 0 ≤ r)).mp h
  refine active_of_mem_closedUnion hn hr (radius_lt_top_iff.mp
    (h.trans_lt ENNReal.ofReal_lt_top)) (closedUnion_iff.mpr ?_) (closedUnion_iff.mpr ?_)
  · apply le_of_forall_gt
    intro s hs
    obtain ⟨t, ht, ht'⟩ := exists_between hs
    exact (closedUnion_iff.mp ((ha t ht).endpoints hg).1).trans_lt ht'
  · apply le_of_forall_gt
    intro s hs
    obtain ⟨t, ht, ht'⟩ := exists_between hs
    exact (closedUnion_iff.mp ((ha t ht).endpoints hg).2).trans_lt ht'

/-- Strict activity above the bound is determined by the two open endpoint conditions. -/
theorem radius_lt_iff_mem_openUnion (hn : 4 ≤ n) (hr : 8 * (n : ℝ) + 21 < r)
    (hg : ∃ w, globalWord n w = g) (hne : g ≠ id) :
    radius n g x < ENNReal.ofReal r ↔ x ∈ openUnion r ∧ g x ∈ openUnion r := by
  rw [radius_lt_iff (by linarith : 0 < r)]
  constructor
  · rintro ⟨s, hs, ha⟩
    obtain ⟨hx, hy⟩ := ha.endpoints hne
    exact ⟨openUnion_iff.mpr ((closedUnion_iff.mp hx).trans_lt hs),
      openUnion_iff.mpr ((closedUnion_iff.mp hy).trans_lt hs)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨_, max_lt hr (max_lt (openUnion_iff.mp hx) (openUnion_iff.mp hy)),
      active_of_mem_closedUnion hn (le_max_left _ _) hg (closedUnion_iff.mpr ?_)
        (closedUnion_iff.mpr ?_)⟩
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)

end TDCSG.Continuation

end
