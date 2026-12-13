/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Dynamics.PeriodicPts.Defs
public import TDCSG.CriticalRadius.LensTurns

/-!
# Returns to the left disk

Uniformly bounded subsets of the left disk that contain their left turns and their adjacent
right turns within the left disk suffice to bound every orbit of the two-disk group.
-/

@[expose] public section

open Function Set
open scoped BigOperators

namespace TDCSG.Family

/-- If every point of the left disk lies in a uniformly bounded subset of that disk closed under
left turns and under forward and backward right turns within the left disk, the two-disk group
is finite for every right radius. -/
theorem finite_GG_of_left_traps {n : ℕ} (hn : n ≠ 0) {r R : ℝ} (N : ℕ)
    (h : ∀ p ∈ leftDisk r, ∃ S : Set ℂ, p ∈ S ∧ S ⊆ leftDisk r ∧ S.encard ≤ N ∧
      MapsTo (rotation n leftCenter) S S ∧
      (∀ z ∈ S, rotation n rightCenter z ∈ leftDisk r → rotation n rightCenter z ∈ S) ∧
      (∀ z ∈ S, ∀ w ∈ leftDisk r, rotation n rightCenter w = z → w ∈ S)) :
    Finite (GG n n r R) := by
  let B : ℂ → ℂ := permB n R
  let T (S : Set ℂ) : Set ℂ := ⋃ k : Fin n, (B^[k.val]) '' S
  have hperiod (x : ℂ) : IsPeriodicPt B n x := by
    change (genB n R)^[n] x = x
    rw [iterate_genB_self hn, id_eq]
  have hmem {S : Set ℂ} {x : ℂ} (hx : x ∈ S) (k : ℕ) : B^[k] x ∈ T S :=
    mem_iUnion.2 ⟨⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, x, hx,
      (hperiod x).iterate_mod_apply k⟩
  have hST (S : Set ℂ) : S ⊆ T S := fun _ hx ↦ hmem hx 0
  have hB (S : Set ℂ) : permB n R ∈ preserving (T S) := by
    apply mem_preserving_of_mapsTo hn (iterate_genB_self hn R)
    intro y hy
    obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hy
    change B (B^[k.val] x) ∈ T S
    rw [← iterate_succ_apply' B k.val x]
    exact hmem hx (k.val + 1)
  have hT {S : Set ℂ} {M : ℕ} (hS : S.encard ≤ M) : (T S).encard ≤ (n * M : ℕ) := by
    calc
      _ ≤ ∑ k : Fin n, ((B^[k.val]) '' S).encard := encard_iUnion_le_of_fintype _
      _ ≤ ∑ _ : Fin n, (M : ℕ∞) :=
        Finset.sum_le_sum fun k _ ↦ (encard_image_le _ _).trans hS
      _ = _ := by simp [nsmul_eq_mul]
  refine finite_of_encard_orbit_le (max (n * N) n) fun p ↦ ?_
  by_cases hp : ∃ q ∈ orbit n n r R p, q ∈ leftDisk r
  · obtain ⟨q, hq, hql⟩ := hp
    rw [← mulAction_orbit_eq] at hq
    rw [← mulAction_orbit_eq, ← MulAction.orbit_eq_iff.2 hq, mulAction_orbit_eq]
    obtain ⟨S, hqS, hSl, hSN, hleft, hnext, hprev⟩ := h q hql
    have hreturn : T S ∩ leftDisk r ⊆ S := by
      rintro x ⟨hx, hxl⟩
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
      change (diskRotation n rightCenter R)^[k.val] z ∈ leftDisk r at hxl
      change (diskRotation n rightCenter R)^[k.val] z ∈ S
      by_cases hzr : z ∈ rightDisk R
      · rw [iterate_diskRotation_of_mem hzr] at hxl ⊢
        have hrotation : MapsTo (rotation n rightCenter) (rightDisk R) (rightDisk R) :=
          fun _ hw ↦ by simpa only [rightDisk, Metric.mem_closedBall, dist_rotation] using hw
        have hxr := hrotation.iterate k.val hzr
        have hSz : S ∩ rightDisk R ⊆ leftDisk r ∩ rightDisk R :=
          fun _ hw ↦ ⟨hSl hw.1, hw.2⟩
        exact (iterate_rotation_mem_of_lens_steps_of_radii hn (.inr rfl) hSz
          (fun w hw hw' ↦ ⟨hnext w hw.1 hw'.1, hw'.2⟩)
          (fun w hw v hv he ↦ ⟨hprev w hw.1 v hv.1 he, hv.2⟩)
          ⟨hz, hzr⟩ k.val ⟨hxl, hxr⟩).1
      · rwa [iterate_diskRotation_of_notMem hzr]
    have hA : permA n r ∈ preserving (T S) := by
      apply mem_preserving_of_mapsTo hn (iterate_genA_self hn r)
      intro z hz
      by_cases hzl : z ∈ leftDisk r
      · rw [show permA n r z = rotation n leftCenter z from diskRotation_of_mem hzl]
        exact hST S (hleft (hreturn ⟨hz, hzl⟩))
      · rwa [permA_apply_of_notMem hzl]
    exact (encard_le_encard (orbit_subset (hST S hqS) hA (hB S))).trans
      ((hT hSN).trans (by exact_mod_cast le_max_left (n * N) n))
  · have hseed : p ∈ ({p} : Set ℂ) := mem_singleton p
    have hTO : T {p} ⊆ orbit n n r R p := by
      intro y hy
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
      rw [mem_singleton_iff.1 hz]
      have hmap : MapsTo B (orbit n n r R p) (orbit n n r R p) :=
        fun _ hx ↦ apply_mem_orbit (permB_mem_GG n n r R) hx
      exact (hmap.iterate k.val) (mem_orbit_self n n r R p)
    have hA : permA n r ∈ preserving (T {p}) := by
      apply mem_preserving_of_mapsTo hn (iterate_genA_self hn r)
      intro z hz
      rw [permA_apply_of_notMem (fun hzl ↦ hp ⟨z, hTO hz, hzl⟩)]
      exact hz
    have hcard : ({p} : Set ℂ).encard ≤ (1 : ℕ) := by simp
    exact (encard_le_encard (orbit_subset (hST {p} hseed) hA (hB {p}))).trans
      ((hT hcard).trans (by exact_mod_cast (mul_one n).le.trans (le_max_right (n * N) n)))

end TDCSG.Family

end
