/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.DiskUnion
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Countability and half-turn obstructions

Every orbit misses points in the open union. A half-turn gives a stronger obstruction:
two opposite points near the ends of the vertical diameter avoid the other disk.
-/

@[expose] public section

open Metric Set Complex
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {p : ℂ} {D : Set ℂ}

theorem openUnion_subset_closedUnion (r : ℝ) : openUnion r ⊆ closedUnion r :=
  union_subset_union ball_subset_closedBall ball_subset_closedBall

theorem overlap_subset_closedUnion (r : ℝ) : overlap r ⊆ closedUnion r :=
  inter_subset_left.trans subset_union_left

theorem openUnion_nonempty (hr : 0 < r) : (openUnion r).Nonempty :=
  ⟨leftCenter, Or.inl (mem_ball_self hr)⟩

theorem isClosed_closedUnion (r : ℝ) : IsClosed (closedUnion r) :=
  isClosed_closedBall.union isClosed_closedBall

theorem closure_openUnion (hr : 0 < r) : closure (openUnion r) = closedUnion r := by
  rw [openUnion, closure_union, closure_ball _ hr.ne', closure_ball _ hr.ne']
  rfl

/-- Approximating the points of the open disks suffices, even at a tangent contact. -/
theorem denseOrbit_iff_openUnion_subset (hr : 0 < r) :
    DenseOrbit m n r p ↔ openUnion r ⊆ closure (orbit m n r r p) := by
  refine ⟨fun h ↦ (openUnion_subset_closedUnion r).trans h, fun h ↦ ?_⟩
  rw [DenseOrbit, ← closure_openUnion hr]
  exact closure_minimal h isClosed_closure

theorem closure_orbit_subset_closedUnion (hp : p ∈ closedUnion r) :
    closure (orbit m n r r p) ⊆ closedUnion r := by
  apply closure_minimal _ (isClosed_closedUnion r)
  rintro _ ⟨g, hg, rfl⟩
  exact apply_mem_diskUnion hg hp

theorem denseOrbit_iff_closure_eq (hp : p ∈ closedUnion r) :
    DenseOrbit m n r p ↔ closure (orbit m n r r p) = closedUnion r :=
  ⟨fun h ↦ Subset.antisymm (closure_orbit_subset_closedUnion hp) h, fun h ↦ h.ge⟩

/-- Encode a group element by a finite list of generators with signs. -/
theorem orbit_countable (m n : ℕ) (s t : ℝ) (p : ℂ) : (orbit m n s t p).Countable := by
  let S : Set (Equiv.Perm ℂ) := {permA m s, permB n t}
  have hS : S.Finite := (finite_singleton _).insert _
  let := hS.countable.to_subtype
  let letter : S × Bool → Equiv.Perm ℂ := fun a ↦ if a.2 then a.1.val else a.1.val⁻¹
  refine (countable_range (fun l : List (S × Bool) ↦ (l.map letter).prod p)).mono ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨(⟨x, hx⟩, true) :: l, congrArg x hl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨(⟨x, hx⟩, false) :: l, congrArg (⇑x⁻¹) hl⟩

/-- No single orbit visits the entire open union, even with an arbitrary initial seed. -/
theorem not_openUnion_subset_orbit (hr : 0 < r) (m n : ℕ) (p : ℂ) :
    ¬ openUnion r ⊆ orbit m n r r p := by
  obtain ⟨q, hq, hmiss⟩ := ((orbit_countable m n r r p).dense_compl ℝ).inter_open_nonempty
    _ (isOpen_ball.union isOpen_ball) (openUnion_nonempty hr)
  exact fun h ↦ hmiss (h hq)

theorem not_closedUnion_subset_orbit (hr : 0 < r) (m n : ℕ) (p : ℂ) :
    ¬ closedUnion r ⊆ orbit m n r r p :=
  fun h ↦ not_openUnion_subset_orbit hr m n p ((openUnion_subset_closedUnion r).trans h)

theorem DenseOrbit.infinite (hr : 0 < r) (h : DenseOrbit m n r p) :
    (orbit m n r r p).Infinite := by
  intro hf
  exact not_closedUnion_subset_orbit hr m n p (h.trans hf.isClosed.closure_subset)

theorem HasDense.hasInfinite (hr : 0 < r) (h : HasDense m n r D) : HasInfinite m n r D := by
  obtain ⟨p, hp, hd⟩ := h
  exact ⟨p, hp, hd.infinite hr⟩

theorem AllDense.allInfinite (hr : 0 < r) (h : AllDense m n r D) : AllInfinite m n r D :=
  ⟨h.1, fun _ hp ↦ (h.2 _ hp).infinite hr⟩

private theorem vertical_dist_sq (c d t : ℝ) :
    dist ((c : ℂ) + t * I) (d : ℂ) ^ 2 = (c - d) ^ 2 + t ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, normSq_apply]
  simp [pow_two]

private theorem vertical_halfTurn {c t : ℝ} (ht : |t| < r) :
    diskPerm 2 c r ((c : ℂ) + t * I) = (c : ℂ) + ↑(-t) * I := by
  have hp : (c : ℂ) + t * I ∈ closedBall (c : ℂ) r := by
    simpa [mem_closedBall, dist_eq_norm, norm_mul] using ht.le
  rw [diskPerm_apply, diskRotation_of_mem hp, rotation,
    show -(2 * π * I / (2 : ℕ)) = -(π * I) by push_cast; ring,
    exp_neg, exp_pi_mul_I]
  push_cast
  ring

/-- A pair on the vertical diameter lies inside one open disk and outside the other closed
disk. The half-turn interchanges the pair and the other generator fixes it pointwise. -/
private theorem halfTurn_pair (hr : 0 < r) (n : ℕ) {c d : ℝ} (h : c ≠ d) :
    ∃ p ∈ ball (c : ℂ) r, ∃ S : Set ℂ, S.Finite ∧ p ∈ S ∧
      diskPerm 2 c r ∈ preserving S ∧ diskPerm n d r ∈ preserving S := by
  obtain ⟨t, ht, htr⟩ := exists_between ((Real.sqrt_lt' hr).2
    (show r ^ 2 - (c - d) ^ 2 < r ^ 2 by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]))
  have ht₀ := (Real.sqrt_nonneg _).trans ht.le
  have ht' : |t| < r := by rwa [abs_of_nonneg ht₀]
  have hd : r ^ 2 < (c - d) ^ 2 + t ^ 2 := by
    linarith [(Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt ht)).1 ht]
  let p := (c : ℂ) + t * I
  let q := (c : ℂ) + ↑(-t) * I
  refine ⟨p, by simpa [p, mem_ball, dist_eq_norm, norm_mul] using ht',
    {p, q}, (finite_singleton _).insert _, by simp, ?_, ?_⟩
  · apply mem_preserving_of_mapsTo (by decide : 2 ≠ 0) (iterate_diskRotation_self (by decide) _ _)
    rintro z (rfl | rfl)
    · exact Or.inr (vertical_halfTurn ht')
    · exact Or.inl (by simpa [q, p] using
        vertical_halfTurn (c := c) (t := -t) (show |-t| < r by rwa [abs_neg]))
  · apply mem_preserving_of_eqOn (Subgroup.one_mem _)
    intro z hz
    rw [diskPerm_apply]
    apply diskRotation_of_notMem
    intro hmem
    have hle := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hmem) 2
    rcases hz with rfl | rfl
    · rw [vertical_dist_sq] at hle
      exact hd.not_ge hle
    · rw [vertical_dist_sq, neg_sq] at hle
      exact hd.not_ge hle

theorem exists_finite_orbit_left_halfTurn (hr : 0 < r) (n : ℕ) :
    ∃ p ∈ ball leftCenter r, (orbit 2 n r r p).Finite := by
  obtain ⟨p, hp, S, hS, hpS, hA, hB⟩ := halfTurn_pair hr n (by norm_num : (-1 : ℝ) ≠ 1)
  push_cast at hp hA hB
  exact ⟨p, hp, hS.subset (orbit_subset hpS hA hB)⟩

theorem exists_finite_orbit_right_halfTurn (hr : 0 < r) (m : ℕ) :
    ∃ p ∈ ball rightCenter r, (orbit m 2 r r p).Finite := by
  obtain ⟨p, hp, S, hS, hpS, hB, hA⟩ := halfTurn_pair hr m (by norm_num : (1 : ℝ) ≠ -1)
  push_cast at hp hA hB
  exact ⟨p, hp, hS.subset (orbit_subset hpS hA hB)⟩

theorem not_allInfinite_of_halfTurn (hr : 0 < r) (h : m = 2 ∨ n = 2)
    (hD : openUnion r ⊆ D) : ¬ AllInfinite m n r D := by
  intro hall
  rcases h with rfl | rfl
  · obtain ⟨p, hp, hf⟩ := exists_finite_orbit_left_halfTurn hr n
    exact hall.2 p (hD (Or.inl hp)) hf
  · obtain ⟨p, hp, hf⟩ := exists_finite_orbit_right_halfTurn hr m
    exact hall.2 p (hD (Or.inr hp)) hf

theorem not_allDense_of_halfTurn (hr : 0 < r) (h : m = 2 ∨ n = 2)
    (hD : openUnion r ⊆ D) : ¬ AllDense m n r D :=
  fun hd ↦ not_allInfinite_of_halfTurn hr h hD (hd.allInfinite hr)

theorem halfTurn_obstructions (hr : 0 < r) (h : m = 2 ∨ n = 2) :
    ¬ AllInfinite m n r (openUnion r) ∧ ¬ AllInfinite m n r (closedUnion r) ∧
    ¬ AllDense m n r (openUnion r) ∧ ¬ AllDense m n r (closedUnion r) :=
  ⟨not_allInfinite_of_halfTurn hr h Subset.rfl,
    not_allInfinite_of_halfTurn hr h (openUnion_subset_closedUnion r),
    not_allDense_of_halfTurn hr h Subset.rfl,
    not_allDense_of_halfTurn hr h (openUnion_subset_closedUnion r)⟩

end TDCSG.Supercritical
