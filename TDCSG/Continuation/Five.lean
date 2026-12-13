/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FiveEndpoint
import TDCSG.Supercritical.FiveCover
import TDCSG.CriticalRadius.MinimalStrict

/-!
# The eight strict exceptions at the fivefold endpoint

A core representative reaches the half-unit ball strictly unless it is the upper
corner. The corner and all its symmetric images have a single finite strict orbit.
-/

@[expose] public section

open Set Metric TDCSG.Supercritical TDCSG.Supercritical.Necklace
open TDCSG.CriticalRadius TDCSG.CriticalRadius.FoldedWalk
open scoped Real ComplexConjugate

namespace TDCSG.Continuation

local notation "S" => necklaceRadius 5
local notation "q₅" => necklacePoint 5

/-- The two pentagons through the common lens corners. -/
noncomputable def fiveNecklace : Set ℂ := necklaceLeft 5 ∪ Neg.neg '' necklaceLeft 5

private theorem inner_le_two : (Real.cos (π / (5 : ℕ)))⁻¹ ≤ 2 := by
  rw [necklace_inner_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem at_two : orbit 5 5 2 2 q₅ = fiveNecklace :=
  (necklace_orbit le_rfl inner_le_two two_lt_necklaceRadius_five).1

/-- The entire necklace remains inside the open union, including contacts with
the opposite boundary. -/
theorem fiveNecklace_subset_openUnion : fiveNecklace ⊆ openUnion S := by
  have h := inner_le_two.trans_lt two_lt_necklaceRadius_five
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact .inl (mem_ball.mpr ((necklaceLeft_dist le_rfl hx).trans_lt h))
  · right
    rw [mem_ball, rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
    exact (necklaceLeft_dist le_rfl hy).trans_lt h

theorem fiveNecklace_ncard : fiveNecklace.ncard = 8 := by
  rw [← at_two]
  exact (necklace_orbit le_rfl inner_le_two two_lt_necklaceRadius_five).2.1

theorem fiveNecklace_finite : fiveNecklace.Finite := by
  rw [← at_two]
  exact (necklace_orbit le_rfl inner_le_two two_lt_necklaceRadius_five).2.2

/-- The strict orbit of the upper corner is exactly the necklace. -/
theorem five_strictOrbit_corner : strictOrbit 5 S q₅ = fiveNecklace := by
  apply Subset.antisymm
  · rintro x ⟨r, hr, hx⟩
    have h := necklace_orbit (n := 5) le_rfl (inner_le_two.trans (le_max_right r 2))
      (max_lt hr two_lt_necklaceRadius_five)
    exact h.1.subset (orbit_mono 5 5 (le_max_left _ _) (le_max_left _ _) q₅ hx)
  · rw [← at_two]
    exact fun _ hx ↦ ⟨2, two_lt_necklaceRadius_five, hx⟩

theorem five_strictOrbit_necklace {p : ℂ} (hp : p ∈ fiveNecklace) :
    strictOrbit 5 S p = fiveNecklace := by
  rw [← five_strictOrbit_corner] at hp ⊢
  exact strictOrbit_eq_of_mem hp

private theorem of_symm_corner {p : ℂ} (hp : q₅ ∈ symmetrizedOrbit 5 2 p) :
    p ∈ fiveNecklace := by
  obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp hp
  have hneg : -q₅ ∈ orbit 5 5 2 2 q₅ := at_two.symm.subset
    (.inl (necklacePoint_neg_mem_left le_rfl))
  have hc : conj q₅ = -q₅ := by
    rw [necklacePoint, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← at_two]
  have hx' : x ∈ orbit 5 5 2 2 q₅ := by
    rw [orbit_eq_of_mem h]
    exact mem_orbit_self _ _ _ _ _
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hx'
  · simpa [orbit_eq_of_mem hneg] using neg_mem_orbit (by decide) hx'
  · simpa [hc, orbit_eq_of_mem hneg] using conj_mem_orbit (by decide) hx'
  · simpa [hc] using conj_mem_orbit (by decide) (neg_mem_orbit (by decide) hx')

/-- Every other open seed reaches the half-unit ball by strictly interior turns. -/
theorem five_strict_reach {p : ℂ} (hp : p ∈ openUnion S) (hne : p ∉ fiveNecklace) :
    ∃ z ∈ strictOrbit 5 S p, ‖z‖ ≤ 1 / 2 := by
  obtain ⟨t, ht, x, hx, hx'⟩ := orbit_meets_openUnion (m := 5) (n := 5)
    (by decide) (by decide) (by decide) hp
  have hxS : x ∈ strictOrbit 5 S p := ⟨_, ht, hx⟩
  obtain ⟨y, hy, hy'⟩ := exists_five_triangle_two (openUnion_subset_closedUnion 2 hx')
  obtain ⟨r, hr, he, h⟩ := five_cover_radius hy
  have hlt : r < S := hr.lt_of_ne fun eq ↦ by
    rw [he eq] at hy'
    apply hne
    rw [← five_strictOrbit_necklace (of_symm_corner hy')]
    exact mem_strictOrbit_comm.mp hxS
  obtain ⟨z, hz, hz'⟩ := h
  have hreach := reach_of_symmetrizedOrbit (b := 1 / 2) (by decide) (le_max_left 2 r)
    hy' ⟨z, orbit_mono 5 5 (le_max_right _ _) (le_max_right _ _) y hz, hz'⟩
  obtain ⟨w, hw, hw'⟩ := hreach
  rw [← strictOrbit_eq_of_mem hxS]
  exact ⟨w, ⟨_, max_lt two_lt_necklaceRadius_five hlt, hw⟩, hw'⟩

/-- A generic point in the central ball has the same strict and full orbits.
Its whole strict orbit stays in the original seed's strict orbit closure. -/
theorem five_strict_core {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) :
    closedUnion S ⊆ closure (strictOrbit 5 S p) := by
  obtain ⟨x, hx, he⟩ := (dense_strict_eq 5 (by decide) S).inter_open_nonempty
    (ball (0 : ℂ) (1 / 2)) isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩
  have hmem := five_core_strict_density hp (ball_subset_closedBall hx)
  have hx' : x ∈ closedUnion S := by
    left
    rw [leftDisk, mem_closedBall, leftCenter, dist_eq_norm, sub_neg_eq_add]
    rw [mem_ball, dist_zero_right] at hx
    linarith [norm_add_le x 1, norm_one (α := ℂ), two_lt_necklaceRadius_five]
  apply (allDense_necklaceRadius_five.2 x hx').trans
  change strictOrbit 5 S x = orbit 5 5 S S x at he
  rw [← he]
  exact closure_minimal (strictOrbit_subset_of_mem_closure (by decide)
    (fun _ h ↦ (strictOrbit_eq_of_mem h).subset) hmem) isClosed_closure

private theorem finite_not_dense {p : ℂ} (hf : (strictOrbit 5 S p).Finite) :
    closure (strictOrbit 5 S p) ≠ closedUnion S := by
  intro h
  apply not_closedUnion_subset_orbit (by linarith [two_lt_necklaceRadius_five] : 0 < S) 5 5 p
  exact h.ge.trans (hf.isClosed.closure_subset.trans (strictOrbit_subset_orbit _ _ _))

/-- Exactly the eight necklace vertices fail strict density among open seeds. -/
theorem five_exceptional_set :
    {p ∈ openUnion S | closure (strictOrbit 5 S p) ≠ closedUnion S} = fiveNecklace := by
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    by_contra he
    obtain ⟨z, hz, h⟩ := five_strict_reach hp he
    apply hn
    apply Subset.antisymm ((closure_mono (strictOrbit_subset_orbit _ _ _)).trans
      (closure_orbit_subset_closedUnion (openUnion_subset_closedUnion S hp)))
    rw [← strictOrbit_eq_of_mem hz]
    exact five_strict_core h
  · intro hp
    refine ⟨fiveNecklace_subset_openUnion hp, finite_not_dense ?_⟩
    rw [five_strictOrbit_necklace hp]
    exact fiveNecklace_finite

/-- With neither disk strictly available, the strict orbit is a singleton. -/
theorem strictOrbit_outside_openUnion {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (hp : p ∉ openUnion r) : strictOrbit n r p = {p} := by
  refine Subset.antisymm (strictOrbit_subset_of_rotation hn ?_ (mem_singleton _))
    (singleton_subset_iff.mpr (mem_strictOrbit_self _ _ _))
  rintro _ rfl _ (rfl | rfl) h
  · exact (hp (.inl h)).elim
  · exact (hp (.inr h)).elim

/-- Comparison on the closed union, including the outer rim and the two corners
where the boundary circles meet. -/
theorem five_closed_comparison {p : ℂ} (hp : p ∈ closedUnion S) :
    closure (orbit 5 5 S S p) = closedUnion S ∧
      (closure (strictOrbit 5 S p) ≠ closedUnion S ↔ p ∉ openUnion S ∨ p ∈ fiveNecklace) := by
  refine ⟨(denseOrbit_iff_closure_eq hp).mp (allDense_necklaceRadius_five.2 p hp), ?_⟩
  by_cases h : p ∈ openUnion S
  · rw [← five_exceptional_set]
    simp [h]
  · have hf : (strictOrbit 5 S p).Finite := by
      rw [strictOrbit_outside_openUnion (by decide) h]
      exact finite_singleton _
    exact iff_of_true (finite_not_dense hf) (.inl h)

end TDCSG.Continuation
