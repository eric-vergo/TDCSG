/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridTiling
public import TDCSG.Walls.PentagridWalk
import all TDCSG.Walls.PentagridCorners

/-!
# The middle levels cover with radius one

In every generic crossing rhomb both intermediate corners have middle
weight. Their two closed unit disks cover the rhomb.
-/

@[expose] public section

open Complex Filter Topology Metric
open scoped ComplexConjugate

namespace TDCSG.Five.Label

/-- The part of a point set whose normalized labels have weight two or three. -/
def deepVertices (S : Set ℂ) : Set ℂ :=
  {z | z ∈ S ∧ ∃ a : Label, Deep a ∧ proj a = z}

/-- Membership in the deep part of a generic tiling admits an incident middle label. -/
theorem GenericShift.deepVertices_iff {u : ℂ} (hu : GenericShift u) (z : ℂ) :
    z ∈ deepVertices (penroseWindow u) ↔
      ∃ a : Label, Deep a ∧ proj a = z ∧ ∃ x, GridClosed u x a := by
  constructor
  · rintro ⟨hz, a, ha, rfl⟩
    rw [hu.penroseWindow_eq_pentagrid] at hz
    obtain ⟨b, he, x, hx⟩ := hz
    have hd := weight_congr he
    have hw := hu.gridClosed_weight hx.closed
    unfold Deep at ha
    exact ⟨b, by unfold Deep; omega, he, x, hx.closed⟩
  · rintro ⟨a, ha, rfl, x, hx⟩
    exact ⟨hu.proj_mem_penroseWindow hx, a, ha, rfl⟩

private theorem rhomb_coeffs {z y : ℂ} {i j : Fin 5} (hy : y ∈ gridRhomb z i j) :
    ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
      y = z + a • dir i + b • dir j := by
  let S : Set ℂ := {w | ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
    w = z + a • dir i + b • dir j}
  have hc : Convex ℝ S := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨c, d, hc, hd, rfl⟩ s t hs ht hst
    refine ⟨_, _, convex_Icc (0 : ℝ) 1 ha hc hs ht hst, convex_Icc (0 : ℝ) 1 hb hd hs ht hst, ?_⟩
    simp only [smul_eq_mul, add_smul, smul_add, mul_smul]
    have he : s • z + t • z = z := by rw [← add_smul, hst, one_smul]
    nth_rewrite 3 [← he]
    abel
  apply convexHull_min _ hc hy
  rintro _ (rfl | rfl | rfl | rfl)
  · exact ⟨0, 0, by simp, by simp, by simp⟩
  · exact ⟨1, 0, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩
  · exact ⟨1, 1, by simp, by simp, by simp⟩

private theorem rhomb_distance (z : ℂ) (i j : Fin 5) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : b ≤ a) :
    ‖z + a • dir i + b • dir j - (z + dir i)‖ ≤ 1 := by
  rw [show z + a • dir i + b • dir j - (z + dir i) =
    (a - 1) • dir i + b • dir j by rw [sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_dir, norm_dir, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr ha.2), abs_of_nonneg hb.1]
  linarith

theorem gridRhomb_covered {z y : ℂ} {i j : Fin 5} (hy : y ∈ gridRhomb z i j) :
    ‖y - (z + dir i)‖ ≤ 1 ∨ ‖y - (z + dir j)‖ ≤ 1 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := rhomb_coeffs hy
  rcases le_total b a with h | h
  · exact Or.inl (rhomb_distance z i j ha hb h)
  · rw [add_right_comm z]
    exact Or.inr (rhomb_distance z j i hb ha h)

theorem GenericShift.deep_cover {u : ℂ} (hu : GenericShift u) (y : ℂ) :
    ∃ z ∈ deepVertices (penroseWindow u), ‖y - z‖ ≤ 1 := by
  obtain ⟨x, hx, hy⟩ := exists_gridCrossing_dualCell u y
  obtain ⟨a, i, j, -, ha, he, hs⟩ := hx.exists_gridRhomb hu
  rw [he] at hy
  have hi : proj a + dir i ∈ penroseWindow u := hs (by simp [rhombVertices])
  have hj : proj a + dir j ∈ penroseWindow u := hs (by simp [rhombVertices])
  have hk : proj a + dir i + dir j ∈ penroseWindow u := hs (by simp [rhombVertices])
  have hw : weight a = 1 ∨ weight a = 2 := by
    rw [hu.penroseWindow_eq_pentagrid] at hi hk
    obtain ⟨b, hb, xb, hb'⟩ := hi
    obtain ⟨c, hc, xc, hc'⟩ := hk
    have hb'' := hu.edge_lift (hu.exists_gridCell_of_closed ha).choose_spec hb' hb
    rw [← hb] at hc
    have hc'' := hu.edge_lift hb' hc' hc
    have h₁ := hu.gridClosed_weight ha
    have h₂ := hu.gridClosed_weight hc'.closed
    rw [hc'', hb'', map_add, map_add, weight_basis, weight_basis] at h₂
    omega
  have hd (l : Fin 5) : Deep (a + basis l) := by
    unfold Deep; rw [map_add, weight_basis]; omega
  rcases gridRhomb_covered hy with h | h
  · exact ⟨_, ⟨hi, _, hd i, by rw [map_add, proj_basis]⟩, h⟩
  · exact ⟨_, ⟨hj, _, hd j, by rw [map_add, proj_basis]⟩, h⟩

theorem deep_cover (k : ℕ) (y : ℂ) : ∃ z ∈ deepVertices (penroseSide k), ‖y - z‖ ≤ 1 := by
  obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k (‖y‖ + 1)
  obtain ⟨z, ⟨hz, hd⟩, h⟩ := hu.deep_cover y
  have hr : z ∈ closedBall (0 : ℂ) (‖y‖ + 1) := by
    rw [mem_closedBall, dist_zero_right]
    rw [norm_sub_rev] at h
    linarith [norm_le_norm_sub_add z y]
  exact ⟨z, ⟨((Set.ext_iff.mp he z).mpr ⟨hz, hr⟩).1, hd⟩, h⟩

end TDCSG.Five.Label

end
