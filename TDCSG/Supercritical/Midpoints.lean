/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module

/-!
# Subdivision into four midpoint triangles

A barycentric weight at least one half puts the point in the corresponding
corner triangle. Otherwise the three differences of pair sums and remaining
weights give nonnegative coordinates for the central triangle.
-/

public section

open Set

namespace TDCSG.Supercritical

private theorem mem_triangle {p x y z : ℂ} (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (he : a • x + b • y + c • z = p) :
    p ∈ convexHull ℝ ({x, y, z} : Set ℂ) := by
  have h := (convex_convexHull ℝ ({x, y, z} : Set ℂ)).sum_mem
    (t := Finset.univ) (w := ![a, b, c]) (z := ![x, y, z])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simpa [Fin.sum_univ_succ, add_assoc] using hs)
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  rw [← he]
  simpa [Fin.sum_univ_succ, ← add_assoc] using h

/-- Every point of a triangle belongs to at least one of its four midpoint triangles. -/
theorem mem_midpoint_triangle {p x y z : ℂ} (hp : p ∈ convexHull ℝ ({x, y, z} : Set ℂ)) :
    p ∈ convexHull ℝ ({x, midpoint ℝ x y, midpoint ℝ x z} : Set ℂ) ∨
    p ∈ convexHull ℝ ({midpoint ℝ x y, y, midpoint ℝ y z} : Set ℂ) ∨
    p ∈ convexHull ℝ ({midpoint ℝ x z, midpoint ℝ y z, z} : Set ℂ) ∨
    p ∈ convexHull ℝ ({midpoint ℝ x y, midpoint ℝ x z, midpoint ℝ y z} : Set ℂ) := by
  rw [convexHull_insert (insert_nonempty _ _), convexJoin_singleton_left, convexHull_pair] at hp
  obtain ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, a, d, ha, hd, had, rfl⟩ := mem_iUnion₂.mp hp
  let b := d * u
  let c := d * v
  have hb : 0 ≤ b := mul_nonneg hd hu
  have hc : 0 ≤ c := mul_nonneg hd hv
  have hs : a + b + c = 1 := by rw [add_assoc, ← mul_add, huv, mul_one, had]
  rw [smul_add, smul_smul, smul_smul, ← add_assoc]
  simp only [midpoint_eq_smul_add, invOf_eq_inv]
  by_cases hx : b + c ≤ a
  · exact .inl (mem_triangle (a - b - c) (2 * b) (2 * c) (by linarith) (by positivity)
      (by positivity) (by linarith) (by unfold b c; module))
  right
  by_cases hy : a + c ≤ b
  · exact .inl (mem_triangle (2 * a) (b - a - c) (2 * c) (by positivity) (by linarith)
      (by positivity) (by linarith) (by unfold b c; module))
  right
  by_cases hz : a + b ≤ c
  · exact .inl (mem_triangle (2 * a) (2 * b) (c - a - b) (by positivity) (by positivity)
      (by linarith) (by linarith) (by unfold b c; module))
  exact .inr (mem_triangle (a + b - c) (a + c - b) (b + c - a)
    (by linarith) (by linarith) (by linarith) (by linarith) (by unfold b c; module))

end TDCSG.Supercritical
