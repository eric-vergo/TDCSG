/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenPairOrbit

/-!
# Reflection of the Penrose comparators

Complex conjugation permutes the direction indices and reflects the internal
window shift. Both real one-sided limits are individually reflection invariant.
-/

public section

open Metric Set Complex Filter
open scoped ComplexConjugate goldenRatio Pointwise Topology

namespace TDCSG.Five.Label

private theorem conj_dir (j : Fin 5) : conj (dir j) = dir (-j) := by
  simpa using dir_mul_conj_dir j 0

private def reflected (a : Label) : Label := fun j ↦ a (-j)

private theorem reflected_weight (a : Label) : weight (reflected a) = weight a := by
  rw [weight_apply, weight_apply]
  exact Equiv.sum_comp (Equiv.neg (Fin 5)) a

private theorem reflected_proj (a : Label) : proj (reflected a) = conj (proj a) := by
  rw [proj_apply, proj_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun j ↦ ?_
  simp [reflected, conj_dir]

private theorem reflected_internal (a : Label) : internal (reflected a) = conj (internal a) := by
  change (∑ j, (a (-j) : ℂ) * dir j ^ 2) = conj (∑ j, (a j : ℂ) * dir j ^ 2)
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun j ↦ ?_
  simp [conj_dir]

private theorem conj_range_dir : conj '' range dir = range dir := by
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨-j, (conj_dir j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨dir (-j), mem_range_self _, by simp [conj_dir]⟩

private theorem conj_mem_hull {z : ℂ} (hz : z ∈ convexHull ℝ (range dir)) :
    conj z ∈ convexHull ℝ (range dir) := by
  have hm : conj '' convexHull ℝ (range dir) = convexHull ℝ (range dir) := by
    change conjCLE.toLinearEquiv.toLinearMap '' convexHull ℝ (range dir) = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (conj '' range dir) = _
    rw [conj_range_dir]
  rw [← hm]
  exact mem_image_of_mem _ hz

private theorem conj_mem_scaled_hull {c z : ℂ} (hc : conj c = c)
    (hz : z ∈ c • convexHull ℝ (range dir)) : conj z ∈ c • convexHull ℝ (range dir) := by
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
  exact Set.mem_smul_set.mpr ⟨conj w, conj_mem_hull hw, by simp [smul_eq_mul, hc]⟩

private theorem conj_mem_window {z u : ℂ} (hz : z ∈ penroseWindow u) :
    conj z ∈ penroseWindow (conj u) := by
  obtain ⟨a, rfl, h⟩ := hz
  refine ⟨reflected a, reflected_proj a, ?_⟩
  rw [reflected_weight, reflected_internal, ← map_add]
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1, conj_mem_hull h.2⟩
  · exact Or.inr (Or.inl ⟨h.1, conj_mem_scaled_hull (by simp only [map_neg, conj_ofReal]) h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, conj_mem_scaled_hull (conj_ofReal φ) h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, conj_mem_scaled_hull (by simp) h.2⟩))

/-- Reflection acts by complex conjugation on the internal displacement. -/
theorem conj_image_penroseWindow (u : ℂ) : conj '' penroseWindow u = penroseWindow (conj u) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact conj_mem_window hx
  · intro hz
    refine ⟨conj z, ?_, by simp⟩
    simpa using conj_mem_window hz

/-- Reflection preserves the arithmetic nonsingularity condition. -/
theorem GenericShift.conj {u : ℂ} (hu : GenericShift u) : GenericShift (conj u) := by
  intro a i m n h
  apply hu (reflected a) (-i) m n
  rw [reflected_internal, ← conj_dir, starRingEnd_self_apply]
  have he : conj ((a.internal + conj u) * conj (dir i)) =
      (conj a.internal + u) * dir i := by simp
  rw [← he, conj_re]
  exact h

private theorem conj_mem_side {k : ℕ} {z : ℂ} (hz : z ∈ penroseSide k) :
    conj z ∈ penroseSide k := by
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, z ∈ penroseWindow ((-1 : ℂ) ^ k * ε) at hz
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, conj z ∈ penroseWindow ((-1 : ℂ) ^ k * ε)
  filter_upwards [hz] with ε hε
  have hreal : conj ((-1 : ℂ) ^ k * ε) = (-1 : ℂ) ^ k * ε := by
    simp only [map_mul, map_pow, map_neg, map_one, conj_ofReal]
  simpa only [hreal] using conj_mem_window hε

/-- Each signed real one-sided limit includes the reflection of every one of
its vertices, including vertices on window boundaries. -/
theorem conj_image_penroseSide (k : ℕ) : conj '' penroseSide k = penroseSide k := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact conj_mem_side hx
  · intro hz
    exact ⟨conj z, conj_mem_side hz, by simp⟩

end TDCSG.Five.Label

end
