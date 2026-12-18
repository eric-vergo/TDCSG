/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WallPrice

/-! # A compact wall for all radii up to a prescribed bound -/

@[expose] public noncomputable section

open Set Metric MeasureTheory

namespace TDCSG.ThinWall.WallPrice

/-- Truncating a wall leaves the component unchanged if the starting point
belongs to one of the two disks. -/
theorem component_truncate {n : ℕ} {r R : ℝ} {a : ℂ} (ha : a ∈ diskUnion r r)
    (hr : r ≤ R) (D : Set ℂ) :
    component n r (D ∩ closedBall 0 (R + 1)) a = component n r D a := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, fun u hu he ↦ hw u hu ⟨he, ?_⟩, rfl⟩
    obtain ⟨g, hg, h⟩ := applyWord_mem_orbit u (mem_orbit_self n n r r a)
    rw [← h, mem_closedBall_zero_iff]
    have hb := norm_le_of_mem_diskUnion (apply_mem_diskUnion hg ha)
    rw [max_self] at hb
    linarith
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, fun u hu he ↦ hw u hu he.1, rfl⟩

/-- Outside the two disks a path can add at most its anchor to the set of
endpoints surviving the original wall. -/
theorem finite_truncate {n : ℕ} {a : ℂ} {D : Set ℂ}
    (h : (⋃ r : ℝ, component n r D a).Finite) (R : ℝ) :
    (⋃ r ≤ R, component n r (D ∩ closedBall 0 (R + 1)) a).Finite := by
  apply (h.insert a).subset
  intro y hy
  obtain ⟨r, hr, hy⟩ := mem_iUnion₂.mp hy
  by_cases ha : a ∈ diskUnion r r
  · rw [component_truncate ha hr] at hy
    exact mem_insert_of_mem a (mem_iUnion.mpr ⟨r, hy⟩)
  · obtain ⟨g, hg, rfl⟩ := (component_subset hy).1
    exact Or.inl (apply_eq_of_notMem_diskUnion hg ha)

/-- One compact wall suffices up to radius `R`, including for anchors
originally reached at radii above `R`. -/
theorem exists_compact_wall {S F : Set ℂ} (hS : S.Countable) (hF : F.Finite)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ D : Set ℂ, IsCompact D ∧ IsNowhereDense D ∧ Disjoint D F ∧
      (∀ x ∈ S, ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s x, (⋃ r ≤ R, component 5 r D a).Finite) ∧
      μH[1] D ≤ ENNReal.ofReal (1800 * (R + 1) ^ 2) := by
  obtain ⟨D, hc, hn, hd, hf, hl⟩ := exists_common_wall hS hF
  exact ⟨D ∩ closedBall 0 (R + 1), (isCompact_closedBall ..).inter_left hc,
    hn.mono inter_subset_left, hd.mono_left inter_subset_left,
    fun x hx s a ha ↦ finite_truncate (hf x hx s a ha) R, hl R hR⟩

end TDCSG.ThinWall.WallPrice
