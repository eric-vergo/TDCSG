/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PlaneFoldChart
public import TDCSG.Walls.PortalPenrose
public import TDCSG.Walls.TransversalArea
import TDCSG.Walls.LocalHaarFive
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Folding the plane into the two disks

Select a nearest vertex, then use the vertex and residual as chart coordinates.
The resulting map is a Borel embedding with null image. The orbit of the
encoded point recovers exactly the residual. All vertices have residual zero,
so the edge law on the selected image includes the whole Penrose graph.
-/

@[expose] public section

open Set MeasureTheory TDCSG.CriticalRadius TDCSG.Supercritical
open scoped goldenRatio

namespace TDCSG.Five.Label

/-- Fold a point using the distinguished nearest-vertex chart. -/
noncomputable def planeFold (k n : ℕ) (η : ℂ → ℂ) (x : ℂ) : ℂ :=
  planeChart n η (planeAddress k x) (planeResidual k x)

variable {s ρ r : ℝ} {n k : ℕ} {η : ℂ → ℂ} {p : ℂ}

theorem planeFold_of_mem (hp : p ∈ penroseSide k) :
    planeFold k n η p = planeChart n η p 0 := by
  rw [planeFold, planeAddress_eq_self hp, planeResidual_eq_zero hp]

namespace PlaneChartData

/-- Distinct vertices give disjoint translates of the same measurable set
in a bounded region. Both the seed range and the whole chart are null. -/
theorem volume_range (h : PlaneChartData s ρ n η) (k : ℕ) :
    volume (range η) = 0 ∧
      volume (range fun t : penroseSide k × ℂ ↦ planeChart n η t.1 t.2) = 0 := by
  let := (countable_penroseSide k).to_subtype
  let := (penroseSide_infinite k).to_subtype
  let b (p : penroseSide k) := starCloud n p - -Cyc.embed pointE
  have he : (fun t : penroseSide k × ℂ ↦ planeChart n η t.1 t.2) =
      (fun t : penroseSide k × ℂ ↦ b t.1 + η t.2) := by
    funext t
    unfold planeChart b
    abel
  have hi := h.injective k
  rw [he] at hi ⊢
  refine volume_range_add_eq_zero_of_bounded h.embedding hi ?_
  rw [← he]
  apply (isCompact_closedUnion s).isBounded.subset
  rintro _ ⟨t, rfl⟩
  exact h.mem_closedUnion le_rfl t.1.2 _

/-- Among all representations of a point as a vertex plus a displacement,
exactly the selected one maps to the value of the fold. -/
theorem fold_eq_chart_iff (h : PlaneChartData s ρ n η) (hp : p ∈ penroseSide k) (x u : ℂ) :
    planeFold k n η x = planeChart n η p u ↔ planeAddress k x = p ∧ planeResidual k x = u := by
  constructor
  · intro he
    have ht := h.injective k (a₁ := (⟨_, planeAddress_mem k x⟩, planeResidual k x))
      (a₂ := (⟨p, hp⟩, u)) he
    exact ⟨congrArg (fun t ↦ t.1.val) ht, congrArg Prod.snd ht⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The selected map is Borel and its inverse on its image is Borel. -/
theorem fold_embedding (h : PlaneChartData s ρ n η) (k : ℕ) :
    MeasurableEmbedding (planeFold k n η) := by
  have hm : Measurable (fun x ↦ (⟨_, planeAddress_mem k x⟩, planeResidual k x) :
      ℂ → penroseSide k × ℂ) :=
    (measurable_planeAddress k).subtype_mk.prodMk (measurable_planeResidual k)
  refine Measurable.measurableEmbedding ((h.measurableEmbedding k).measurable.comp hm) ?_
  intro x y he
  obtain ⟨hp, hu⟩ := (h.fold_eq_chart_iff (planeAddress_mem k y) x (planeResidual k y)).mp he
  simpa only [planeAddress_add_planeResidual] using congrArg₂ (· + ·) hp hu

/-- The selected image is contained in the two disks. -/
theorem fold_subset (h : PlaneChartData s ρ n η) (hs : s ≤ r) (k : ℕ) :
    range (planeFold k n η) ⊆ closedUnion r := by
  rintro _ ⟨x, rfl⟩
  exact h.mem_closedUnion hs (planeAddress_mem k x) _

theorem volume_range_fold (h : PlaneChartData s ρ n η) (k : ℕ) :
    volume (range (planeFold k n η)) = 0 := by
  refine measure_mono_null ?_ (h.volume_range k).2
  rintro _ ⟨x, rfl⟩
  exact ⟨(⟨_, planeAddress_mem k x⟩, planeResidual k x), rfl⟩

/-- The selected image contains no nonempty open set. -/
theorem interior_range_fold (h : PlaneChartData s ρ n η) (k : ℕ) :
    interior (range (planeFold k n η)) = ∅ :=
  (isOpen_interior.measure_eq_zero_iff volume).mp
    (measure_mono_null interior_subset (h.volume_range_fold k))

/-- Disk orbits on the selected image classify the original residuals. -/
theorem fold_mem_orbit_iff (h : PlaneChartData s ρ n η) (hs : s ≤ r) (k : ℕ) (x y : ℂ) :
    planeFold k n η y ∈ orbit 5 5 r r (planeFold k n η x) ↔
      planeResidual k x = planeResidual k y :=
  h.mem_orbit_iff hs (planeAddress_mem k x) (planeAddress_mem k y) _ _

/-- A selected pair with equal residuals keeps the physical distance
of its addresses. Thus the chart estimates hold in the original plane. -/
theorem fold_metric_bounds (h : PlaneChartData s ρ n η) :
    ∃ B : ℕ, ∀ k x y, planeResidual k x = planeResidual k y → ∀ r ≥ s, ∃ m : ℕ,
      IsLeast (diskWordLengths r (planeFold k n η x) (planeFold k n η y)) m ∧
        2 * φ ^ n * ‖x - y‖ ≤ m ∧ m ≤ B * ⌈‖x - y‖⌉₊ := by
  obtain ⟨B, hB⟩ := h.metric_bounds
  refine ⟨B, fun k x y he r hr ↦ ?_⟩
  have hd : x - y = planeAddress k x - planeAddress k y := by
    unfold planeResidual at he
    linear_combination he
  rw [planeFold, planeFold, he, hd]
  exact hB k _ (planeAddress_mem k x) _ (planeAddress_mem k y) _ r hr

/-- A single word works on every selected pair at a given directed step
with equal residuals. In particular this includes every actual vertex edge. -/
theorem fold_edge (h : PlaneChartData s ρ n η) (d : ℂ)
    (hd : ∃ i, d = dir i ∨ d = -dir i) :
    ∃ w, ∀ k x, planeResidual k x = planeResidual k (x + d) → ∀ r ≥ s,
      applyWord 5 r w (planeFold k n η x) = planeFold k n η (x + d) := by
  obtain ⟨w, hw⟩ := h.edge d hd
  refine ⟨w, fun k x he r hr ↦ ?_⟩
  have ha : planeAddress k (x + d) = planeAddress k x + d := by
    unfold planeResidual at he
    linear_combination he
  rw [planeFold, planeFold, ha, ← he]
  exact (hw k _ (planeAddress_mem k x) _ r hr).2

/-- A disk of common displacements gives entire translated copies of the
graph inside the selected image, all with the same edge budget. -/
theorem fold_penroseBound_shift (h : PlaneChartData s ρ n η) (hs : s ≤ r) :
    ∃ B, ∀ k, ∃ δ > (0 : ℝ), ∀ u : ℂ, ‖u‖ < δ →
      PenroseBound k r B (fun p ↦ planeFold k n η (p + u)) := by
  obtain ⟨B, hB⟩ := h.upper
  refine ⟨B, fun k ↦ ?_⟩
  obtain ⟨δ, hδ, hsel⟩ := exists_planeAddress_radius k
  refine ⟨δ, hδ, fun u hu p q e ↦ ?_⟩
  obtain ⟨w, hw, he⟩ := hB k p e.1 q e.2.1
  have hd : ‖p - q‖ = 1 := by
    obtain ⟨i, rfl | rfl⟩ := e.2.2
    · rw [norm_sub_rev, add_sub_cancel_left, norm_dir]
    · rw [add_sub_cancel_left, norm_dir]
  refine ⟨w, by simpa [hd] using hw, ?_⟩
  change applyWord 5 r w (planeFold k n η (p + u)) = planeFold k n η (q + u)
  rw [(h.fold_eq_chart_iff e.1 _ _).mpr (hsel _ e.1 u hu),
    (h.fold_eq_chart_iff e.2.1 _ _).mpr (hsel _ e.2.1 u hu)]
  exact he u r hs

/-- The vertex restriction has one finite edge budget for all sides. -/
theorem fold_penroseBound (h : PlaneChartData s ρ n η) (hs : s ≤ r) :
    ∃ B, ∀ k, PenroseBound k r B (planeFold k n η) := by
  obtain ⟨B, hB⟩ := h.fold_penroseBound_shift hs
  refine ⟨B, fun k ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := hB k
  simpa using h 0 (by simpa using hδ)

end PlaneChartData

/-- The exact threshold for a Borel plane embedding with null image, with
orbits classified by nearest-vertex residuals and bounded vertex edge words. -/
theorem planeFold_iff (k : ℕ) (r : ℝ) :
    (∃ F : ℂ → ℂ, MeasurableEmbedding F ∧ range F ⊆ closedUnion r ∧
      volume (range F) = 0 ∧
      (∀ x y, F y ∈ orbit 5 5 r r (F x) ↔ planeResidual k x = planeResidual k y) ∧
      ∃ B, PenroseBound k r B F) ↔ criticalRadius 5 < r := by
  constructor
  · rintro ⟨F, hF, -, -, -, hB⟩
    exact (penrose_embedding_iff k r).mp ⟨F, hF.injective.injOn, hB⟩
  · intro hr
    obtain ⟨s, hs, ρ, -, η, hw⟩ := eventually_planeChartData hr
    obtain ⟨n, h⟩ := hw.exists
    obtain ⟨B, hB⟩ := h.fold_penroseBound hs.le
    exact ⟨planeFold k n η, h.fold_embedding k, h.fold_subset hs.le k, h.volume_range_fold k,
      h.fold_mem_orbit_iff hs.le k, B, hB k⟩

end TDCSG.Five.Label
