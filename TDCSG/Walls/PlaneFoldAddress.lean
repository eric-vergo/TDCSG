/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarCodeCloud
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TDCSG.Walls.RhombRadius
import TDCSG.Walls.PenrosePeriods
import TDCSG.Walls.PortalPenrosePatch

/-!
# A Borel nearest Penrose vertex

A fixed enumeration resolves ties between nearest vertices. The selection
fixes every vertex, and the residual has norm at most the covering radius.
-/

@[expose] public section

open Set Metric
open scoped goldenRatio

namespace TDCSG.Five.Label

theorem countable_penroseSide (k : ℕ) : (penroseSide k).Countable := by
  refine (countable_range proj).mono ?_
  intro x hx
  obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hx
  exact ⟨a, rfl⟩

private theorem exists_nearest_vertex (k : ℕ) (x : ℂ) :
    ∃ p ∈ penroseSide k, ∀ y ∈ penroseSide k, ‖x - p‖ ≤ ‖x - y‖ := by
  obtain ⟨p, hp, hpx⟩ := penroseSide_cover k x
  have hp' : p ∈ closedBall x (φ - 1) := by
    rwa [mem_closedBall, dist_comm, dist_eq_norm]
  obtain ⟨q, ⟨hq, hqx⟩, hm⟩ := Set.exists_min_image _ (fun z ↦ ‖x - z‖)
    (finite_penrose_patch k x (φ - 1)) ⟨p, hp, hp'⟩
  refine ⟨q, hq, fun y hy ↦ ?_⟩
  by_cases h : y ∈ closedBall x (φ - 1)
  · exact hm y ⟨hy, h⟩
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hqx h
  exact hqx.trans (le_of_not_ge h)

/-- Choose the first minimizer in a fixed enumeration. Each test is a
countable intersection of closed comparisons of distances. -/
theorem exists_nearest_address (k : ℕ) :
    ∃ p : ℂ → ℂ, Measurable p ∧ ∀ x, p x ∈ penroseSide k ∧
      ∀ y ∈ penroseSide k, ‖x - p x‖ ≤ ‖x - y‖ := by
  classical
  obtain ⟨v, he⟩ := (countable_penroseSide k).exists_eq_range (penroseSide_infinite k).nonempty
  let P (x : ℂ) (i : ℕ) := ∀ j, ‖x - v i‖ ≤ ‖x - v j‖
  have hex (x : ℂ) : ∃ i, P x i := by
    obtain ⟨p, hp, hm⟩ := exists_nearest_vertex k x
    rw [he] at hp hm
    obtain ⟨i, rfl⟩ := hp
    exact ⟨i, fun j ↦ hm _ ⟨j, rfl⟩⟩
  have hs (i : ℕ) : MeasurableSet {x | P x i} := by
    simp only [P, ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (measurable_id.sub measurable_const).norm (measurable_id.sub measurable_const).norm
  refine ⟨fun x ↦ v (Nat.find (hex x)),
    (measurable_of_countable v).comp (measurable_find hex hs), fun x ↦ ?_⟩
  rw [he]
  refine ⟨mem_range_self _, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact Nat.find_spec (hex x) j

/-- A nearest vertex of the chosen Penrose side, with ties broken measurably. -/
noncomputable def planeAddress (k : ℕ) : ℂ → ℂ := (exists_nearest_address k).choose

theorem measurable_planeAddress (k : ℕ) : Measurable (planeAddress k) :=
  (exists_nearest_address k).choose_spec.1

theorem planeAddress_mem (k : ℕ) (x : ℂ) : planeAddress k x ∈ penroseSide k :=
  ((exists_nearest_address k).choose_spec.2 x).1

theorem planeAddress_nearest (k : ℕ) (x : ℂ) {p : ℂ} (hp : p ∈ penroseSide k) :
    ‖x - planeAddress k x‖ ≤ ‖x - p‖ :=
  ((exists_nearest_address k).choose_spec.2 x).2 p hp

theorem planeAddress_eq_self {k : ℕ} {p : ℂ} (hp : p ∈ penroseSide k) :
    planeAddress k p = p := by
  symm
  simpa [sub_eq_zero] using planeAddress_nearest k p hp

/-- The displacement from the selected vertex to the original point. -/
noncomputable def planeResidual (k : ℕ) (x : ℂ) : ℂ := x - planeAddress k x

theorem measurable_planeResidual (k : ℕ) : Measurable (planeResidual k) :=
  measurable_id.sub (measurable_planeAddress k)

theorem norm_planeResidual_le (k : ℕ) (x : ℂ) : ‖planeResidual k x‖ ≤ φ - 1 := by
  obtain ⟨_, hp, hx⟩ := penroseSide_cover k x
  exact (planeAddress_nearest k x hp).trans hx

theorem planeResidual_eq_zero {k : ℕ} {p : ℂ} (hp : p ∈ penroseSide k) :
    planeResidual k p = 0 := by rw [planeResidual, planeAddress_eq_self hp, sub_self]

@[simp] theorem planeAddress_add_planeResidual (k : ℕ) (x : ℂ) :
    planeAddress k x + planeResidual k x = x := add_sub_cancel _ _

/-- Every sufficiently small displacement works simultaneously at every
vertex. Thus the selected charts include a whole family of translated
copies of the vertex set, even after ties have been resolved. -/
theorem exists_planeAddress_radius (k : ℕ) :
    ∃ δ > (0 : ℝ), ∀ p ∈ penroseSide k, ∀ u : ℂ, ‖u‖ < δ →
      planeAddress k (p + u) = p ∧ planeResidual k (p + u) = u := by
  obtain ⟨d, hd, hsep⟩ := (penroseSide_delone_meyer k).1.2
  refine ⟨d / 2, half_pos hd, fun p hp u hu ↦ ?_⟩
  have h : planeAddress k (p + u) = p := by
    by_contra hne
    have he := hsep _ (planeAddress_mem k (p + u)) _ hp hne
    have hx := planeAddress_nearest k (p + u) hp
    have ht := norm_sub_le_norm_sub_add_norm_sub (planeAddress k (p + u)) (p + u) p
    rw [norm_sub_rev _ (p + u), add_sub_cancel_left] at ht
    rw [add_sub_cancel_left] at hx
    linarith
  exact ⟨h, by rw [planeResidual, h, add_sub_cancel_left]⟩

end TDCSG.Five.Label
