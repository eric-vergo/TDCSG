/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PlaneFoldAddress
public import TDCSG.Walls.StarCodeMetric
import TDCSG.Walls.FiniteErrors
import TDCSG.Walls.Transversal
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel charts indexed by a Penrose vertex and a displacement

A transversal near the critical seed separates different displacements
even for unrestricted affine words. For a fixed displacement the
deflated internal coordinates give a copy of the whole Penrose graph
in a single orbit. All directed edge words work at once for all displacements.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Supercritical
open scoped goldenRatio

namespace TDCSG.Five.Label

open Cyc

local notation "E" => embed pointE

/-- The cloud at the chosen translated seed. The first argument after
`η` is a vertex, and the second is an arbitrary displacement. -/
noncomputable def planeChart (n : ℕ) (η : ℂ → ℂ) (p u : ℂ) : ℂ :=
  starCloud n p + (η u - -E)

/-- A common test radius, a tolerance for the seed, and a separating
Borel family of nonresonant seeds within that tolerance. -/
structure PlaneChartData (s ρ : ℝ) (n : ℕ) (η : ℂ → ℂ) : Prop where
  words : StarCloudWords s ρ n
  embedding : MeasurableEmbedding η
  bound : ∀ u, ‖η u - -E‖ ≤ ρ
  separate : ∀ (u v : ℂ) (w : List Letter), globalWord 5 w (η u) = η v →
    u = v ∧ ∀ z, globalWord 5 w z = z

namespace PlaneChartData

variable {s ρ r : ℝ} {n k : ℕ} {η : ℂ → ℂ} {p q : ℂ}

/-- All vertices with the same displacement have the same seed orbit. -/
theorem orbit_eq (h : PlaneChartData s ρ n η) (hs : s ≤ r)
    (hp : p ∈ penroseSide k) (u : ℂ) :
    orbit 5 5 r r (planeChart n η p u) = orbit 5 5 r r (η u) := by
  apply orbit_eq_of_mem
  simpa only [planeChart, add_sub_cancel] using h.words.add_mem_orbit hs hp (h.bound u)

/-- A disk word between two seeds forces their displacements to agree. -/
theorem eq_of_mem_orbit (h : PlaneChartData s ρ n η) {u v : ℂ}
    (he : η v ∈ orbit 5 5 r r (η u)) : u = v := by
  obtain ⟨g, hg, hxy⟩ := he
  obtain ⟨w, hw⟩ := FiniteErrors.exists_wordPerm_eq (n := 5) (r := r) ⟨g, hg⟩
  obtain ⟨a, -, -, ha⟩ := exists_short_globalWord r w (η u)
  refine (h.separate _ _ a (ha.trans ?_)).1
  rw [← FiniteErrors.wordPerm_apply, hw]
  exact hxy

/-- Orbit membership recovers exactly the displacement coordinate. -/
theorem mem_orbit_iff (h : PlaneChartData s ρ n η) (hs : s ≤ r)
    (hp : p ∈ penroseSide k) (hq : q ∈ penroseSide k) (u v : ℂ) :
    planeChart n η q v ∈ orbit 5 5 r r (planeChart n η p u) ↔ u = v := by
  rw [h.orbit_eq hs hp]
  constructor
  · intro he
    apply h.eq_of_mem_orbit (r := r)
    rw [← orbit_eq_of_mem he, h.orbit_eq hs hq]
    exact mem_orbit_self ..
  · rintro rfl
    rw [← h.orbit_eq hs hq]
    exact mem_orbit_self ..

/-- The two chart coordinates can be recovered without choosing a representative. -/
theorem injective (h : PlaneChartData s ρ n η) (k : ℕ) :
    Function.Injective (fun t : penroseSide k × ℂ ↦ planeChart n η t.1 t.2) := by
  rintro ⟨⟨p, hp⟩, u⟩ ⟨⟨q, hq⟩, v⟩ he
  change planeChart n η p u = planeChart n η q v at he
  obtain rfl := (h.mem_orbit_iff le_rfl hp hq u v).mp (he ▸ mem_orbit_self ..)
  obtain rfl := starCloud_injOn n k hp hq (add_right_cancel he)
  rfl

/-- A measurable embedding of the entire product, including a Borel
inverse on its image. -/
theorem measurableEmbedding (h : PlaneChartData s ρ n η) (k : ℕ) :
    MeasurableEmbedding (fun t : penroseSide k × ℂ ↦ planeChart n η t.1 t.2) := by
  let := (countable_penroseSide k).to_subtype
  let := (countable_penroseSide k).measurableSet.standardBorel
  refine Measurable.measurableEmbedding ?_ (h.injective k)
  exact ((measurable_of_countable fun p : penroseSide k ↦ starCloud n p).comp measurable_fst).add
    ((h.embedding.measurable.comp measurable_snd).sub measurable_const)

/-- Every chart value lies in the two closed disks, since its orbit
contains an injective image of the infinite vertex set. -/
theorem mem_closedUnion (h : PlaneChartData s ρ n η) (hs : s ≤ r)
    (hp : p ∈ penroseSide k) (u : ℂ) :
    planeChart n η p u ∈ closedUnion r := by
  by_contra hnot
  apply (penroseSide_infinite k).nontrivial.not_subsingleton
  have he (q : ℂ) (hq : q ∈ penroseSide k) : q = p := by
    obtain ⟨g, hg, hg'⟩ := (h.mem_orbit_iff hs hp hq u u).mpr rfl
    have he' : planeChart n η q u = planeChart n η p u :=
      hg'.symm.trans (apply_eq_of_notMem_diskUnion hg hnot)
    exact starCloud_injOn n k hq hp (add_right_cancel he')
  exact fun _ ha _ hb ↦ (he _ ha).trans (he _ hb).symm

/-- One word for each directed edge works at every vertex on either side,
for every displacement and every radius above the test radius. -/
theorem edge (h : PlaneChartData s ρ n η) (d : ℂ)
    (hd : ∃ i, d = dir i ∨ d = -dir i) :
    ∃ w, ∀ k, ∀ p ∈ penroseSide k, ∀ u, ∀ r ≥ s,
      WordValid 5 r w (planeChart n η p u) (planeChart n η p u) ∧
        applyWord 5 r w (planeChart n η p u) = planeChart n η (p + d) u := by
  obtain ⟨w, hw⟩ := h.words.edge d hd
  exact ⟨w, fun k p hp u ↦ hw k p hp _ (h.bound u)⟩

/-- Every actual word pays at least the deflation scale times the physical
distance, regardless of the displacement or radius. -/
theorem lower (h : PlaneChartData s ρ n η)
    (hp : p ∈ penroseSide k) (hq : q ∈ penroseSide k) {u : ℂ} {w : List Letter}
    (he : applyWord 5 r w (planeChart n η p u) = planeChart n η q u) :
    2 * φ ^ n * ‖p - q‖ ≤ w.length := by
  obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hp
  obtain ⟨b, rfl, -⟩ := exists_label_of_penroseSide hq
  have ht : StarNonresonant (η u) := fun v hv ↦ (h.separate u u v hv).2
  have hcode (c : Label) : planeChart n η (proj c) u = η u + chordScale n * internal c := by
    rw [planeChart, starCloud_proj]
    abel
  rw [hcode, hcode] at he
  exact star_lower ht he

/-- The same word carries a given pair of vertices across every displacement. -/
theorem upper (h : PlaneChartData s ρ n η) :
    ∃ B : ℕ, ∀ k, ∀ p ∈ penroseSide k, ∀ q ∈ penroseSide k, ∃ w : List Letter,
      w.length ≤ B * ⌈‖p - q‖⌉₊ ∧ ∀ u, ∀ r ≥ s,
        applyWord 5 r w (planeChart n η p u) = planeChart n η q u := by
  obtain ⟨B, hB⟩ := h.words.upper
  refine ⟨B, fun k p hp q hq ↦ ?_⟩
  obtain ⟨w, hw, he⟩ := hB k p hp q hq
  exact ⟨w, hw, fun u r hr ↦ (he r hr _ (h.bound u)).2⟩

/-- The shortest actual word length between two vertices at a common
displacement is comparable to physical distance, uniformly in that displacement. -/
theorem metric_bounds (h : PlaneChartData s ρ n η) :
    ∃ B : ℕ, ∀ k, ∀ p ∈ penroseSide k, ∀ q ∈ penroseSide k, ∀ u, ∀ r ≥ s, ∃ m : ℕ,
      IsLeast (diskWordLengths r (planeChart n η p u) (planeChart n η q u)) m ∧
        2 * φ ^ n * ‖p - q‖ ≤ m ∧ m ≤ B * ⌈‖p - q‖⌉₊ := by
  obtain ⟨B, hB⟩ := h.upper
  refine ⟨B, fun k p hp q hq u r hr ↦ ?_⟩
  obtain ⟨w, hw, he⟩ := hB k p hp q hq
  let D := diskWordLengths r (planeChart n η p u) (planeChart n η q u)
  have hmem : w.length ∈ D := ⟨w, rfl, he u r hr⟩
  have hm : IsLeast D (sInf D) :=
    ⟨Nat.sInf_mem ⟨_, hmem⟩, fun _ h' ↦ Nat.sInf_le h'⟩
  refine ⟨sInf D, hm, ?_, (hm.2 hmem).trans hw⟩
  obtain ⟨v, hv, hv'⟩ := hm.1
  rw [← hv]
  exact h.lower hp hq hv'

end PlaneChartData

/-- One Borel family of seeds suffices for every sufficiently deep deflation. -/
theorem eventually_planeChartData {r : ℝ} (hr : criticalRadius 5 < r) :
    ∃ s < r, ∃ ρ > 0, ∃ η : ℂ → ℂ, ∀ᶠ n : ℕ in Filter.atTop, PlaneChartData s ρ n η := by
  obtain ⟨s, hs, ρ, hρ, hw⟩ := eventually_starCloudWords hr
  obtain ⟨η, he, hb, hsep⟩ := exists_measurableEmbedding_transversal (-E) hρ
  exact ⟨s, hs, ρ, hρ, η, hw.mono fun _ hn ↦ ⟨hn, he, hb, hsep⟩⟩

end TDCSG.Five.Label
