/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.TenFoldEdges
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# A tenfold Borel Penrose fold with spin readout

An exact residual chooses a regular orbit and the contracted internal coordinate chooses a
site in that orbit. At radii above the overlap threshold, one finite menu transports every
Penrose edge with any common residual.
-/

@[expose] public section

open Complex Set Metric MeasureTheory TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Five.Label TDCSG.Continuation TDCSG.Family

namespace TDCSG.TenFold

/-- Data for a Penrose fold on the disk orbits at a fixed radius. -/
structure PenroseFold (k : ℕ) (r : ℝ) where
  /-- One seed for each residual. -/
  seed : ℂ → ℂ
  /-- The translation from a seed to the site coded by a vertex. -/
  code : ℂ → ℂ
  /-- The residual and the outgoing slope from its seed. -/
  read : ℂ → ℂ × ℂ
  seedEmbedding : MeasurableEmbedding seed
  codeInjective : InjOn code (penroseSide k)
  measurable_read : Measurable read
  measurable_saturation : MeasurableSet (saturation r seed)
  saturation_null : volume (saturation r seed) = 0
  closure_saturation : closure (saturation r seed) = activeCore 10 10 r
  saturation_regular : saturation r seed ⊆ SpinDoublet.regular r
  chartFrame : ∀ p ∈ penroseSide k, ∀ u, ReachableFrame 10 r (seed u) (1, code p)
  read_frame : ∀ u f, ReachableFrame 10 r (seed u) f → read (f.1 * seed u + f.2) = (u, f.1)

namespace PenroseFold

variable {k : ℕ} {r : ℝ} (F : PenroseFold k r)

/-- The site for a vertex and an arbitrary residual. -/
def chart (p u : ℂ) : ℂ := F.seed u + F.code p

/-- Encode a point using its selected nearest vertex and its residual. -/
noncomputable def encode (x : ℂ) : ℂ := F.chart (planeAddress k x) (planeResidual k x)

/-- Uniform edge transport preserves the residual and uses one word for all occurrences
of the same encoded displacement. -/
def EdgeMenu (W : Finset (List Letter)) : Prop :=
  ∀ d, (∃ p q, PenroseEdge k p q ∧ F.code q - F.code p = d) → ∃ w ∈ W,
    (∀ z, globalWord 10 w z = z + d) ∧
    ∀ p q, PenroseEdge k p q → F.code q - F.code p = d → ∀ u,
      wordCost 10 w (F.chart p u) < r ∧ applyWord 10 r w (F.chart p u) = F.chart q u

/-- The chart is carried from its seed by an actual translation, with unit outgoing slope. -/
theorem read_chart {p : ℂ} (hp : p ∈ penroseSide k) (u : ℂ) :
    F.read (F.chart p u) = (u, 1) := by
  simpa [chart] using F.read_frame u (1, F.code p) (F.chartFrame p hp u)

theorem chart_mem_seed_orbit {p : ℂ} (hp : p ∈ penroseSide k) (u : ℂ) :
    F.chart p u ∈ orbit 10 10 r r (F.seed u) := by
  simpa [chart] using (F.chartFrame p hp u).eval_mem_orbit

/-- Every encoded point is in the regular, null saturation of the seeds. -/
theorem range_encode_subset : range F.encode ⊆ saturation r F.seed := by
  rintro _ ⟨x, rfl⟩
  exact mem_iUnion.mpr ⟨planeResidual k x, F.chart_mem_seed_orbit (planeAddress_mem k x) _⟩

/-- The selected chart is a measurable embedding of the whole plane. -/
theorem measurableEmbedding_encode : MeasurableEmbedding F.encode := by
  let := (countable_penroseSide k).to_subtype
  let addr (x : ℂ) : penroseSide k := ⟨planeAddress k x, planeAddress_mem k x⟩
  have ha : Measurable addr := (measurable_planeAddress k).subtype_mk
  apply Measurable.measurableEmbedding
  · exact (F.seedEmbedding.measurable.comp (measurable_planeResidual k)).add
      ((measurable_of_countable fun p : penroseSide k ↦ F.code p).comp ha)
  intro x y hxy
  have hread (z : ℂ) : F.read (F.encode z) = (planeResidual k z, 1) :=
    F.read_chart (planeAddress_mem k z) _
  have hu := congrArg Prod.fst ((hread x).symm.trans ((congrArg F.read hxy).trans (hread y)))
  change planeResidual k x = planeResidual k y at hu
  have hc : F.code (planeAddress k x) = F.code (planeAddress k y) := by
    change F.seed (planeResidual k x) + _ = F.seed (planeResidual k y) + _ at hxy
    rw [hu] at hxy
    exact add_left_cancel hxy
  have hp := F.codeInjective (planeAddress_mem k x) (planeAddress_mem k y) hc
  rw [← planeAddress_add_planeResidual k x, ← planeAddress_add_planeResidual k y, hp, hu]

/-- The actual orbit labels of the selected chart are exactly the residuals. -/
theorem encode_mem_orbit_iff (x y : ℂ) :
    F.encode y ∈ orbit 10 10 r r (F.encode x) ↔ planeResidual k x = planeResidual k y := by
  have hseed (z : ℂ) : F.encode z ∈ orbit 10 10 r r (F.seed (planeResidual k z)) :=
    F.chart_mem_seed_orbit (planeAddress_mem k z) _
  rw [orbit_eq_of_mem (hseed x)]
  constructor
  · intro hy
    rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at hy
    obtain ⟨f, hf, he⟩ := hy
    have h := F.read_frame _ f hf
    change f.1 * F.seed (planeResidual k x) + f.2 = F.encode y at he
    rw [he] at h
    have hy' := F.read_chart (planeAddress_mem k y) (planeResidual k y)
    exact congrArg Prod.fst (h.symm.trans hy')
  · intro he
    rw [he]
    exact hseed y

private theorem measurableSet_range_planeResidual (k : ℕ) :
    MeasurableSet (range (planeResidual k)) := by
  let := (countable_penroseSide k).to_subtype
  have he : range (planeResidual k) =
      ⋃ p : penroseSide k, {u | planeAddress k (p.val + u) = p.val} := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iUnion.mpr ⟨⟨planeAddress k x, planeAddress_mem k x⟩,
        by simp only [mem_ofPred_eq, planeAddress_add_planeResidual]⟩
    · intro hu
      obtain ⟨p, hp⟩ := mem_iUnion.mp hu
      exact ⟨p.val + u, by rw [planeResidual, hp, add_sub_cancel_left]⟩
  rw [he]
  exact MeasurableSet.iUnion fun p ↦
    measurableSet_eq_fun ((measurable_planeAddress k).comp (measurable_const.add measurable_id))
      measurable_const

/-- The saturation of the selected fold consists exactly of the seed orbits whose readout
residual occurs under nearest-vertex selection. -/
theorem encode_saturation_eq :
    (⋃ x, orbit 10 10 r r (F.encode x)) =
      saturation r F.seed ∩ (fun y ↦ (F.read y).1) ⁻¹' range (planeResidual k) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hy⟩ := mem_iUnion.mp hy
    change y ∈ orbit 10 10 r r (F.chart (planeAddress k x) (planeResidual k x)) at hy
    rw [orbit_eq_of_mem (F.chart_mem_seed_orbit (planeAddress_mem k x) (planeResidual k x))] at hy
    refine ⟨mem_iUnion.mpr ⟨planeResidual k x, hy⟩, ?_⟩
    rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at hy
    obtain ⟨f, hf, rfl⟩ := hy
    exact ⟨x, (congrArg Prod.fst (F.read_frame _ f hf)).symm⟩
  · rintro ⟨hy, hx⟩
    obtain ⟨u, hu⟩ := mem_iUnion.mp hy
    rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at hu
    obtain ⟨f, hf, rfl⟩ := hu
    obtain ⟨x, he⟩ := hx
    have h := he.trans (congrArg Prod.fst (F.read_frame u f hf))
    refine mem_iUnion.mpr ⟨x, ?_⟩
    change f.1 * F.seed u + f.2 ∈ orbit 10 10 r r (F.chart (planeAddress k x) (planeResidual k x))
    rw [orbit_eq_of_mem (F.chart_mem_seed_orbit (planeAddress_mem k x) (planeResidual k x)), h]
    exact hf.eval_mem_orbit

/-- The exact saturation of the selected encoding is Borel. -/
theorem measurableSet_encode_saturation :
    MeasurableSet (⋃ x, orbit 10 10 r r (F.encode x)) := by
  rw [F.encode_saturation_eq]
  exact F.measurable_saturation.inter
    ((measurableSet_range_planeResidual k).preimage F.measurable_read.fst)

/-- The image of the whole plane has zero area. -/
theorem volume_range_encode : volume (range F.encode) = 0 :=
  measure_mono_null F.range_encode_subset F.saturation_null

variable {F} in
/-- A directed edge can transport the selected encodings when the two selections preserve
its common residual. -/
theorem EdgeMenu.apply_encode {W : Finset (List Letter)} (hW : F.EdgeMenu W) {x y : ℂ}
    (hedge : PenroseEdge k (planeAddress k x) (planeAddress k y))
    (hres : planeResidual k x = planeResidual k y) :
    ∃ w ∈ W, wordCost 10 w (F.encode x) < r ∧ applyWord 10 r w (F.encode x) = F.encode y := by
  obtain ⟨w, hw, -, ht⟩ := hW _ ⟨_, _, hedge, rfl⟩
  refine ⟨w, hw, ?_⟩
  simpa only [encode, hres] using ht _ _ hedge rfl (planeResidual k x)

/-- The readout slope gives a Borel spin gauge on the actual saturation of the seeds. -/
theorem gauge (hr : 0 < r) :
    SpinDoublet.Gauge 10 r (saturation r F.seed) (fun y ↦ (F.read y).2) := by
  intro x hx
  obtain ⟨u, hu⟩ := mem_iUnion.mp hx
  rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at hu
  obtain ⟨f, hf, rfl⟩ := hu
  have hread := congrArg Prod.snd (F.read_frame _ _ hf)
  let x := f.1 * F.seed u + f.2
  change ‖(F.read x).2‖ = 1 ∧ _
  refine ⟨?_, fun G hG ↦ ?_⟩
  · rw [show (F.read x).2 = f.1 from hread]
    exact norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one (by decide)) (by decide : 10 ≠ 0)
  have hGf := reachableFrame_spinLift (p := x) (by decide) hr hG
  have hc := F.read_frame _ _ (hf.comp hGf)
  have he : (spinLiftPhase G x ^ 2 * f.1) * F.seed u +
      (spinLiftPhase G x ^ 2 * f.2 + (G.1 x - spinLiftPhase G x ^ 2 * x)) = G.1 x := by
    dsimp [x]
    ring
  simp only [he] at hc
  change (F.read (G.1 x)).2 = spinLiftPhase G x ^ 2 * (F.read x).2
  rw [show (F.read x).2 = f.1 from hread]
  exact congrArg Prod.snd hc

end PenroseFold

/-- The plane can be folded at the overlap threshold itself. Strictly above that threshold
one finite menu of actual disk words transports all directed Penrose edges. -/
theorem exists_penroseFold {r : ℝ} (hr : overlapSuperRadius 10 10 ≤ r) (k : ℕ) :
    ∃ F : PenroseFold k r, overlapSuperRadius 10 10 < r → ∃ W, F.EdgeMenu W := by
  classical
  let s := overlapSuperRadius 10 10
  have hs : 1 < s := by
    change 1 < overlapSuperRadius 10 10
    rw [overlapSuperRadius_ten]
    exact (show (1 : ℝ) < 1.64 by norm_num).trans TenCover.radius_bounds.1
  let ε := if s < r then min ((s - 1) / 2) ((r - s) / 2) else (s - 1) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    split
    · exact lt_min (by linarith) (by linarith)
    · linarith
  have hfit : ε ≤ s - 1 := by
    dsimp [ε]
    split
    · exact (min_le_left ..).trans (by linarith)
    · linarith
  have hslack (h : s < r) : s + ε < r := by
    change s + (if s < r then min ((s - 1) / 2) ((r - s) / 2) else (s - 1) / 2) < r
    rw [ite_eq_left h]
    linarith [min_le_right ((s - 1) / 2) ((r - s) / 2)]
  obtain ⟨e, read, he, hb, hm, hborel, hnull, hdense, hreg, hr'⟩ :=
    exists_seed_readout hr (half_pos hε) (by linarith)
  obtain ⟨A, D, _, _, hA, hAb, hDb, hD⟩ := exists_vertex_code k hε
  have hc {p : ℂ} (hp : p ∈ penroseSide k) (u : ℂ) : e u + A p ∈ ball (0 : ℂ) ε := by
    rw [mem_ball, dist_zero_right]
    have h := hb (mem_range_self u)
    rw [mem_ball, dist_zero_right] at h
    linarith [norm_add_le (e u) (A p), (hAb p hp).1]
  have hframe (p : ℂ) (hp : p ∈ penroseSide k) (u : ℂ) :
      ReachableFrame 10 r (e u) (1, A p) := by
    have hstart := ball_subset_core (r := r) (ρ := ε / 2) (by linarith) (hb (mem_range_self u))
    have hfinish := ball_subset_core (r := r) (ρ := ε) (by linarith) (hc hp u)
    exact (reachableFrame_ten_iff hr hstart).mpr
      ⟨by simpa using hfinish, ⟨0, by simp⟩, by simpa [translations] using (hAb p hp).2⟩
  let F : PenroseFold k r := ⟨e, A, read, he, hA, hm, hborel, hnull, hdense, hreg, hframe, hr'⟩
  refine ⟨F, fun h ↦ ?_⟩
  choose w hw hcost using fun d : D ↦
    exists_translation_word le_rfl hε hfit (hslack h) (hDb d d.property).2.1 (hDb d d.property).1
  refine ⟨D.attach.image w, fun a ⟨p, q, hpq, hpa⟩ ↦ ?_⟩
  let d : D := ⟨a, hpa ▸ hD p q hpq⟩
  refine ⟨w d, Finset.mem_image.mpr ⟨d, Finset.mem_attach _ _, rfl⟩, hw d,
    fun x y hxy hxa u ↦ ?_⟩
  have h := hcost d (F.chart x u) (hc hxy.1 u)
  have hv := (wordCost_le_iff (by linarith : 0 ≤ r)).mp h.le
  refine ⟨h, (IntervalWalk.applyWord_eq_globalWord_of_valid hv).trans ?_⟩
  rw [hw d]
  change e u + A x + a = e u + A y
  change A y - A x = a at hxa
  rw [← hxa]
  ring

end TDCSG.TenFold

end
