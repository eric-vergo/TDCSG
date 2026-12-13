/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PairedPlaneFoldBasic
public import TDCSG.Walls.PairedPenrose
public import TDCSG.Walls.PairedTransversalTrack
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The synchronized pair encoding at the critical radius

The Borel phases encode the residual, while the opposite chord track indices
encode the selected Penrose address. Common words move the indices across
each edge and preserve the phases.
-/

@[expose] public section

namespace TDCSG.Five.Label

open CriticalRadius

local notation "R" => criticalRadius 5

/-- At the critical radius, 288 letters suffice for every Penrose edge in the two-site Borel
plane encoding. -/
theorem exists_pairPlaneFoldData_critical (k : ℕ) :
    ∃ F : ℂ → ℂ × ℂ, PairPlaneFoldData k R 288 F := by
  obtain ⟨η, hη⟩ := exists_pairedTrackTransversal
  let chart (u p : ℂ) :=
    (pairTrack (η u).1 (penroseIndex k p).1, -pairTrack (η u).2 (penroseIndex k p).2)
  let F (x : ℂ) := chart (planeResidual k x) (planeAddress k x)
  have hchart (u : ℂ) : PairPenroseBound k R 288 (chart u) :=
    pairTrack_penrose k (η u).1 (η u).2
  have hm : Measurable F := by
    have hphase := hη.embedding.measurable.comp (measurable_planeResidual k)
    have hindex := (measurable_penroseIndex k).comp (measurable_planeAddress k)
    have htrack : Measurable (fun p : ℝ × ℕ ↦ pairTrack p.1 p.2) :=
      measurable_from_prod_countable_left measurable_pairTrack
    exact (htrack.comp (hphase.fst.prodMk hindex.fst)).prodMk
      (htrack.comp (hphase.snd.prodMk hindex.snd)).neg
  have hsep (x y : ℂ) (h₁ : (F y).1 ∈ orbit 5 5 R R (F x).1)
      (h₂ : (F y).2 ∈ orbit 5 5 R R (F x).2) : planeResidual k x = planeResidual k y :=
    hη.eq_of_mem_orbits R R (planeResidual k x) (planeResidual k y) _ _ _ _ h₁ h₂
  have hfi : Function.Injective F := by
    intro x y he
    have hu := hsep x y (congrArg Prod.fst he ▸ mem_orbit_self ..)
      (congrArg Prod.snd he ▸ mem_orbit_self ..)
    have hp := penroseIndex_injOn k (planeAddress_mem k x) (planeAddress_mem k y)
      (pairTrack_grid_injective (η (planeResidual k x)).1 (η (planeResidual k x)).2
        (show chart (planeResidual k x) (planeAddress k x) =
          chart (planeResidual k x) (planeAddress k y) by simpa only [F, ← hu] using he))
    simpa only [planeAddress_add_planeResidual] using congrArg₂ (· + ·) hp hu
  refine ⟨F, ⟨hm.measurableEmbedding hfi, ?_, hsep, ?_, ?_, ?_⟩⟩
  · intro x
    exact ⟨(pairTrack_mem (η (planeResidual k x)).1 _).1,
      (pairTrack_mem (η (planeResidual k x)).2 _).2⟩
  · intro x y h₁
    exact hη.not_swapped_orbits R R (planeResidual k x) (planeResidual k y) _ _ _ _ h₁
  · intro x y hu
    let p := penroseIndex k (planeAddress k x)
    let q := penroseIndex k (planeAddress k y)
    have hg := pairTrack_grid (η (planeResidual k x)).1 (η (planeResidual k x)).2
    obtain ⟨w, -, hw⟩ := hg.walk
      (p := p) (q := q) (L := p.1 + q.1) (M := p.2 + q.2)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨w, by simpa only [F, chart, p, q, ← hu] using hw⟩
  · intro x y e hu
    obtain ⟨w, hw, he⟩ := hchart (planeResidual k x) (planeAddress k x) (planeAddress k y) e
    exact ⟨w, hw, by simpa only [F, ← hu] using he⟩

/-- A two-site Borel plane encoding with the residual orbit law, swap exclusion, and a bounded
common word per Penrose edge exists exactly at and above the fivefold critical radius. -/
theorem pairPlaneFold_iff (k : ℕ) (r : ℝ) :
    (∃ (B : ℕ) (F : ℂ → ℂ × ℂ), PairPlaneFoldData k r B F) ↔ R ≤ r := by
  constructor
  · rintro ⟨B, F, h⟩
    exact h.criticalRadius_le
  · intro hr
    rcases hr.eq_or_lt with rfl | hlt
    · obtain ⟨F, hF⟩ := exists_pairPlaneFoldData_critical k
      exact ⟨288, F, hF⟩
    · exact exists_pairPlaneFoldData_of_lt k hlt

end TDCSG.Five.Label

end
