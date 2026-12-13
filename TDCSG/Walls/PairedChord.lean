/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedChordTrack
public import TDCSG.Walls.PairedChordSample
import TDCSG.Walls.PlaneFoldChart

/-!
# Sharp threshold for the quadrant on two synchronized sites

One common list of turns per edge suffices at equality. The two coordinates
then carry independent indices. Above equality two disjoint orbits in the
plane chart give distinct sites. Below equality even the product of the two
initial orbits is finite.
-/

@[expose] public section

open Set

namespace TDCSG.Five.Label

open Supercritical

local notation "R" => criticalRadius 5

/-- At the critical radius, both sites in the witness lie in the disk union. -/
theorem exists_pairGrid_critical_mem :
    ∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧ PairGrid R 24 f ∧
      ∀ p, (f p).1 ∈ closedUnion R ∧ (f p).2 ∈ closedUnion R :=
  ⟨_, pairTrack_grid_injective 0 0, pairTrack_grid 0 0,
    fun p ↦ ⟨(pairTrack_mem 0 p.1).1, (pairTrack_mem 0 p.2).2⟩⟩

/-- The critical quadrant with a uniform bound of 24 letters per edge. -/
theorem exists_pairGrid_critical :
    ∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧ PairGrid R 24 f :=
  ⟨_, pairTrack_grid_injective 0 0, pairTrack_grid 0 0⟩

/-- Below the critical radius, even one row would exhaust a finite product of orbits. -/
theorem criticalRadius_le_of_pairGrid {r : ℝ} {B : ℕ} {f : ℕ × ℕ → ℂ × ℂ}
    (hinj : Function.Injective f) (hg : PairGrid r B f) : R ≤ r := by
  by_contra! hr
  have hf (z : ℂ) : (orbit 5 5 r r z).Finite :=
    not_infinite.mp fun hi ↦ hr.not_ge (criticalRadius_le (infinite_GG_of_infinite_orbit hi))
  apply (show (orbit 5 5 r r (f (0, 0)).1 ×ˢ orbit 5 5 r r (f (0, 0)).2).Infinite from ?_)
    ((hf _).prod (hf _))
  refine infinite_of_injective_forall_mem (f := fun i : ℕ ↦ f (i, 0))
    (fun _ _ h ↦ congrArg Prod.fst (hinj h)) ?_
  intro i
  induction i with
  | zero => exact ⟨mem_orbit_self .., mem_orbit_self ..⟩
  | succ i ih =>
    obtain ⟨w, _, he, he'⟩ := (hg i 0).1
    exact ⟨he ▸ applyWord_mem_orbit w ih.1, he' ▸ applyWord_mem_orbit w ih.2⟩

/-- A track never meets the opposite track, even at different phases.
Otherwise a common word could not advance just the first site. -/
theorem pairTrack_ne_neg (x y : ℝ) (i j : ℕ) : pairTrack x i ≠ -pairTrack y j := by
  obtain ⟨w, _, hf, he⟩ := pairTrack_control x i
  intro h
  rw [h, hf] at he
  exact Nat.ne_of_lt (Nat.lt_succ_self i) (pairTrack_injective x (h.trans he))

/-- Above equality two distinct displacements in the same chart give disjoint
orbits, with a common edge word on the sampled grid. -/
private theorem distinct_grid_of_lt {r : ℝ} (hr : R < r) :
    ∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧
      (∀ p, (f p).1 ∈ closedUnion r ∧ (f p).2 ∈ closedUnion r ∧ (f p).1 ≠ (f p).2) ∧
      ∃ B, PairGrid r B f := by
  obtain ⟨s, hs, ρ, _, η, hh⟩ := eventually_planeChartData hr
  obtain ⟨n, h⟩ := hh.exists
  obtain ⟨B, hB⟩ := h.upper
  let f : ℂ → ℂ × ℂ := fun p ↦ (planeChart n η p 0, planeChart n η p 1)
  have hb : PairPenroseBound 0 r B f := by
    intro p q e
    obtain ⟨w, hw, he⟩ := hB 0 p e.1 q e.2.1
    have hd : ‖p - q‖ = 1 := by
      obtain ⟨i, rfl | rfl⟩ := e.2.2
      · rw [norm_sub_rev, add_sub_cancel_left, norm_dir]
      · rw [add_sub_cancel_left, norm_dir]
    exact ⟨w, by simpa [hd] using hw, he 0 r hs.le, he 1 r hs.le⟩
  obtain ⟨g, hi, hg, hw⟩ := hb.grid
  refine ⟨f ∘ g, fun p q e ↦ hi ?_, fun p ↦ ⟨h.mem_closedUnion hs.le (hg p) 0,
    h.mem_closedUnion hs.le (hg p) 1, ?_⟩, 10 * B, hw⟩
  · exact starCloud_injOn n 0 (hg p) (hg q) (add_right_cancel (congrArg Prod.fst e))
  · intro e
    apply zero_ne_one (α := ℂ)
    apply (h.mem_orbit_iff hs.le (hg p) (hg p) 0 1).mp
    change planeChart n η (g p) 0 = planeChart n η (g p) 1 at e
    rw [e]
    exact mem_orbit_self ..

/-- Even requiring two distinct sites in the disk union, the threshold includes equality. -/
theorem pairGrid_embedding_distinct_iff (r : ℝ) :
    (∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧
      (∀ p, (f p).1 ∈ closedUnion r ∧ (f p).2 ∈ closedUnion r ∧ (f p).1 ≠ (f p).2) ∧
      ∃ B, PairGrid r B f) ↔ R ≤ r := by
  constructor
  · rintro ⟨f, hf, _, B, hg⟩
    exact criticalRadius_le_of_pairGrid hf hg
  · intro hr
    rcases hr.eq_or_lt with rfl | hr
    · exact ⟨_, pairTrack_grid_injective 0 0, fun p ↦
        ⟨(pairTrack_mem 0 p.1).1, (pairTrack_mem 0 p.2).2, pairTrack_ne_neg 0 0 p.1 p.2⟩,
        24, pairTrack_grid 0 0⟩
    exact distinct_grid_of_lt hr

/-- Existence on the closed disk union includes the endpoint of the radius range. -/
theorem pairGrid_embedding_mem_iff (r : ℝ) :
    (∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧
      (∀ p, (f p).1 ∈ closedUnion r ∧ (f p).2 ∈ closedUnion r) ∧
      ∃ B, PairGrid r B f) ↔ R ≤ r := by
  constructor
  · rintro ⟨f, hf, _, B, hg⟩
    exact criticalRadius_le_of_pairGrid hf hg
  · intro hr
    obtain ⟨f, hf, hm, hg⟩ := (pairGrid_embedding_distinct_iff r).mpr hr
    exact ⟨f, hf, fun p ↦ ⟨(hm p).1, (hm p).2.1⟩, hg⟩

/-- The exact common-word threshold for the square quadrant on two sites. -/
theorem pairGrid_embedding_iff (r : ℝ) :
    (∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧ ∃ B, PairGrid r B f) ↔ R ≤ r := by
  constructor
  · rintro ⟨f, hf, B, hg⟩
    exact criticalRadius_le_of_pairGrid hf hg
  · intro hr
    obtain ⟨f, hf, _, hg⟩ := (pairGrid_embedding_mem_iff r).mpr hr
    exact ⟨f, hf, hg⟩

end TDCSG.Five.Label

end
