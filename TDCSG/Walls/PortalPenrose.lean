/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalPenrosePatch
public import TDCSG.Walls.StarCodeMetric

/-!
# Sharp thresholds for the Penrose graph and the square grid

A map of either graph into the plane with a bounded number of actual disk turns
per edge and uniformly bounded multiplicity exists exactly above the critical
radius. Above it the map can be injective. No smaller test radius or common
word for repeated edges is assumed.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

/-- The actual word bound from deflation, uniform in the choice of side. -/
theorem StarCloudWords.penroseBound {s ρ r : ℝ} {n : ℕ}
    (h : StarCloudWords s ρ n) (hρ : 0 ≤ ρ) (hs : s ≤ r) :
    ∃ B, ∀ k, PenroseBound k r B (starCloud n) := by
  obtain ⟨B, hB⟩ := h.upper
  refine ⟨B, fun k x y e ↦ ?_⟩
  obtain ⟨w, hw, he⟩ := hB k x e.1 y e.2.1
  have hd : ‖x - y‖ = 1 := by
    obtain ⟨i, rfl | rfl⟩ := e.2.2
    · rw [norm_sub_rev, add_sub_cancel_left, norm_dir]
    · rw [add_sub_cancel_left, norm_dir]
  exact ⟨w, by simpa [hd] using hw, by simpa using (he r hs 0 (by simpa using hρ)).2⟩

/-- Bounded multiplicity already forces strict inequality, even with words
chosen independently on each edge. -/
theorem PenroseBound.criticalRadius_lt {k B J : ℕ} {r : ℝ} {f : ℂ → ℂ}
    (h : PenroseBound k r B f) (hf : PenroseFibers k J f) : R < r := by
  obtain ⟨g, hi, hg, hN⟩ := h.grid
  obtain ⟨N, ho⟩ := exists_grid_obstruction (10 * B) J
  exact lt_of_not_ge fun hr ↦ ho r hr _ (hN N) (hf.grid hi hg N)

/-- Exact threshold for an injective Penrose code with bounded turns per edge. -/
theorem penrose_embedding_iff (k : ℕ) (r : ℝ) :
    (∃ f : ℂ → ℂ, InjOn f (penroseSide k) ∧ ∃ B, PenroseBound k r B f) ↔ R < r := by
  constructor
  · rintro ⟨f, hf, B, hB⟩
    exact hB.criticalRadius_lt (penroseFibers_of_injOn hf one_pos)
  · intro hr
    obtain ⟨s, hs, ρ, hρ, hh⟩ := eventually_starCloudWords hr
    obtain ⟨n, hn⟩ := hh.exists
    obtain ⟨B, hB⟩ := hn.penroseBound hρ.le hs.le
    exact ⟨starCloud n, starCloud_injOn n k, B, hB k⟩

/-- Allowing any fixed positive multiplicity gives the same threshold. -/
theorem penrose_bounded_fibers_iff (k : ℕ) (r : ℝ) {J : ℕ} (hJ : 0 < J) :
    (∃ f : ℂ → ℂ, PenroseFibers k J f ∧ ∃ B, PenroseBound k r B f) ↔ R < r := by
  constructor
  · rintro ⟨f, hf, B, hB⟩
    exact hB.criticalRadius_lt hf
  · intro hr
    obtain ⟨f, hf, hB⟩ := (penrose_embedding_iff k r).mpr hr
    exact ⟨f, penroseFibers_of_injOn hf hJ, hB⟩

private theorem gridFibers_of_injective {f : ℕ × ℕ → ℂ} (hf : Function.Injective f)
    {J : ℕ} (hJ : 0 < J) (N : ℕ) : GridFibers J N f := by
  intro z
  have hs : {p : ℕ × ℕ | p.1 < N ∧ p.2 < N ∧ f p = z}.Subsingleton :=
    fun _ hx _ hy ↦ hf (hx.2.2.trans hy.2.2.symm)
  exact ((ncard_le_one_iff hs.finite).mpr (fun hx hy ↦ hs hx hy)).trans hJ

/-- Exact threshold for one injection of the infinite square quadrant with
a single edge budget working simultaneously for all finite squares. -/
theorem grid_embedding_iff (r : ℝ) :
    (∃ f : ℕ × ℕ → ℂ, Function.Injective f ∧ ∃ B, ∀ N, GridBound r B N f) ↔ R < r := by
  constructor
  · rintro ⟨f, hf, B, hB⟩
    obtain ⟨N, ho⟩ := exists_grid_obstruction B 1
    exact lt_of_not_ge fun hr ↦ ho r hr _ (hB N) (gridFibers_of_injective hf one_pos N)
  · intro hr
    obtain ⟨f, hf, B, hB⟩ := (penrose_embedding_iff 0 r).mpr hr
    obtain ⟨g, hi, hg, hN⟩ := hB.grid
    exact ⟨f ∘ g, fun p q e ↦ hi (hf (hg p) (hg q) e), 10 * B, hN⟩

/-- Uniformly bounding the multiplicity in each finite square suffices. -/
theorem grid_bounded_fibers_iff (r : ℝ) {J : ℕ} (hJ : 0 < J) :
    (∃ f : ℕ × ℕ → ℂ, (∀ N, GridFibers J N f) ∧ ∃ B, ∀ N, GridBound r B N f) ↔ R < r := by
  constructor
  · rintro ⟨f, hf, B, hB⟩
    obtain ⟨N, ho⟩ := exists_grid_obstruction B J
    exact lt_of_not_ge fun hr ↦ ho r hr _ (hB N) (hf N)
  · intro hr
    obtain ⟨f, hf, hB⟩ := (grid_embedding_iff r).mpr hr
    exact ⟨f, gridFibers_of_injective hf hJ, hB⟩

end TDCSG.Five.Label

end
