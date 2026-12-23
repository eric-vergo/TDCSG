/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.GoldenCrop

open Filter Metric Set TDCSG TDCSG.Five TDCSG.Five.Label TDCSG.Five.GoldenPair
open scoped ComplexConjugate

#print axioms moving_shifted_witnesses
#print axioms image_photograph
#print axioms bad_cover
#print axioms bad_count
#print axioms matches_of_moved
#print axioms photograph_crop_count
#print axioms photograph_bad_bounds
#print axioms photograph_edit_lower_bound
#print axioms conj_image_penroseSide
#print axioms conj_image_penroseWindow
#print axioms GenericShift.conj

-- All signed words through the depth are used, even the empty word at an
-- arbitrary noncyclotomic seed.
example (r : ℝ) (N : ℕ) (z : ℂ) (k : ℕ) : 0 ∈ photograph r N z k := by
  exact ⟨[], by simp, by simp [applyWord]⟩

-- A comparison point outside the crop can partner a point on its boundary.
example : Matches ({1} : Set ℂ) {2} 1 1 := by
  apply matches_iff.mpr
  constructor
  · intro x hx
    obtain rfl : x = 1 := hx.1
    refine ⟨2, rfl, ?_⟩
    norm_num [dist_eq_norm]
  · intro x hx
    obtain rfl : x = 2 := hx.1
    have h := mem_closedBall.mp hx.2
    norm_num [dist_eq_norm] at h

-- Reflected similarities of each one-sided limit are tested by the same bound.
example (k : ℕ) (t d : ℂ) :
    (fun x ↦ t + d * conj x) '' penroseSide k =
      (fun x ↦ t + d * x) '' penroseSide k := by
  rw [← image_image (fun x : ℂ ↦ t + d * x) conj, conj_image_penroseSide]

-- The reflected generic model is again a tested generic model.
example {u : ℂ} (hu : GenericShift u) :
    RhombTiling (conj '' penroseWindow u) ∧ CommonWindow (conj '' penroseWindow u) := by
  rw [conj_image_penroseWindow]
  exact ⟨hu.conj.rhombTiling, commonWindow_window _⟩

-- The large-depth bounds apply uniformly to both choices of the singular side.
example {r δ : ℝ} (hδ : 0 < δ) (hr : δ < r - criticalRadius 5) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      ∀ j : ℕ, ∀ t d : ℂ, d ≠ 0 →
        let L := δ / ‖chordScale k‖
        let η := 1 / (1000000 * B ^ 2)
        let X := photograph r N 0 k
        let Y := (fun x ↦ t + d * conj x) '' penroseSide j
        L ^ 2 / 484 ≤ ((badSites X Y L η).ncard : ℝ) + (badSites Y X L η).ncard := by
  obtain ⟨B, hB, h⟩ := photograph_bad_bounds (ρ := 0) (by norm_num) hδ (by simpa using hr)
  refine ⟨B, hB, h.mono fun N ⟨k, _, _, hN⟩ ↦ ⟨k, fun j t d hd ↦ ?_⟩⟩
  intro L η X Y
  have hY : Y = (fun x ↦ t + d * x) '' penroseSide j := by
    change (fun x ↦ t + d * conj x) '' penroseSide j = _
    rw [← image_image (fun x : ℂ ↦ t + d * x) conj, conj_image_penroseSide]
  rw [hY]
  exact (hN 0 (by simp) (penroseSide j) (penroseSide_rhombTiling _) (commonWindow_side _) t d hd).1

-- Recover the original match from a comparison with nonzero motion allowance.
example (e f : CropEdits) (hκ : 0 ≤ (1 / 4 : ℝ)) (u v : ℂ → ℂ)
    (hu : ∀ x, dist x (u x) ≤ 1 / 4) (hv : ∀ x, dist x (v x) ≤ 1 / 4)
    (hm : Matches (e.apply u {0}) (f.apply v {1}) (9 / 4) (1 / 2)) :
    Matches (e.apply id {0}) (f.apply id {1}) 2 1 := by
  apply matches_of_moved hκ hu hv
  norm_num
  exact hm

-- Moving two original sites to one coordinate is allowed.
example : ∃ u : ℂ → ℂ, (∀ x, dist x (u x) ≤ 1) ∧ u 0 = u 2 := by
  classical
  refine ⟨fun x ↦ if x = 0 ∨ x = 2 then 1 else x, ?_, by norm_num⟩
  intro x
  change dist x (if x = 0 ∨ x = 2 then 1 else x) ≤ 1
  split
  · rename_i h
    rcases h with rfl | rfl <;> norm_num [dist_eq_norm]
  · simp

-- An insertion outside the crop can restore a match at the exact tolerance.
example : ∃ e : CropEdits, e.cost = 1 ∧ Matches (e.apply id {2}) {0} 0 1 := by
  classical
  let e : CropEdits := ⟨∅, {1}⟩
  refine ⟨e, by simp [e, CropEdits.cost], matches_iff.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    have hzero : x = 0 := by simpa using hx.2
    subst x
    simp [CropEdits.apply, e] at hx
  · intro y hy
    have hy' : y = 0 := hy.1
    subst y
    exact ⟨1, by simp [CropEdits.apply, e], by simp⟩
