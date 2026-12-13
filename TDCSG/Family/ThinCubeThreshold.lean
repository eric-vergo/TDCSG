/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SegmentMesh
public import TDCSG.Family.ThinCubeAbove
public import TDCSG.Family.ThinCubeBound
import TDCSG.Family.SplitCubeThreshold

/-!
# Arbitrarily thin split cubes characterize supercritical radii

At a fixed radius, arbitrarily thin cubes of a common positive length with a fixed
positive word bound exist exactly above the critical radius of an order admitting
an infinite group. The same criterion holds with one word on each face.
-/

public section

open scoped Real

namespace TDCSG.Family

variable {n M : ℕ} {r L : ℝ}

/-- A fixed word bound controls the common length in terms of the gap in squared radii. -/
theorem HasThinSplitCubes.length_le (h : HasThinSplitCubes n r M L) (hL : 0 < L) :
    L ≤ 2 * (M : ℝ) * √(r ^ 2 - criticalRadius n ^ 2) := by
  apply le_mul_sqrt_of_thin_splitCube ⟨r, h.hasSplitCube.infinite_GG⟩ hL
  intro η hη
  obtain ⟨p, v, w, d, hv, hwd, hc⟩ := h η hη
  exact ⟨p, v, w, d, hv, (le_add_of_nonneg_left (norm_nonneg w)).trans_lt hwd, hc⟩

/-- A common positive length and a fixed word bound force strict supercriticality. -/
theorem HasThinSplitCubes.criticalRadius_lt (h : HasThinSplitCubes n r M L) (hL : 0 < L) :
    criticalRadius n < r := by
  refine (criticalRadius_le h.hasSplitCube.infinite_GG).lt_of_ne ?_
  intro he
  have hle := h.length_le hL
  rw [he, sub_self, Real.sqrt_zero, mul_zero] at hle
  exact hL.not_ge hle

/-- Every positive length below twice the radius increase can be attained with
arbitrarily thin cubes and one word per face. -/
theorem hasThinSplitCubes_one_of_lt_twice_gap (hn : (infiniteRadii n).Nonempty)
    (hL : 0 < L) (hgap : L < 2 * (r - criticalRadius n)) :
    HasThinSplitCubes n r 1 L :=
  fun _ hη ↦ exists_thin_splitCube_of_infinite_GG
    (mem_infiniteRadii.1 (criticalRadius_mem_infiniteRadii hn)) hL hgap hη

/-- Every fixed positive word bound gives the same test for strict supercriticality. -/
theorem exists_hasThinSplitCubes_iff (hM : 0 < M) :
    (∃ L > 0, HasThinSplitCubes n r M L) ↔
      (infiniteRadii n).Nonempty ∧ criticalRadius n < r := by
  constructor
  · rintro ⟨L, hL, hc⟩
    exact ⟨⟨r, hc.hasSplitCube.infinite_GG⟩, hc.criticalRadius_lt hL⟩
  · rintro ⟨hn, hr⟩
    exact ⟨_, sub_pos.2 hr, (hasThinSplitCubes_one_of_lt_twice_gap hn
      (sub_pos.2 hr) (by linarith)).mono_card hM⟩

/-- One word per face suffices in the criterion for strict supercriticality. -/
theorem exists_hasThinSplitCubes_one_iff :
    (∃ L > 0, HasThinSplitCubes n r 1 L) ↔
      (infiniteRadii n).Nonempty ∧ criticalRadius n < r :=
  exists_hasThinSplitCubes_iff one_pos

/-- Near the critical radius, a fixed word bound and a fixed positive length exclude
arbitrarily thin cubes, regardless of whether the critical radius is algebraic. -/
theorem exists_not_hasThinSplitCubes (n M : ℕ) (hL : 0 < L) :
    ∃ s > criticalRadius n, ∀ r ≤ s, ¬ HasThinSplitCubes n r M L := by
  let δ := L / (2 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨√(criticalRadius n ^ 2 + δ ^ 2),
    Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity)), fun r hr hc ↦ ?_⟩
  have hn : (infiniteRadii n).Nonempty := ⟨r, hc.hasSplitCube.infinite_GG⟩
  have hr₀ := zero_le_one.trans ((one_le_criticalRadius hn).trans (hc.criticalRadius_lt hL).le)
  have hsq := pow_le_pow_left₀ hr₀ hr 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hsqrt : √(r ^ 2 - criticalRadius n ^ 2) ≤ δ :=
    (Real.sqrt_le_iff.2 ⟨hδ.le, by linarith only [hsq]⟩)
  have hle := (hc.length_le hL).trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have he : 2 * ((M : ℝ) + 1) * δ = L := mul_div_cancel₀ _ (by positivity)
  linarith only [hle, he, hδ]

end TDCSG.Family

end
