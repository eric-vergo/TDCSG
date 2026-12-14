/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Attainment
public import TDCSG.Supercritical.GoldenFrame

/-!
# Attainment at the order-ten overlap threshold

A finite orbit at either endpoint suffices for attainment by a gap argument.
Otherwise both endpoints belong to the active core. The exact order-ten frame
theorem realizes every represented motion between them from the overlap
threshold onwards.
-/

public section

open scoped ENNReal
open TDCSG.Supercritical TDCSG.Family

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x : ℂ} {g : ℂ → ℂ}

/-- A finite target orbit suffices for the closed comparison, at any order. -/
theorem active_of_radius_le_of_target_finite (hr : 0 ≤ r) (hf : (orbit n n r r (g x)).Finite)
    (h : radius n g x ≤ ENNReal.ofReal r) : Active n r g x := by
  obtain ⟨f, -, hl, hr'⟩ := ((radius_le_iff hr).mp h (r + 1) (by linarith)).exists_inverse
  have ha : Active n r f (g x) := active_of_radius_le_of_finite hr hf
    ((radius_inv hl hr' n x).trans_le h)
  obtain ⟨k, hk, hkl, -⟩ := ha.exists_inverse
  rw [hl x, hkl.eq_rightInverse hl] at hk
  exact hk

/-- Every globally represented motion with both endpoints in the active core
admits a word whose tests all fire at the source. -/
theorem active_of_activeCore_ten (hr : overlapSuperRadius 10 10 ≤ r)
    (hg : ∃ w, globalWord 10 w = g) (hx : x ∈ activeCore 10 10 r)
    (hy : g x ∈ activeCore 10 10 r) : Active 10 r g x := by
  obtain ⟨w, rfl⟩ := hg
  have hw := (wordCost_le_iff (wordCost_nonneg 10 w x)).mp le_rfl
  obtain ⟨u, b, hf, he⟩ := exists_reachableFrame_of_wordValid (by decide : 10 ≠ 0) hw
  rw [he x] at hy
  rw [show globalWord 10 w = fun z ↦ u * z + b from funext he]
  exact (active_iff_reachableFrame (by decide)).mpr
    (reachableFrame_ten_of_activeCore hr hx hy hf)

private theorem nonneg_of_overlap_ten (hr : overlapSuperRadius 10 10 ≤ r) : 0 ≤ r := by
  rw [overlapSuperRadius_ten] at hr
  exact (Real.sqrt_nonneg _).trans hr

/-- Closed comparison with the continuation radius is exact at and above the
order-ten overlap threshold, for arbitrary seeds and maps. -/
theorem active_iff_radius_le_ten (hr : overlapSuperRadius 10 10 ≤ r) :
    Active 10 r g x ↔ radius 10 g x ≤ ENNReal.ofReal r := by
  refine ⟨Active.radius_le, fun h ↦ ?_⟩
  have hr' := nonneg_of_overlap_ten hr
  by_cases hx : x ∈ activeCore 10 10 r
  · by_cases hy : g x ∈ activeCore 10 10 r
    · exact active_of_activeCore_ten hr (radius_lt_top_iff.mp (h.trans_lt ENNReal.ofReal_lt_top))
        hx hy
    exact active_of_radius_le_of_target_finite hr' (finite_orbit_of_notMem_activeCore hy) h
  exact active_of_radius_le_of_finite hr' (finite_orbit_of_notMem_activeCore hx) h

/-- A finite infimum in the upper range is achieved by a word for the prescribed map. -/
theorem exists_wordCost_eq_of_radius_eq_ten (hr : overlapSuperRadius 10 10 ≤ r)
    (h : radius 10 g x = ENNReal.ofReal r) : ∃ w, globalWord 10 w = g ∧ wordCost 10 w x = r :=
  (active_iff_attained (nonneg_of_overlap_ten hr) h).mp ((active_iff_radius_le_ten hr).mpr h.le)

/-- Failure to attain a closed comparison at order ten is confined to the interval
from the first infinite orbit up to, but excluding, the overlap threshold. -/
theorem mem_Ico_of_not_active_ten (hr : 0 ≤ r) (h : radius 10 g x ≤ ENNReal.ofReal r)
    (ha : ¬ Active 10 r g x) : r ∈ Set.Ico (firstRadius 10 10) (overlapSuperRadius 10 10) := by
  have hi : (orbit 10 10 r r x).Infinite := fun hf ↦ ha (active_of_radius_le_of_finite hr hf h)
  have hx : x ∈ activeCore 10 10 r := by
    by_contra hn
    exact hi (finite_orbit_of_notMem_activeCore hn)
  refine ⟨(hasInfinite_iff_firstRadius_le (admissible_of_seven_le (by decide) (by decide))).mp
    ⟨x, activeCore_subset_closedUnion _ _ _ hx, hi⟩, ?_⟩
  exact lt_of_not_ge fun hs ↦ ha ((active_iff_radius_le_ten hs).mpr h)

end TDCSG.Continuation
