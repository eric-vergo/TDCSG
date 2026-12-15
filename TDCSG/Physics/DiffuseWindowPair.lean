/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindowBasic

/-! # A diffuse qubit on two actual fivefold windows -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Physics.DiffuseWindow

/-- The first sector has radius `r`, the second `s`. -/
def pair (r s : ℝ) (i : Bool) : ℝ := if i then s else r

/-- The squared amplitudes use the other sector's window, displaced
on the two off-diagonal entries of the logical-by-sector table. -/
def Swapped {r s : ℝ} (C : Code (pair r s)) (t : ℂ) : Prop :=
  ∀ k i x, C.amp k i x ^ 2 = window (pair r s (!i)) (x - if k = i then 0 else t) /
    (volume.real (closedSublevel r) + volume.real (closedSublevel s))

variable {r s : ℝ}

/-- No regularity of the threshold boundary or full-disk regime is required. -/
theorem exists_swapped (hr : criticalRadius 5 < r) (hs : criticalRadius 5 < s) (hrs : r ≠ s) :
    ∃ (t : ℂ) (C : Code (pair r s)), t ≠ 0 ∧ Swapped C t := by
  have habove (i : Bool) : criticalRadius 5 < pair r s i := by cases i <;> assumption
  have hd : Function.Injective (pair r s) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [pair]
  let g := fun i ↦ window (pair r s (!i))
  have hg (i : Bool) : Density (g i) := density_window (habove _)
  have hF (i : Bool) : conv (window (pair r s i)) (g i) = conv (window r) (window s) := by
    cases i
    · rfl
    · exact conv_comm _ _
  obtain ⟨d, hd', hsep⟩ := separate g hg
  let shift := fun i : Bool ↦ (↑(i.toNat * d : ℝ) : ℂ)
  have hslot (k : Bool) : Function.Bijective (Bool.xor k) :=
    (show Function.Involutive (Bool.xor k) from
      fun i ↦ by cases k <;> cases i <;> rfl).bijective
  have hdiff : ∀ k l : Bool, k ≠ l → ∀ i, (k ^^ i).toNat ≠ (l ^^ i).toNat := by decide
  obtain ⟨C, hC⟩ := assemble habove hd g hg _ hF shift Bool.xor hslot
    (fun k l h i x ↦ hsep _ _ (hdiff k l h i) i x)
  refine ⟨d, C, by exact_mod_cast hd'.ne', fun k i x ↦ ?_⟩
  rw [hC, Fintype.sum_bool]
  cases k <;> cases i <;> simp [g, shift, pair, integral_window]

theorem exists_pair (hr : criticalRadius 5 < r) (hs : criticalRadius 5 < s) (hrs : r ≠ s) :
    Nonempty (Code (pair r s)) := by
  obtain ⟨_, C, _⟩ := exists_swapped hr hs hrs
  exact ⟨C⟩

theorem window_neg (r : ℝ) (x : ℂ) : window r (-x) = window r x := by
  by_cases h : seedThreshold 5 x ≤ r <;> simp [window, indicator, closedSublevel, h]

theorem window_mul (r s : ℝ) (x : ℂ) : window r x * window s x = window (min r s) x := by
  by_cases hr : seedThreshold 5 x ≤ r <;> by_cases hs : seedThreshold 5 x ≤ s <;>
    simp [window, indicator, closedSublevel, le_min_iff, hr, hs]

namespace Swapped

variable {C : Code (pair r s)} {t : ℂ} (h : Swapped C t)

include h

/-- A centered support in any sector misses every displaced support.
The windows are nested, so it suffices to test the larger one. -/
theorem no_overlap (i j : Bool) (x : ℂ) (hx : x ∈ closedSublevel (pair r s i)) :
    x - t ∉ closedSublevel (pair r s j) := by
  have hM := add_pos (area_pos (show criticalRadius 5 < r from C.above false))
    (area_pos (show criticalRadius 5 < s from C.above true))
  have aux (u : Bool) (ha : x ∈ closedSublevel (pair r s u))
      (hb : x - t ∈ closedSublevel (pair r s u)) : False := by
    have he := C.disjoint (!u) u (by cases u <;> decide) (!u) x
    have hs := congrArg (· ^ 2) he
    rw [mul_pow, h, h] at hs
    have hn : u ≠ !u := by cases u <;> decide
    simp [hn, window, ha, hb, hM.ne'] at hs
  intro hy
  rcases le_total (pair r s i) (pair r s j) with h' | h'
  · exact aux j (le_trans (show seedThreshold 5 x ≤ pair r s i from hx) h') hy
  · exact aux i hx (le_trans (show seedThreshold 5 (x - t) ≤ pair r s j from hy) h')

/-- With the sector revealed, an occupied origin identifies the logical letter. -/
theorem sector_reading (k i : Bool) :
    (∫ x, C.amp k i x ^ 2 * value (pair r s i) x 0) =
      if k = i then volume.real (closedSublevel (min r s)) /
        (volume.real (closedSublevel r) + volume.real (closedSublevel s)) else 0 := by
  simp_rw [h k i, value, zero_sub, window_neg, div_mul_eq_mul_div, integral_div]
  by_cases hk : k = i
  · have he : min (pair r s (!i)) (pair r s i) = min r s := by
      cases i <;> simp [pair, min_comm]
    simp_rw [ite_eq_left hk, sub_zero, window_mul, he, integral_window]
  · have he (x : ℂ) : window (pair r s (!i)) (x - t) * window (pair r s i) x = 0 := by
      by_cases hx : x ∈ closedSublevel (pair r s i)
      · simp [window, h.no_overlap i (!i) x hx]
      · simp [window, hx]
    simp_rw [ite_eq_right hk, he, integral_zero, zero_div]

theorem profile_zero :
    C.profile 0 = volume.real (closedSublevel (min r s)) /
      (volume.real (closedSublevel r) + volume.real (closedSublevel s)) := by
  rw [← C.reading 0 false, Fintype.sum_bool]
  simp [h.sector_reading]

/-- Both occupation outcomes have positive probability at the origin. -/
theorem profile_zero_mem : C.profile 0 ∈ Ioo (0 : ℝ) 1 := by
  have hr : criticalRadius 5 < r := C.above false
  have hs : criticalRadius 5 < s := C.above true
  have hM := add_pos (area_pos hr) (area_pos hs)
  rw [h.profile_zero]
  refine ⟨div_pos (area_pos (lt_min hr hs)) hM, (div_lt_one hM).mpr ?_⟩
  rcases le_total r s with h' | h'
  · rw [min_eq_left h']
    exact lt_add_of_pos_right _ (area_pos hs)
  · rw [min_eq_right h']
    exact lt_add_of_pos_left _ (area_pos hr)

end Swapped

end TDCSG.Physics.DiffuseWindow
