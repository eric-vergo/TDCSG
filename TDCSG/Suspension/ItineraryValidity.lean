/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Itinerary
public import TDCSG.Family.RepeatWord
import TDCSG.Family.WordCover
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Closed and strict realization of the selected itinerary

The word cost is strictly below the critical radius at all phases away from branch
endpoints. At any phase the actual prefix before a letter lies in its closed disk.
-/

@[expose] public section

open Metric Set
open scoped goldenRatio

namespace TDCSG.Suspension

open Continuation CriticalRadius.IntervalWalk Family

variable {n : ℕ} {r : ℝ} {w : List Letter} {x y z : ℂ}

/-- Every letter test has slack between distinct valid endpoints. -/
theorem cost_lt_of_openSegment (hr : 0 < r) (hw : WordValid n r w x y) (hne : x ≠ y)
    (hz : z ∈ openSegment ℝ x y) : wordCost n w z < r := by
  induction w generalizing x y z with
  | nil => exact hr
  | cons l w ih =>
    have hm := (strictConvex_closedBall ℝ l.center r).openSegment_subset hw.1 hw.2.1 hne hz
    rw [interior_closedBall' l.center r] at hm
    refine max_lt (mem_ball.mp hm)
      (ih hw.2.2 (fun h ↦ hne ((disks n).isometry l |>.injective <| h)) ?_)
    rw [openSegment_eq_image'] at hz ⊢
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, ht, (l.glob_affine n x y t).symm⟩

/-- A prefix ends at the same point for the actual and global actions. The next
letter's distance test is bounded by the whole word cost. -/
theorem prefix_test {u v : List Letter} {l : Letter}
    (hw : WordValid n r (u ++ l :: v) x x) :
    applyWord n r u x = globalWord n u x ∧
    dist (applyWord n r u x) l.center ≤ wordCost n (u ++ l :: v) x := by
  have he := applyWord_eq_globalWord_of_valid ((wordValid_append_iff u (l :: v) x).mp hw).1
  refine ⟨he, ?_⟩
  rw [he, wordCost, System.price_append, run_disks]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

namespace Branch

variable {a b d : ℝ} {v : ℂ} (B : Branch n v w a b d)
include B

theorem valid_at {t : ℝ} (ht : t ∈ Icc a b) :
    WordValid n (criticalRadius n) w (t • v) (t • v) := by
  apply wordValid_self_of_mem_segment B.valid
  have h := mem_image_of_mem (LinearMap.toSpanSingleton ℝ ℂ v).toAffineMap ht
  rw [← segment_eq_Icc (ht.1.trans ht.2), image_segment] at h
  exact h

theorem cost_lt (hr : 0 < criticalRadius n) (hv : v ≠ 0) {t : ℝ} (ht : t ∈ Ioo a b) :
    wordCost n w (t • v) < criticalRadius n := by
  have hab := ht.1.trans ht.2
  apply cost_lt_of_openSegment hr B.valid ((smul_left_injective ℝ hv).ne hab.ne)
  have h := mem_image_of_mem (LinearMap.toSpanSingleton ℝ ℂ v).toAffineMap ht
  rw [← openSegment_eq_Ioo hab, image_openSegment] at h
  exact h

end Branch

namespace Chord

variable (C : Chord n) {t : ℝ}

/-- The branch selection stays inside the half-open chord. -/
theorem next_mem (ht : t ∈ Ico (-C.half) C.half) :
    C.next t ∈ Ico (-C.half) C.half := by
  have h₁ := C.left_lt
  have h₂ := C.switch_lt
  have h₃ := C.cut_lt
  have h₄ := C.cut_eq
  unfold next
  split <;> constructor <;> linarith [ht.1, ht.2]

theorem valid (ht : t ∈ Ico (-C.half) C.half) :
    WordValid n (criticalRadius n) (C.word t) (C.point t) (C.point t) := by
  unfold word
  split
  next h => exact C.left.valid_at ⟨ht.1, h.le⟩
  next h =>
    split
    next k => exact C.middle.valid_at ⟨not_lt.mp h, k.le⟩
    next k => exact C.right.valid_at ⟨not_lt.mp k, ht.2.le⟩

theorem cost_le (ht : t ∈ Ico (-C.half) C.half) :
    wordCost n (C.word t) (C.point t) ≤ criticalRadius n :=
  (wordCost_le_iff C.radius_pos.le).mpr (C.valid ht)

/-- Phases in the three open branches. -/
def Regular (t : ℝ) : Prop := t ∈ Ioo (-C.half) C.half ∧ t ≠ 1 - φ ∧ t ≠ C.cut

theorem cost_lt (ht : C.Regular t) :
    wordCost n (C.word t) (C.point t) < criticalRadius n := by
  unfold word
  split
  next h => exact C.left.cost_lt C.radius_pos C.dir_ne ⟨ht.1.1, h⟩
  next h =>
    split
    next k =>
      exact C.middle.cost_lt C.radius_pos C.dir_ne ⟨lt_of_le_of_ne (not_lt.mp h) ht.2.1.symm, k⟩
    next k =>
      exact C.right.cost_lt C.radius_pos C.dir_ne
        ⟨lt_of_le_of_ne (not_lt.mp k) ht.2.2.symm, ht.1.2⟩

/-- Equality on all of ℂ, including points outside the disks of the actual word. -/
theorem globalWord_eq (t : ℝ) (z : ℂ) :
    globalWord n (C.word t) z = z + (C.point (C.next t) - C.point t) := by
  unfold word next point
  split
  next h => rw [C.left.translate, ite_eq_left (h.trans C.switch_lt), add_smul, add_sub_cancel_left]
  next =>
    split
    next h => rw [C.middle.translate, add_smul, add_sub_cancel_left]
    next =>
      rw [C.right.translate, add_sub_assoc, add_smul, add_sub_cancel_left]

theorem applyWord_eq (ht : t ∈ Ico (-C.half) C.half) :
    applyWord n (criticalRadius n) (C.word t) (C.point t) = C.point (C.next t) := by
  rw [applyWord_eq_globalWord_of_valid (C.valid ht), C.globalWord_eq, add_sub_cancel]

/-- Two distinct realizations of the same translation at the switch. -/
theorem switch :
    let p := C.point (1 - φ)
    C.first ≠ C.second ∧ WordValid n (criticalRadius n) C.first p p ∧
      WordValid n (criticalRadius n) C.second p p ∧
      globalWord n C.first = globalWord n C.second :=
  ⟨C.distinct, C.left.valid_at ⟨C.left_lt.le, le_rfl⟩,
    C.middle.valid_at ⟨le_rfl, C.switch_lt.le⟩,
    funext fun z ↦ (C.left.translate z).trans (C.middle.translate z).symm⟩

end Chord
end TDCSG.Suspension
end
