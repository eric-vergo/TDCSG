/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.EdgeTranscriptBasic
import TDCSG.DiskUnion

/-!
# A translation branch from swapping the two disks
-/

@[expose] public section

open Metric Equiv TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Scan.SwapTranscript

variable {n : ℕ} {r : ℝ} {x y : ℂ} {w : List Letter}

/-- Exchange the center of one signed turn. -/
def swapLetter : Letter → Letter
  | .a => .b
  | .aInv => .bInv
  | .b => .a
  | .bInv => .aInv

/-- Swap disk centers in a signed word, preserving the sign of every turn. -/
def swap (w : List Letter) : List Letter := w.map swapLetter

@[simp] theorem length_swap (w : List Letter) : (swap w).length = w.length := List.length_map ..

private theorem center_swap (l : Letter) : (swapLetter l).center = -l.center := by
  cases l <;> norm_num [swapLetter, Letter.center, leftCenter, rightCenter]

private theorem factor_swap (l : Letter) : (swapLetter l).factor n = l.factor n := by
  cases l <;> rfl

private theorem mem_swap (l : Letter) :
    -x ∈ closedBall (swapLetter l).center r ↔ x ∈ closedBall l.center r := by
  rw [center_swap, mem_closedBall, dist_neg_neg, ← mem_closedBall]

private theorem perm_inactive {l : Letter} (h : x ∉ closedBall l.center r) :
    l.perm n r x = x := by
  have he : diskPerm n l.center r x = x := diskRotation_of_notMem h
  cases l
  · exact he
  · exact Perm.inv_eq_iff_eq.mpr he.symm
  · exact he
  · exact Perm.inv_eq_iff_eq.mpr he.symm

private theorem perm_swap (l : Letter) : (swapLetter l).perm n r (-x) = -(l.perm n r x) := by
  by_cases h : x ∈ closedBall l.center r
  · rw [Letter.perm_apply_of_mem h, Letter.perm_apply_of_mem ((mem_swap l).2 h)]
    simp only [Letter.glob, center_swap, factor_swap]
    ring
  rw [perm_inactive h, perm_inactive ((mem_swap l).not.mpr h)]

/-- Simultaneous center swap and seed negation preserve the full record. -/
theorem bits_swap_neg (w : List Letter) (x : ℂ) : bits n r (swap w) (-x) = bits n r w x := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    change bits n r (swapLetter l :: swap w) (-x) = bits n r (l :: w) x
    simp only [bits, perm_swap, ih, mem_swap]

open Classical in
private noncomputable def active (n : ℕ) (r : ℝ) : List Letter → ℂ → List Letter
  | [], _ => []
  | l :: w, x =>
    if x ∈ closedBall l.center r then l :: active n r w (l.perm n r x)
    else active n r w (l.perm n r x)

private theorem active_append (u v : List Letter) (x : ℂ) :
    active n r (u ++ v) x = active n r u x ++ active n r v (applyWord n r u x) := by
  classical
  induction u generalizing x with
  | nil => rfl
  | cons l u ih =>
    by_cases h : x ∈ closedBall l.center r <;> simp [active, applyWord, h, ih]

private theorem active_swap (w : List Letter) (x : ℂ) :
    active n r (swap w) (-x) = swap (active n r w x) := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    change active n r (swapLetter l :: swap w) (-x) = swap (active n r (l :: w) x)
    simp only [active, mem_swap, perm_swap, ih]
    split <;> rfl

private theorem active_eq (h : bits n r w x = bits n r w y) : active n r w x = active n r w y := by
  classical
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨hm, ht⟩ := bits_cons_eq.mp h
    simp only [active, hm, ih ht]

private theorem applyWord_eq_global_active (w : List Letter) (x : ℂ) :
    applyWord n r w x = globalWord n (active n r w x) x := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [applyWord, ih]
    by_cases h : x ∈ closedBall l.center r
    · simp only [active, h, ite_true, globalWord, Letter.perm_apply_of_mem h]
    · simp only [active, h, ite_false, perm_inactive (n := n) h]

private theorem mem_after_inv (l : Letter) :
    l.perm n r x ∈ closedBall (inverseLetter l).center r ↔ x ∈ closedBall l.center r := by
  have he : (inverseLetter l).center = l.center := by cases l <;> rfl
  rw [he]
  by_cases h : x ∈ closedBall l.center r
  · rw [Letter.perm_apply_of_mem h, mem_closedBall, l.dist_glob, ← mem_closedBall]
  · rw [perm_inactive h]

private theorem active_undo (w : List Letter) (x : ℂ) :
    active n r (undo w) (applyWord n r w x) = undo (active n r w x) := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [show undo (l :: w) = undo w ++ [inverseLetter l] by simp [undo], active_append,
      applyWord, apply_undo, ih]
    simp only [active, mem_after_inv, active]
    by_cases h : x ∈ closedBall l.center r <;> simp [h, undo]

private theorem undo_undo (w : List Letter) : undo (undo w) = w := by
  have he (l : Letter) : inverseLetter (inverseLetter l) = l := by cases l <;> rfl
  simp [undo, List.map_reverse, List.map_map, Function.comp_def, he]

private theorem globalWord_sub_eq (w : List Letter) {a b c d : ℂ} (h : a - b = c - d) :
    globalWord n w a - globalWord n w b = globalWord n w c - globalWord n w d := by
  induction w generalizing a b c d with
  | nil => exact h
  | cons l w ih =>
    apply ih
    simp only [Letter.glob]
    linear_combination l.factor n * h

private theorem globalWord_swap_diff (w : List Letter) (x y : ℂ) :
    globalWord n (swap w) x - globalWord n (swap w) y = globalWord n w x - globalWord n w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    change globalWord n (swap w) ((swapLetter l).glob n x) -
      globalWord n (swap w) ((swapLetter l).glob n y) = _
    rw [ih]
    apply globalWord_sub_eq
    simp only [Letter.glob, factor_swap]
    ring

private theorem globalWord_swap_neg (w : List Letter) (x : ℂ) :
    globalWord n (swap w) (-x) = -globalWord n w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have h : (swapLetter l).glob n (-x) = -(l.glob n x) := by
      simp only [Letter.glob, center_swap, factor_swap]
      ring
    change globalWord n (swap w) ((swapLetter l).glob n (-x)) = _
    rw [h, ih, globalWord]

/-- Retrace a route from zero, then take the same route with centers swapped. -/
def crossing (w : List Letter) : List Letter := undo w ++ swap w

@[simp] theorem length_crossing (w : List Letter) : (crossing w).length = 2 * w.length := by
  simp [crossing, two_mul]

/-- The branch of the crossing word at the arrival z is translation by -2z,
including when the original route has inactive turns. -/
theorem crossing_translation {z : ℂ} (hz : applyWord n r w 0 = z)
    (h : bits n r (crossing w) z = bits n r (crossing w) y) :
    applyWord n r (crossing w) y = y - 2 * z := by
  let v := active n r w 0
  have hv : globalWord n v 0 = z := (applyWord_eq_global_active w 0).symm.trans hz
  have hc : active n r (crossing w) z = undo v ++ swap v := by
    have hs := active_swap (n := n) (r := r) w 0
    rw [neg_zero] at hs
    rw [crossing, active_append, ← hz, apply_undo, active_undo, hs]
  rw [applyWord_eq_global_active, ← active_eq h, hc, globalWord_append]
  have hb := globalWord_swap_diff (n := n) v (globalWord n (undo v) y) 0
  have hswap : globalWord n (swap v) 0 = -z := by
    simpa only [neg_zero, hv] using globalWord_swap_neg (n := n) v 0
  have hreturn : globalWord n v (globalWord n (undo v) y) = y := by
    have he := globalWord_reverse_inverse n (undo v) y
    change globalWord n (undo (undo v)) (globalWord n (undo v) y) = y at he
    simpa only [undo_undo] using he
  rw [hswap, hv, hreturn] at hb
  linear_combination hb

end TDCSG.Scan.SwapTranscript

end
