/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ChordReach
public import TDCSG.Family.ShiftWord
public import TDCSG.Family.Separation
import TDCSG.Physics.Exterior

/-!
# Membership observations along an actual word

A letter returns one bit, including the rim and centre in its disk. The next bit
is evaluated after the physical permutation, even when the current bit is false.
-/

@[expose] public section

open Metric Equiv TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Scan

variable {n : ℕ} {r : ℝ} {x y : ℂ} {w : List Letter} {l : Letter}

open Classical in
/-- The chronological membership record, with one bit per signed turn. -/
noncomputable def bits (n : ℕ) (r : ℝ) : List Letter → ℂ → List Bool
  | [], _ => []
  | l :: w, x => decide (x ∈ closedBall l.center r) :: bits n r w (l.perm n r x)

@[simp] theorem length_bits (n : ℕ) (r : ℝ) (w : List Letter) (x : ℂ) :
    (bits n r w x).length = w.length := by
  induction w generalizing x <;> simp [bits, *]

theorem bits_append (n : ℕ) (r : ℝ) (u v : List Letter) (x : ℂ) :
    bits n r (u ++ v) x = bits n r u x ++ bits n r v (applyWord n r u x) := by
  induction u generalizing x <;> simp [bits, applyWord, *]

theorem bits_append_eq {u v : List Letter} (h : bits n r (u ++ v) x = bits n r (u ++ v) y) :
    bits n r u x = bits n r u y ∧
      bits n r v (applyWord n r u x) = bits n r v (applyWord n r u y) := by
  rw [bits_append, bits_append] at h
  exact List.append_inj h (by simp)

theorem bits_cons_eq :
    bits n r (l :: w) x = bits n r (l :: w) y ↔
      (x ∈ closedBall l.center r ↔ y ∈ closedBall l.center r) ∧
      bits n r w (l.perm n r x) = bits n r w (l.perm n r y) := by
  classical
  simp [bits]

private theorem perm_inactive (h : x ∉ closedBall l.center r) : l.perm n r x = x := by
  have he : diskPerm n l.center r x = x := diskRotation_of_notMem h
  cases l
  · exact he
  · exact Perm.inv_eq_iff_eq.mpr he.symm
  · exact he
  · exact Perm.inv_eq_iff_eq.mpr he.symm

theorem dist_perm (n : ℕ) (h : x ∈ closedBall l.center r ↔ y ∈ closedBall l.center r) :
    dist (l.perm n r x) (l.perm n r y) = dist x y := by
  by_cases hx : x ∈ closedBall l.center r
  · rw [Letter.perm_apply_of_mem hx, Letter.perm_apply_of_mem (h.mp hx)]
    exact (Exterior.isometry_global n [l]).dist_eq _ _
  rw [perm_inactive hx, perm_inactive (h.not.mp hx)]

/-- Agreement up to any prefix preserves distance at its endpoint. -/
theorem dist_eq (h : bits n r w x = bits n r w y) :
    dist (applyWord n r w x) (applyWord n r w y) = dist x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨hm, he⟩ := bits_cons_eq.mp h
    exact (ih he).trans (dist_perm n hm)

/-- If every turn activates on one seed, a matching record forces the other
seed to follow the same unrestricted branch, including any centre hits. -/
theorem replay (hw : WordValid n r w x x) (h : bits n r w x = bits n r w y) :
    applyWord n r w y = globalWord n w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨hm, he⟩ := bits_cons_eq.mp h
    rw [Letter.perm_apply_of_mem hw.1, Letter.perm_apply_of_mem (hm.mp hw.1)] at he
    rw [applyWord, Letter.perm_apply_of_mem (hm.mp hw.1)]
    exact ih hw.2.2 he

/-- Matching all transported disk tests gives matching records on every word. -/
theorem bits_eq_of_signature (h : diskTestSignature n r x = diskTestSignature n r y)
    (w : List Letter) : bits n r w x = bits n r w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    have hc : l.center ∈ ({leftCenter, rightCenter} : Set ℂ) := by
      cases l <;> simp [Letter.center]
    refine bits_cons_eq.mpr ⟨Set.ext_iff.mp h (1, ⟨l.center, hc⟩), ih ?_⟩
    ext t
    exact Set.ext_iff.mp h (t.1 * ⟨_, l.perm_mem_GG n r⟩, t.2)

/-- Retrace every turn, including all inactive ones. -/
def undo (w : List Letter) : List Letter := w.reverse.map inverseLetter

@[simp] theorem length_undo (w : List Letter) : (undo w).length = w.length := by
  simp [undo]

@[simp] theorem apply_undo (n : ℕ) (r : ℝ) (w : List Letter) (x : ℂ) :
    applyWord n r (undo w) (applyWord n r w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have he : (inverseLetter l).perm n r = (l.perm n r)⁻¹ := by
      cases l <;> simp [inverseLetter, Letter.perm]
    rw [show undo (l :: w) = undo w ++ [inverseLetter l] by simp [undo], applyWord_append,
      applyWord, applyWord, applyWord, ih, he]
    exact (l.perm n r).symm_apply_apply x

/-- One fixed schedule of globally returning excursions. -/
def schedule (F : List (List Letter)) : List Letter := F.flatMap fun w ↦ w ++ undo w

@[simp] theorem apply_schedule (n : ℕ) (r : ℝ) (F : List (List Letter)) (x : ℂ) :
    applyWord n r (schedule F) x = x := by
  induction F with
  | nil => rfl
  | cons w F ih =>
    rw [show schedule (w :: F) = (w ++ undo w) ++ schedule F from rfl,
      applyWord_append, applyWord_append, apply_undo, ih]

theorem bits_of_schedule {F : List (List Letter)}
    (h : bits n r (schedule F) x = bits n r (schedule F) y)
    (hw : w ∈ F) : bits n r w x = bits n r w y := by
  induction F with
  | nil => contradiction
  | cons v F ih =>
    rw [show schedule (v :: F) = (v ++ undo v) ++ schedule F from rfl] at h
    obtain ⟨hv, ht⟩ := bits_append_eq h
    rcases List.mem_cons.mp hw with rfl | hm
    · exact (bits_append_eq hv).1
    apply ih _ hm
    simpa only [applyWord_append, apply_undo] using ht

end TDCSG.Scan

end
