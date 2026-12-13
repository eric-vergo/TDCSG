/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Path
public import TDCSG.Walls.BranchArc
import TDCSG.Walls.WindowLimit

/-!
# Counting switches on unrestricted activation histories

A change of disk costs one, independently of the sense of rotation and of
whether the physical step moves the point. In the frame of the kept letters,
each switch adds one signed basis vector to the normalized displacement.
-/

@[expose] public section

open Set Metric TDCSG.Family TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Exterior

/-- The disk index, zero at the left and one at the right. -/
def diskIndex : Letter → ℤ
  | .a | .aInv => 0
  | .b | .bInv => 1

/-- Cost of passing from one disk test to the next. -/
def changes (l k : Letter) := (diskIndex k - diskIndex l).natAbs

/-- Count changes given the letter that preceded this list. -/
def afterLetter (l : Letter) : List Letter → ℕ
  | [] => 0
  | k :: w => changes l k + afterLetter k w

/-- Number of adjacent letters with different centres. Either initial disk is free. -/
def switches : List Letter → ℕ
  | [] => 0
  | l :: w => afterLetter l w

/-- A single physical word has infinitely many discontinuities on this circle. -/
def Observable (r : ℝ) (m : ℕ) (c : ℂ) : Prop :=
  ∃ w, switches w ≤ 2 * m ∧ {x | dist x c = r ∧ ¬ ContinuousAt (run 5 r w) x}.Infinite

-- Observable r m c ↔ ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧
--   (c = -1 + 2 * proj a ∨ c = -(-1 + 2 * proj a)), whenever 0 < r.

open Branch

private theorem side_cases (l : Letter) :
    diskIndex l = 0 ∧ l.center = -1 ∨ diskIndex l = 1 ∧ l.center = 1 := by
  cases l <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩

private theorem pull_advance (u : List Letter) (l : Letter) (b : Bool) :
    pull 5 (advance u l b) l = pull 5 u l := by
  cases b
  · rfl
  · change pull 5 (u ++ List.replicate 1 l) l = _
    rw [pull_block, sub_self, mul_zero, add_zero]
    rfl

private theorem shift_label (u : List Letter) (l k : Letter) :
    ∃ a : Label, weight a = diskIndex k - diskIndex l ∧ switchLength a = changes l k ∧
      pull 5 u k = pull 5 u l + 2 * proj a := by
  obtain ⟨i, hi⟩ := pull_forward_run u 0 .a .b (.inl rfl)
  simp only [List.replicate_zero, List.append_nil] at hi
  have he : pull 5 u .b = pull 5 u .a + 2 * dir i := by
    simp only [Letter.center, leftCenter, rightCenter] at hi
    linear_combination hi
  have hl (j : Letter) : diskIndex j = 0 ∧ pull 5 u j = pull 5 u .a ∨
      diskIndex j = 1 ∧ pull 5 u j = pull 5 u .b := by
    cases j <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  rcases hl l with ⟨h, p⟩ | ⟨h, p⟩ <;> rcases hl k with ⟨g, q⟩ | ⟨g, q⟩
  · exact ⟨0, by simp [g, h], by simp [changes, g, h], by simp [p, q]⟩
  · exact ⟨basis i, by simp [g, h], by simp [changes, g, h], by rw [p, q, he, proj_basis]⟩
  · refine ⟨-basis i, by simp [g, h], by simp [changes, g, h], ?_⟩
    rw [p, q, he, map_neg, proj_basis]
    ring
  · exact ⟨0, by simp [g, h], by simp [changes, g, h], by simp [p, q]⟩

private theorem test_label (u w : List Letter) (l : Letter) (v : List Bool) (d : ℂ × Bool)
    (hd : d ∈ tests 5 u (l :: w) v) :
    ∃ (k : Letter) (a : Label), weight a = diskIndex k - diskIndex l ∧
      switchLength a ≤ afterLetter l w ∧ d.1 = pull 5 u l + 2 * proj a := by
  induction w generalizing u l v with
  | nil =>
    cases v with
    | nil => simp [tests] at hd
    | cons b v =>
      simp only [tests, List.mem_singleton] at hd
      exact ⟨l, 0, by simp, by simp, by simp [hd]⟩
  | cons j w ih =>
    cases v with
    | nil => simp [tests] at hd
    | cons b v =>
      rw [tests, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨l, 0, by simp, by simp, by simp⟩
      obtain ⟨k, a, ha, hc, he⟩ := ih _ j _ hd
      obtain ⟨t, ht, htc, hte⟩ := shift_label (advance u l b) l j
      refine ⟨k, t + a, by rw [map_add, ht, ha]; ring, ?_, ?_⟩
      · exact (switchLength_add_le t a).trans (Nat.add_le_add htc.le hc)
      · rw [he, hte, pull_advance, map_add]
        ring

private theorem even_budget {a : Label} {m : ℕ} (ha : weight a = 0)
    (h : switchLength a ≤ 2 * m + 1) : switchLength a ≤ 2 * m := by
  obtain ⟨n, hn⟩ := switchLength_even ha
  omega

/-- Any possible history, including an unrealizable one, respects the same budget. -/
theorem label_of_mem_centres {m : ℕ} {w : List Letter} {c : ℂ}
    (hw : switches w ≤ 2 * m) (hc : c ∈ centres 5 w) :
    ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧
      (c = -1 + 2 * proj a ∨ c = -(-1 + 2 * proj a)) := by
  obtain ⟨v, -, d, hd, rfl⟩ := mem_iUnion₂.mp hc
  cases w with
  | nil => simp [tests] at hd
  | cons l w =>
    obtain ⟨k, a, ha, hb, he⟩ := test_label [] w l v d hd
    have hl := hb.trans hw
    change d.1 = l.center + 2 * proj a at he
    rcases side_cases l with ⟨h, p⟩ | ⟨h, p⟩ <;>
      rcases side_cases k with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [h, g] at ha <;> rw [p] at he
    · exact ⟨a, by simpa using ha, hl, .inl he⟩
    · have hz : weight (basis 0 - a) = 0 := by simp [ha]
      refine ⟨_, hz, even_budget hz ?_, .inr ?_⟩
      · have ht := switchLength_add_le (basis 0) (-a)
        rw [← sub_eq_add_neg, switchLength_basis, switchLength_neg] at ht
        omega
      · rw [he, map_sub, proj_basis, dir_zero]
        ring
    · have hz : weight (basis 0 + a) = 0 := by simp [ha]
      refine ⟨_, hz, even_budget hz ?_, .inl ?_⟩
      · have ht := switchLength_add_le (basis 0) a
        rw [switchLength_basis] at ht
        omega
      · rw [he, map_add, proj_basis, dir_zero]
        ring
    · exact ⟨-a, by simp [ha], by simpa using hl, .inr (by rw [he, map_neg]; ring)⟩

/-- An infinite trace of discontinuities identifies a centre of a test circle. -/
theorem mem_centres_of_infinite {n : ℕ} {w : List Letter} {c : ℂ} {r : ℝ}
    (h : {x | dist x c = r ∧ ¬ ContinuousAt (run n r w) x}.Infinite) :
    c ∈ centres n w := by
  by_contra hc
  have hf : (⋃ a ∈ centres n w, sphere c r ∩ sphere a r).Finite :=
    (finite_centres n w).biUnion fun a ha ↦ finite_crossing (by rintro rfl; contradiction) r
  apply h
  apply hf.subset
  rintro x ⟨hx, hd⟩
  by_contra hn
  exact hd (continuousAt_off_walls fun a ha he ↦ hn (mem_biUnion ha ⟨hx, he⟩))

theorem Observable.exists_label {r : ℝ} {m : ℕ} {c : ℂ} (h : Observable r m c) :
    ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧
      (c = -1 + 2 * proj a ∨ c = -(-1 + 2 * proj a)) := by
  obtain ⟨w, hw, hi⟩ := h
  exact label_of_mem_centres hw (mem_centres_of_infinite hi)

end TDCSG.Exterior

end
