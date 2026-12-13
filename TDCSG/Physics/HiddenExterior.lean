/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.HiddenBridge
public import TDCSG.Physics.ExteriorProgram

/-!
# Two new test centres without a new exterior cut

At every radius at least `√(3 + φ)`, the word through the last perimeter test
has exactly the same all-active set as its extension by `b⁴ a`. The extension
tests two previously unvisited centres. Both closed disks lie in the union of
the preceding open disks.
-/

@[expose] public section

open TDCSG.Family TDCSG.Exterior
open scoped Real goldenRatio

namespace TDCSG.Five.Hidden

/-- Pairs of exponents for successive runs of the two generators. -/
abbrev Runs := List (ℕ × ℕ)

/-- The seven perimeter steps, in pairs of left and right run lengths. -/
def perimeter : List (ℕ × ℕ) :=
  [(1, 4), (2, 1), (4, 4), (2, 1), (4, 4), (3, 1), (3, 4)]

/-- Append the indicated pairs of runs to a word. -/
def program (w : List Letter) : Runs → List Letter
  | [] => w
  | (u, v) :: t => program (extend w u v) t

/-- Through the last left test on the perimeter. -/
def prefixWord := program [] perimeter ++ List.replicate 3 Letter.a

/-- Through the new right test, one switch before the common vertex. -/
def middleWord := prefixWord ++ List.replicate 4 Letter.b

/-- Through the test at the common vertex. -/
def fullWord := middleWord ++ [Letter.a]

/-- Place the initial left centre at the first corner. -/
noncomputable def origin : ℂ := -1 - (ray 0 + ray 1)

/-- Cyclotomic coordinates of the translated common vertex. -/
def offset := Cyc.left - (tip 0 + tip 1)

private theorem embed_offset : Cyc.embed offset = origin := by
  simp [offset, embed_tip, origin, show Cyc.embed Cyc.left = -1 by simp [Cyc.embed, Cyc.left]]

/-- The next pulled centre relative to the translated common vertex. -/
def test (w : List Letter) (l : Letter) : Cyc :=
  Cyc.pentagon.run (w.reverse.map inverseLetter) (Cyc.center l) - offset

private theorem pull_test (w : List Letter) (l : Letter) :
    pull 5 w l = origin + Cyc.embed (test w l) := by
  rw [test, Cyc.embed_sub, Cyc.pentagon_isSound.embed_run, Cyc.embed_center, embed_offset, pull]
  abel

/-- Left tests in traversal order, including the next test after the last pair. -/
def leftTests (w : List Letter) : Runs → List Cyc
  | [] => [test w .a]
  | (u, v) :: t => test w .a :: leftTests (extend w u v) t

/-- Intermediate right tests in traversal order. -/
def rightTests (w : List Letter) : Runs → List Cyc
  | [] => []
  | (u, v) :: t =>
    test (w ++ List.replicate u .a) .b :: rightTests (extend w u v) t

private theorem walls_program (w : List Letter) (t : Runs)
    (ht : ∀ p ∈ t, 0 < p.1 ∧ 0 < p.2) (x : ℂ) :
    x ∈ walls 5 (program w t ++ List.replicate 3 .a) ↔
      x ∈ walls 5 w ∨ ∃ p ∈ leftTests w t ++ rightTests w t, x = origin + Cyc.embed p := by
  induction t generalizing w with
  | nil =>
    rw [program, walls_block _ _ _ (by decide), pull_test]
    simp [leftTests, rightTests, or_comm]
  | cons p t ih =>
    obtain ⟨u, v⟩ := p
    obtain ⟨hu, hv⟩ := ht (u, v) (by simp)
    rw [program, ih _ (fun p hp => ht p (by simp [hp]))]
    simp only [extend, walls_block _ _ _ hv, walls_block _ _ _ hu, pull_test, Set.mem_insert_iff,
      leftTests, rightTests, List.mem_append, List.mem_cons, or_and_right, exists_or,
      exists_eq_left]
    simp only [or_assoc, or_comm, or_left_comm]

set_option maxRecDepth 4096 in
/-- The tests alternate along the prescribed walk. The two lists retain their order. -/
theorem trace :
    (leftTests [] perimeter).map Cyc.embed = rim ∧
    (rightTests [] perimeter).map Cyc.embed = bridges := by
  have a : leftTests [] perimeter =
      [tip 0 + tip 1, tip 1, tip 1 + tip 2, tip 2, tip 2 + tip 3,
        tip 3, tip 3 + tip 0, tip 0] := by decide
  have b : rightTests [] perimeter = [tip 1 + unitStep 0, unitStep 1, tip 2 + unitStep 1,
      unitStep 2, tip 3 + unitStep 2, tip 3 + unitStep 0, tip 0 + unitStep 3] := by decide
  rw [a, b]
  simp [rim, bridges, embed_tip, embed_unitStep]

/-- The complete set of tests through the last perimeter vertex. -/
theorem prefix_walls (x : ℂ) :
    x ∈ walls 5 prefixWord ↔ ∃ p ∈ rim ++ bridges, x = origin + p := by
  rw [prefixWord, walls_program _ _ (by
    simp only [perimeter, List.mem_cons, List.not_mem_nil]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | h) <;> first | contradiction | decide),
    ← trace.1, ← trace.2, ← List.map_append]
  simp only [walls_nil, Set.mem_empty_iff_false, false_or, List.mem_map]
  grind

set_option maxRecDepth 4096 in
/-- The final two centres in the translated coordinates. -/
theorem last_tests :
    pull 5 prefixWord .b = origin + 2 ∧ pull 5 middleWord .a = origin := by
  have a : test prefixWord .b = unitStep 0 := by decide
  have b : test middleWord .a = ⟨0, 0, 0, 0⟩ := by decide
  rw [pull_test, pull_test, a, b, embed_unitStep]
  simp [Cyc.embed]

/-- Both final centres are new, even among the intermediate tests. -/
theorem new_centres :
    pull 5 prefixWord .b ∉ walls 5 prefixWord ∧ pull 5 middleWord .a ∉ walls 5 middleWord := by
  have h := List.disjoint_of_nodup_append simple
  rw [middleWord, walls_block _ _ _ (by decide), ← middleWord, last_tests.1, last_tests.2,
    Set.mem_insert_iff, prefix_walls, prefix_walls]
  simp [List.Disjoint] at h ⊢
  grind

/-- Both last closed disks lie in the union of earlier open disks. -/
theorem strict_cover {r : ℝ} (hr : √(3 + φ) ≤ r) {x : ℂ}
    (hx : dist x (pull 5 prefixWord .b) ≤ r ∨ dist x (pull 5 middleWord .a) ≤ r) :
    ∃ c ∈ walls 5 prefixWord, dist x c < r := by
  rw [last_tests.1, last_tests.2, dist_eq_norm, dist_eq_norm, ← sub_sub] at hx
  suffices ∃ p ∈ rim ++ bridges, ‖x - origin - p‖ < r by
    obtain ⟨p, hp, hd⟩ := this
    exact ⟨_, (prefix_walls _).mpr ⟨p, hp, rfl⟩, by rwa [dist_eq_norm, ← sub_sub]⟩
  rcases hx with h | h
  · exact bridge_covered hr h
  rcases covered hr h with h | ⟨j, hj, h⟩
  · exact ⟨_, by simp [rim], h⟩
  · exact ⟨ray j, by interval_cases j <;> simp [rim], h⟩

/-- Neither new circle can touch the closure of the earlier all-active branch. -/
theorem no_contact {r : ℝ} (hr : √(3 + φ) ≤ r) {x : ℂ}
    (hx : x ∈ closure {y | Active 5 r prefixWord y}) :
    r < dist x (pull 5 prefixWord .b) ∧ r < dist x (pull 5 middleWord .a) := by
  by_contra! h
  have h' : dist x (pull 5 prefixWord .b) ≤ r ∨ dist x (pull 5 middleWord .a) ≤ r :=
    or_iff_not_imp_left.mpr fun h₁ => h (lt_of_not_ge h₁)
  obtain ⟨c, hc, hd⟩ := strict_cover hr h'
  apply hd.not_ge
  exact closure_minimal (s := {y | Active 5 r prefixWord y}) (t := {y | r ≤ dist y c})
    (fun _ hy => (active_iff.mp hy c hc).le)
    (isClosed_le continuous_const (continuous_id.dist continuous_const)) hx

/-- The entire final edge after its starting test adds no cut to the all-active set. -/
theorem no_new_cut {r : ℝ} (hr : √(3 + φ) ≤ r) (x : ℂ) :
    Active 5 r fullWord x ↔ Active 5 r prefixWord x := by
  rw [active_iff, active_iff, fullWord, walls_snoc, middleWord,
    walls_block _ _ _ (by decide), ← middleWord, Set.forall_mem_insert, Set.forall_mem_insert]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · by_contra! hn
    obtain ⟨c, hc, hd⟩ := strict_cover hr (.inr hn)
    exact (h c hc).not_ge hd.le
  · by_contra! hn
    obtain ⟨c, hc, hd⟩ := strict_cover hr (.inl hn)
    exact (h c hc).not_ge hd.le

end TDCSG.Five.Hidden
