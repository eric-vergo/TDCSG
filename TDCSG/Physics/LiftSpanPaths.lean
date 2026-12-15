/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftSpanBasic
public import TDCSG.Physics.LiftSpanSquare

/-! # Two positional minima on the seven-site register -/

@[expose] public section

namespace TDCSG.Physics.LiftSpan.Square

open SpinMask

/-- The right-hand three-cycle through the joint. -/
def cycle : Site → Site := ![5, 1, 2, 3, 4, 6, 0]

/-- Three ways to move the joint through one temporary left site. -/
def route (j : Fin 3) : Word :=
  let k : ℤ := ![1, 2, -1] j
  [(false, k), (true, -1), (false, -k), (true, -1), (false, k), (true, 2), (false, -k)]

/-- A six-block shortest word moving all seven labels. -/
def control : Word := [(true, 1), (false, 2), (true, 2), (false, -1), (true, -1), (false, 2)]

theorem run_edit {u w : Word} (h : Edited 4 4 u w) : run u = run w := by
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    funext i
    simp only [run, ih, step_mod _ (show _ ≡ _ [ZMOD 4] from by simpa using hk.symm)]

/-- Exponents in the range zero to three, preserving the disk choices. -/
def normalize (w : Word) : Word := w.map fun (b, k) ↦ (b, k % 4)

theorem edit_normalize (w : Word) : Edited 4 4 w (normalize w) := by
  induction w with
  | nil => exact .nil
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    exact .cons (by simp [Int.ModEq]) ih

private def words : ℕ → Bool → List Word
  | 0, _ => [[]]
  | n + 1, b => [1, 2, 3].flatMap fun j ↦ (words n (!b)).map ((b, j) :: ·)

private def Minimal (w : Word) : Prop := ∀ u, run u = run w → w.length ≤ u.length

private theorem minimal_tail (b : Bool) (k : ℤ) (w : Word) (h : Minimal ((b, k) :: w)) :
    Minimal w := by
  intro u hu
  exact Nat.le_of_succ_le_succ (h ((b, k) :: u) (by simp only [run, hu]))

private theorem minimal_nonzero (b : Bool) (k : ℤ) (w : Word) (h : Minimal ((b, k) :: w)) :
    k % 4 ∈ ([1, 2, 3] : List ℤ) := by
  have hk : k % 4 ≠ 0 := by
    intro he
    have hm : 0 ≡ k [ZMOD 4] := by simp [Int.ModEq, he]
    have hshort := h w (by
      funext i
      simp only [run, ← step_mod b hm, step_pow b 0, zpow_zero, Equiv.Perm.one_apply])
    simp at hshort
  simp
  omega

private theorem minimal_normal (b : Bool) (k : ℤ) (w : Word) (h : Minimal ((b, k) :: w)) :
    normalize ((b, k) :: w) ∈ words (w.length + 1) b := by
  induction w generalizing b k with
  | nil =>
    rw [words, List.mem_flatMap]
    exact ⟨k % 4, minimal_nonzero b k _ h, List.mem_map.mpr ⟨[], List.mem_cons_self, rfl⟩⟩
  | cons c w ih =>
    rw [words, List.mem_flatMap]
    refine ⟨k % 4, minimal_nonzero b k _ h, List.mem_map.mpr ⟨normalize _, ?_, rfl⟩⟩
    obtain ⟨a, j⟩ := c
    have hab : a ≠ b := by
      rintro rfl
      have hshort := h ((a, k + j) :: w) (by
        funext i
        simp only [run, step_pow, zpow_add, Equiv.Perm.mul_apply])
      simp at hshort
    have he : a = !b := by cases a <;> cases b <;> simp_all
    subst a
    exact ih (!b) j (minimal_tail b k _ h)

private def trials (n : ℕ) : List Word :=
  (List.range (n + 1)).flatMap fun d ↦ words d false ++ words d true

/-- Testing alternating positive residues up to a given bound suffices.
Equality of lengths certifies that no disk choice was changed. -/
private theorem find_trial (w : Word) (n : ℕ) (hw : w.length ≤ n) :
    ∃ v ∈ trials n, run v = run w ∧ v.length ≤ w.length ∧
      (w.length = v.length → Edited 4 4 w v) := by
  classical
  let hit (m : ℕ) : Prop := ∃ u, run u = run w ∧ u.length = m
  have hex : ∃ m, hit m := ⟨_, w, rfl, rfl⟩
  have hm := Nat.find_min' hex (show hit w.length from ⟨w, rfl, rfl⟩)
  have hmin (u : Word) (hu : run u = run w) : Nat.find hex ≤ u.length :=
    Nat.find_min' hex (show hit u.length from ⟨u, hu, rfl⟩)
  have hnorm (u : Word) (hu : run u = run w) (he : u.length = Nat.find hex) :
      normalize u ∈ trials n := by
    have h : Minimal u := fun v hv ↦ he ▸ hmin v (hv.trans hu)
    rw [trials, List.mem_flatMap]
    refine ⟨u.length, List.mem_range.mpr (by omega), List.mem_append.mpr ?_⟩
    cases u with
    | nil => exact .inl List.mem_cons_self
    | cons c u =>
      obtain ⟨b, k⟩ := c
      cases b
      · exact .inl (minimal_normal _ _ _ h)
      · exact .inr (minimal_normal _ _ _ h)
  by_cases he : w.length = Nat.find hex
  · have hedit := edit_normalize w
    exact ⟨_, hnorm w rfl he, (run_edit hedit).symm, hedit.length.ge, fun _ ↦ hedit⟩
  obtain ⟨u, hu, heu⟩ := Nat.find_spec hex
  have hedit := edit_normalize u
  exact ⟨_, hnorm u hu heu, (run_edit hedit).symm.trans hu,
    by rw [← hedit.length, heu]; exact hm,
    fun h ↦ (he (h.trans (hedit.length.symm.trans heu))).elim⟩

theorem run_route (j : Fin 3) : run (route j) = cycle := by
  funext i
  revert j i
  decide +kernel

private def hitCycle (w : Word) : Bool :=
  run w 0 == 5 && run w 5 == 6 && run w 6 == 0 && run w 1 == 1 &&
    run w 2 == 2 && run w 3 == 3 && run w 4 == 4

private def hitControl (w : Word) : Bool :=
  run w 0 == 3 && run w 1 == 4 && run w 2 == 5 && run w 3 == 6 &&
    run w 4 == 1 && run w 5 == 0 && run w 6 == 2

private theorem trials_cycle : (trials 7).filter hitCycle =
    [normalize (route 0), normalize (route 1), normalize (route 2)] := by
  decide +kernel

/-- All shortest solutions, allowing arbitrary signed powers. -/
theorem shortest_iff (w : Word) :
    run w = cycle ∧ w.length ≤ 7 ↔ ∃ j, Edited 4 4 w (route j) := by
  constructor
  · rintro ⟨h, hw⟩
    obtain ⟨v, hv, he, hl, hd⟩ := find_trial w 7 hw
    have ht : v ∈ (trials 7).filter hitCycle :=
      List.mem_filter.mpr ⟨hv, by rw [hitCycle, he, h]; decide⟩
    rw [trials_cycle] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨0, (hd (le_antisymm hw hl)).trans (edit_normalize _).symm⟩
    · exact ⟨1, (hd (le_antisymm hw hl)).trans (edit_normalize _).symm⟩
    · exact ⟨2, (hd (le_antisymm hw hl)).trans (edit_normalize _).symm⟩
  rintro ⟨j, h⟩
  exact ⟨(run_edit h).trans (run_route j), h.length.le⟩

theorem seven (w : Word) (h : run w = cycle) : 7 ≤ w.length := by
  by_contra! hw
  obtain ⟨j, hj⟩ := (shortest_iff w).mp ⟨h, hw.le⟩
  exact hw.not_ge hj.length.ge

/-- A different permutation with a six-block minimum. -/
theorem six (w : Word) (h : run w = run control) : control.length ≤ w.length := by
  by_contra! hw
  change w.length < 6 at hw
  obtain ⟨v, hv, he, -⟩ := find_trial w 5 (by omega)
  have ht : v ∈ (trials 5).filter hitControl :=
    List.mem_filter.mpr ⟨hv, by rw [hitControl, he, h]; decide⟩
  rw [show (trials 5).filter hitControl = [] by decide +kernel] at ht
  exact List.not_mem_nil ht

end TDCSG.Physics.LiftSpan.Square
end
