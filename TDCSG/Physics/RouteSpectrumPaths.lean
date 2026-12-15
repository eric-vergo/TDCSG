/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumSearch

/-! # Every shortest route leaves a triple on the hexagon -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum.Hinge

open SpinMask LiftSpan

variable {w u : Word}

theorem run_edit (h : Edited 4 6 u w) : run u = run w := by
  induction h with
  | nil => rfl
  | @cons u w b j k hk _ ih =>
    funext i
    have hm : j ≡ k [ZMOD period b] := by cases b <;> simpa [period] using hk.symm
    simp only [run, ih, step_mod b hm]

theorem rightOnly_edit (h : Edited 4 6 u w) (i : Site) : rightOnly u i = rightOnly w i := by
  induction h with
  | nil => rfl
  | cons _ he ih => simp only [rightOnly, run_edit he, ih]

theorem total_edit (h : Edited 4 6 u w) : total u ≡ total w [ZMOD 6] := by
  induction h with
  | nil => exact Int.ModEq.rfl
  | @cons u w b j k hk _ ih =>
    rw [total, total]
    refine Int.ModEq.add ?_ ih
    cases b
    · exact Int.ModEq.rfl
    · simpa using hk.symm

private def normalize (w : Word) : Word := w.map fun (b, k) ↦ (b, k % period b)

private theorem normalized (w : Word) : Edited 4 6 w (normalize w) := by
  induction w with
  | nil => exact .nil
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    exact .cons (by cases b <;> simp [period, Int.ModEq]) ih

private def Minimal (w : Word) : Prop := ∀ u, run u = run w → w.length ≤ u.length

private theorem reduced (b : Bool) (k : ℤ) (hw : Minimal ((b, k) :: w)) :
    k % period b ∈ residues b := by
  have hn : k % period b ≠ 0 := by
    intro hz
    have hm : 0 ≡ k [ZMOD period b] := by simp [Int.ModEq, hz]
    have hs := hw w (by
      funext i
      simp only [run, ← step_mod b hm, step_pow b 0, zpow_zero, Equiv.Perm.one_apply])
    simp at hs
  cases b <;> simp [period, residues] at * <;> omega

private theorem trial (b : Bool) (k : ℤ) (hw : Minimal ((b, k) :: w)) (d : ℕ)
    (h : w.length + 1 ≤ d) : normalize ((b, k) :: w) ∈ trials d b := by
  induction w generalizing b k d with
  | nil =>
    cases d with
    | zero => simp at h
    | succ d =>
      rw [trials, List.mem_cons, List.mem_flatMap]
      refine .inr ⟨_, reduced b k hw, List.mem_map.mpr ⟨[], ?_, rfl⟩⟩
      cases d <;> exact List.mem_cons_self
  | cons c w ih =>
    obtain ⟨a, j⟩ := c
    have hab : a ≠ b := by
      rintro rfl
      have hs := hw ((a, k + j) :: w) (by
        funext i
        simp only [run, step_pow, zpow_add, Equiv.Perm.mul_apply])
      simp at hs
    have he : a = !b := by cases a <;> cases b <;> simp_all
    subst a
    cases d with
    | zero => simp at h
    | succ d =>
      rw [trials, List.mem_cons, List.mem_flatMap]
      refine .inr ⟨_, reduced b k hw, List.mem_map.mpr ⟨normalize _, ?_, rfl⟩⟩
      exact ih _ _ (fun u hu ↦ Nat.le_of_succ_le_succ
        (hw ((b, k) :: u) (by simp only [run, hu]))) d (Nat.le_of_succ_le_succ h)

private theorem split_trial (n : ℕ) (b : Bool) (h : w ∈ trials (n + 6) b) :
    w.take n ∈ trials n b ∧ w.drop n ∈ trials 6 (if Even n then b else !b) := by
  induction n generalizing b w with
  | zero => exact ⟨List.mem_cons_self, by simpa using h⟩
  | succ n ih =>
    rw [Nat.succ_add, trials, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨j, hj, hw⟩
    · simp only [List.take_nil, List.drop_nil]
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hp, hs⟩ := ih (!b) hv
    rw [List.take_succ_cons, List.drop_succ_cons, trials, List.mem_cons, List.mem_flatMap]
    refine ⟨.inr ⟨j, hj, List.mem_map.mpr ⟨_, hp, rfl⟩⟩, ?_⟩
    by_cases hn : Even n <;> simpa [hn, Nat.even_add_one] using hs

private theorem shortest_test (h : run w = target) (hm : Minimal w) (hl : w.length ≤ 11) :
    testRoute (normalize w) := by
  obtain ⟨b, hb⟩ : ∃ b, normalize w ∈ trials 11 b := by
    cases w with
    | nil => exact ⟨false, List.mem_cons_self⟩
    | cons c w =>
      obtain ⟨b, k⟩ := c
      exact ⟨b, trial b k hm 11 hl⟩
  obtain ⟨hp, hs⟩ := split_trial 5 b hb
  rw [ite_eq_right (by decide : ¬ Even 5)] at hs
  have hr := test_split hp hs (by rw [List.take_append_drop, ← run_edit (normalized w), h])
  rwa [List.take_append_drop] at hr

/-- A lower bound against arbitrary signed powers and all choices of centres. -/
theorem eleven (h : run w = target) : 11 ≤ w.length := by
  classical
  by_contra! hl
  let hit := fun n : ℕ ↦ ∃ v, run v = target ∧ v.length = n
  have H : ∃ n, hit n := ⟨_, w, h, rfl⟩
  obtain ⟨v, hv, he⟩ := Nat.find_spec H
  have hm : Minimal v := fun u hu ↦ he ▸ Nat.find_min' H (show hit u.length from
    ⟨_, hu.trans hv, rfl⟩)
  have hh := hm w (h.trans hv.symm)
  have ht := shortest_test hv hm (by omega)
  simp only [testRoute, Bool.and_eq_true, beq_iff_eq] at ht
  exact hl.not_ge (ht.1.1 ▸ ((normalized v).length.ge.trans hh))

/-- At least three nonjoint inputs see just the right powers, whose sum is a
multiple of six. Full-turn edits preserve the same triple. -/
theorem triple (h : run w = target) (hl : w.length = 11) :
    total w % 6 = 0 ∧ ∃ j, ∀ i, inside j i → rightOnly w i := by
  have hm : Minimal w := fun v hv ↦ hl ▸ eleven (hv.trans h)
  have ht := shortest_test h hm hl.le
  simp only [testRoute, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨j, hj⟩ := ht.2
  refine ⟨Eq.trans (total_edit (normalized w)) ht.1.2, j, fun i hi ↦ ?_⟩
  rw [rightOnly_edit (normalized w)]
  exact hj i hi

end TDCSG.Physics.RouteSpectrum.Hinge
end
