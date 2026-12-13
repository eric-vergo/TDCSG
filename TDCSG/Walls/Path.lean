/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ExteriorProgram
public import TDCSG.Walls.SwitchLength
import TDCSG.Physics.Cloud

/-!
# Run budgets for fivefold exterior test centres

The reachable left centres after at most `m` complete pairs of positive forward runs
are precisely the points `-1 + 2 * proj a` with `weight a = 0` and
`switchLength a ≤ 2 * m`. The realizing runs can be chosen with lengths at most five.
The converse applies to arbitrarily long positive runs.
-/

@[expose] public section

open TDCSG.Family TDCSG.Five TDCSG.Five.Label Set

namespace TDCSG.Exterior

/-- Append successive pairs of nonempty left and right runs. The predicate on run
lengths can impose a bound on the constructed word. The next left test is separate
from these runs. -/
inductive RunPairs (allowed : ℕ → Prop) (start : List Letter) : ℕ → List Letter → Prop
  | zero : RunPairs allowed start 0 start
  | snoc {m : ℕ} {w : List Letter} {u v : ℕ} (previous : RunPairs allowed start m w)
      (hu : 0 < u) (hv : 0 < v) (bu : allowed u) (bv : allowed v) :
      RunPairs allowed start (m + 1) (extend w u v)

-- For every starting word w and positive run lengths u and v, the intermediate test
-- lies at pull 5 w .a + 2 * dir i and the next left test differs by 2 * (dir i - dir j).
-- Every sum-zero label can be realized after precisely half its switch length in pairs.

private theorem five_zeta : Exterior.zeta 5 = Five.zeta := by
  simp [Exterior.zeta, Letter.factor, Five.zeta]

/-- Pulling the opposite centre back through a forward run selects one of the five
directions in the starting frame. -/
theorem pull_forward_run (w : List Letter) (u : ℕ) (l m : Letter)
    (hl : l = .a ∨ l = .b) :
    ∃ i : Fin 5, pull 5 (w ++ List.replicate u l) m =
      pull 5 w l + dir i * (m.center - l.center) := by
  obtain ⟨k, x, _, h⟩ := globalWord_form (w.reverse.map inverseLetter)
  have hf : (inverseLetter l).factor 5 = Five.zeta := by
    rw [← five_zeta]
    rcases hl with rfl | rfl <;> rfl
  refine ⟨⟨(k + u) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [pull_block, pull, h, h, hf, dir, zeta_pow_mod, pow_add]
  ring

/-- Any pair of forward runs has two successive unit changes in the normalized
label, with the right test between them. -/
theorem pull_extend (w : List Letter) (u v : ℕ) :
    ∃ i j : Fin 5,
      pull 5 (w ++ List.replicate u .a) .b = pull 5 w .a + 2 * dir i ∧
      pull 5 (extend w u v) .a = pull 5 w .a + 2 * (dir i - dir j) := by
  obtain ⟨i, hi⟩ := pull_forward_run w u .a .b (.inl rfl)
  obtain ⟨j, hj⟩ := pull_forward_run (w ++ List.replicate u .a) v .b .a (.inr rfl)
  simp only [Letter.center, leftCenter, rightCenter] at hi hj
  have he : pull 5 (w ++ List.replicate u .a) .b = pull 5 w .a + 2 * dir i := by
    linear_combination hi
  refine ⟨i, j, he, ?_⟩
  rw [extend, hj, he]
  ring

/-- The displacement of any literal paired-run word has switch length at most its
number of runs. -/
theorem RunPairs.exists_label {allowed : ℕ → Prop} {start w : List Letter} {m : ℕ}
    (h : RunPairs allowed start m w) :
    ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧
      pull 5 w .a = pull 5 start .a + 2 * proj a := by
  induction h with
  | zero => exact ⟨0, map_zero _, by simp, by simp⟩
  | @snoc m w u v _ _ _ _ _ ih =>
    obtain ⟨a, ha, hc, he⟩ := ih
    obtain ⟨i, j, _, hp⟩ := pull_extend w u v
    refine ⟨a + (basis i - basis j), by simp [ha], ?_, ?_⟩
    · have hb := switchLength_add_le (basis i) (-basis j)
      rw [← sub_eq_add_neg] at hb
      simp only [switchLength_neg, switchLength_basis] at hb
      have hd := switchLength_add_le a (basis i - basis j)
      omega
    · rw [hp, he, map_add, map_sub, proj_basis, proj_basis]
      ring

private theorem exists_pos_coord {a : Label} (hw : weight a = 0) (hne : a ≠ 0) :
    ∃ i, 0 < a i := by
  by_contra! h
  apply hne
  funext i
  have hi := Finset.single_le_sum (f := fun j ↦ -a j)
    (fun j _ ↦ neg_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib, ← weight_apply, hw, neg_zero] at hi
  exact le_antisymm (h i) (neg_nonpos.mp hi)

private theorem switchLength_peel {a : Label} {i j : Fin 5} (hi : 0 < a i)
    (hj : a j < 0) :
    switchLength (a - (basis i - basis j)) + 2 = switchLength a := by
  have hij : i ≠ j := by rintro rfl; omega
  have hcoord (k : Fin 5) :
      (a k - (basis i - basis j) k).natAbs + (if k = i then 1 else 0) +
        (if k = j then 1 else 0) = (a k).natAbs := by
    rw [Pi.sub_apply, basis_apply, basis_apply]
    by_cases hki : k = i
    · subst k
      simp [hij]
      omega
    · by_cases hkj : k = j
      · subst k
        simp [hij.symm]
        omega
      · simp [hki, hkj]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ ↦ hcoord k)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  unfold switchLength
  simp only [Pi.sub_apply]
  omega

/-- A sum-zero label has an exact realization after any prefix, with each run of
length at most five and total run count equal to the switch length. -/
theorem exists_runPairs_of_label (start : List Letter) (a : Label) (hw : weight a = 0) :
    ∃ m w, RunPairs (· ≤ 5) start m w ∧ 2 * m = switchLength a ∧
      pull 5 w .a = pull 5 start .a + 2 * proj a := by
  induction hs : switchLength a using Nat.strong_induction_on generalizing a with
  | ind s ih =>
    by_cases hzero : a = 0
    · subst a
      exact ⟨0, start, .zero, by simpa using hs, by simp⟩
    obtain ⟨i, hi⟩ := exists_pos_coord hw hzero
    obtain ⟨j, hj⟩ := exists_pos_coord (a := -a) (by simp [hw]) (neg_ne_zero.mpr hzero)
    change 0 < -a j at hj
    let b := a - (basis i - basis j)
    have hb : weight b = 0 := by simp [b, hw]
    have hd : switchLength b + 2 = s := (switchLength_peel hi (by omega)).trans hs
    obtain ⟨m, w, hpair, hlen, he⟩ := ih (switchLength b) (by omega) b hb rfl
    obtain ⟨u, v, hu, hv, hp, _⟩ := macrostep (n := 5) (by decide) w (i : ℕ) (j : ℕ)
    refine ⟨m + 1, extend w u v, .snoc hpair hu.1 hv.1 hu.2 hv.2, by omega, ?_⟩
    rw [hp, he, five_zeta, ← dir, ← dir]
    simp only [b, map_sub, proj_basis]
    ring

/-- The test centres reachable with a budget of `m` actual pairs of runs. -/
theorem exists_runPairs_pull_iff (m : ℕ) (p : ℂ) :
    (∃ k ≤ m, ∃ w, RunPairs (· ≤ 5) [] k w ∧ pull 5 w .a = p) ↔
      ∃ a : Label, weight a = 0 ∧ switchLength a ≤ 2 * m ∧ p = -1 + 2 * proj a := by
  have hnil : pull 5 [] .a = -1 := rfl
  constructor
  · rintro ⟨k, hk, w, h, rfl⟩
    obtain ⟨a, hw, hl, he⟩ := h.exists_label
    exact ⟨a, hw, by omega, hnil ▸ he⟩
  · rintro ⟨a, ha, hm, rfl⟩
    obtain ⟨k, w, hw, hk, he⟩ := exists_runPairs_of_label [] a ha
    exact ⟨k, by omega, w, hw, hnil ▸ he⟩

end TDCSG.Exterior

end
