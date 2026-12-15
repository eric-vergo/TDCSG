/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftSpanFamilies
import Mathlib.Tactic.Group

/-! # At the shortest individual-turn length only three lifts survive -/

@[expose] public section

open Equiv Metric TDCSG.Family

namespace TDCSG.Physics.LiftSpan.Square

open SpinMask HingeSpin

/-- Each letter is one forward or backward quarter-turn. -/
def Letters (w : Word) : Prop := ∀ c ∈ w, c.2 = 1 ∨ c.2 = -1

private def alphabet : List Block := [(true, 1), (true, -1), (false, 1), (false, -1)]

private def reduced : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (reduced n).flatMap fun w ↦
      (alphabet.filter fun c ↦ w.head? != some (c.1, -c.2)).map (· :: w)

private theorem reduce (w : Word) (hw : Letters w) :
    w ∈ reduced w.length ∨ ∃ u, run u = run w ∧ u.length + 2 = w.length := by
  induction w with
  | nil => exact .inl List.mem_cons_self
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    rcases ih (fun c hc ↦ hw c (List.mem_cons_of_mem _ hc)) with h | ⟨v, hv, he⟩
    · by_cases hh : w.head? = some (b, -k)
      · obtain ⟨v, rfl⟩ := List.head?_eq_some_iff.mp hh
        refine .inr ⟨v, ?_, rfl⟩
        funext i
        simp only [run, step_pow, zpow_neg, Perm.inv_def, apply_symm_apply]
      left
      rw [List.length_cons, reduced, List.mem_flatMap]
      refine ⟨w, h, List.mem_map.mpr ⟨(b, k), List.mem_filter.mpr ⟨?_, by simpa using hh⟩, rfl⟩⟩
      have hk : k = 1 ∨ k = -1 := hw _ List.mem_cons_self
      rcases hk with rfl | rfl <;> cases b <;> decide
    exact .inr ⟨(b, k) :: v, by simp only [run, hv], congrArg Nat.succ he⟩

private def hit (w : Word) : Bool :=
  run w 0 == 5 && run w 5 == 6 && run w 6 == 0 && run w 1 == 1 &&
    run w 2 == 2 && run w 3 == 3 && run w 4 == 4

private theorem reduced_hit (w : Word) (hw : Letters w) (hp : run w = cycle)
    (hl : w.length ≤ 8) : w ∈ (reduced w.length).filter hit := by
  rcases reduce w hw with h | ⟨v, hv, he⟩
  · exact List.mem_filter.mpr ⟨h, by rw [hit, hp]; decide⟩
  have := seven v (hv.trans hp)
  omega

/-- The positional minimum in individual quarter-turns is at least eight. -/
theorem eight (w : Word) (hw : Letters w) (hp : run w = cycle) : 8 ≤ w.length := by
  have hl := seven w hp
  by_contra! hs
  have h := reduced_hit w hw hp hs.le
  rw [show w.length = 7 by omega, show (reduced 7).filter hit = [] by decide +kernel] at h
  exact List.not_mem_nil h

def direction (b : Bool) : ℤ := if b then -1 else 1

/-- The first bit chooses which end of the left square is used.
The second bit reverses the right half revolution. -/
def spelling (a b : Bool) : Word :=
  let k := direction a
  let r := direction b
  [(false, k), (true, -1), (false, -k), (true, -1), (false, k),
    (true, r), (true, r), (false, -k)]

private theorem spellings : (reduced 8).filter hit =
    [spelling true false, spelling true true, spelling false false, spelling false true] := by
  decide +kernel

/-- Exactly four individual-turn words hit the permutation at cost eight. -/
theorem eight_iff (w : Word) :
    Letters w ∧ run w = cycle ∧ w.length = 8 ↔ ∃ a b, w = spelling a b := by
  constructor
  · rintro ⟨hw, hp, hl⟩
    have h := reduced_hit w hw hp hl.le
    rw [hl, spellings] at h
    simpa [Bool.exists_bool, or_assoc, or_left_comm, or_comm] using h
  rintro ⟨a, b, rfl⟩
  refine ⟨?_, ?_, rfl⟩
  · cases a <;> cases b <;> simp [Letters, spelling, direction]
  funext i
  revert a b i
  decide +kernel

/-- Changing the right half revolution flips the three right sites and the
left input temporarily at the joint. -/
def letterMask (a b : Bool) : Finset Site :=
  if b then {if a then 3 else 1, 4, 5, 6} else ∅

private theorem forward (a : Bool) :
    register.restriction (spelling a false) = register.restriction (route 0) := by
  have he : eval 4 4 2 (spelling a false) = eval 4 4 2 (route (if a then 2 else 0)) := by
    cases a <;> simp [spelling, route, direction, eval, pow_two, mul_assoc]
  rw [← route_eq (if a then 2 else 0)]
  funext i v
  change (eval 4 4 2 (spelling a false)).2 _ = (eval 4 4 2 (route (if a then 2 else 0))).2 _
  rw [he]

private theorem reverse (a : Bool) :
    eval 4 4 2 (spelling a true) =
      eval 4 4 2 (spelling a false) * eval 4 4 2 (test true 4 [(false, -(direction a))]) := by
  let t := test true 4 [(false, -direction a)]
  have he : eval 4 4 2 (spelling a true) * eval 4 4 2 t = eval 4 4 2 (spelling a false) := by
    simp only [spelling, t, direction, Bool.false_eq_true, ite_false, ite_true, test,
      eval_append, eval_undo, eval, mul_one]
    group
    simp [pow_two, mul_assoc]
  have hs : eval 4 4 2 t ^ 2 = 1 := by
    have ht := eval_test (N := 4) (M := 4) (R := 2) (by norm_num) true (by decide)
      [(false, -direction a)]
    rw [ite_self] at ht
    unfold t
    rw [ht]
    exact Prod.ext (one_pow _) (signPerm_sq _)
  change _ = _ * eval 4 4 2 t
  rw [← he, mul_assoc, ← pow_two, hs, mul_one]

theorem spelling_relative (a b : Bool) :
    register.relativeSign (spelling a b) (route 0) (letterMask a b) := by
  intro i v
  rw [← forward a]
  cases b
  · simp [letterMask]
  have ht := eval_test (N := 4) (M := 4) (R := 2) (by norm_num) true (by decide)
    [(false, -direction a)]
  change (eval 4 4 2 (spelling a true)).2 (site i, v) =
    (eval 4 4 2 (spelling a false)).2 (site i, if i ∈ letterMask a true then -v else v)
  have hm : active true (run [(false, -direction a)] i) ↔ i ∈ letterMask a true := by
    clear ht
    revert a i
    decide +kernel
  rw [ite_self] at ht
  rw [reverse, ht, Prod.snd_mul, Perm.mul_apply, signPerm_apply]
  simp only [Set.mem_ofPred_eq, eval_position, mem_iff, hm]

/-- The individual-turn minimum admits exactly three of the 64 masks. -/
theorem letter_iff (S : Finset Site) :
    (∃ w, Letters w ∧ run w = cycle ∧ w.length = 8 ∧ register.relativeSign w (route 0) S) ↔
      S = ∅ ∨ S = {1, 4, 5, 6} ∨ S = {3, 4, 5, 6} := by
  have he : (∃ a b, S = letterMask a b) ↔
      S = ∅ ∨ S = {1, 4, 5, 6} ∨ S = {3, 4, 5, 6} := by
    revert S
    decide +kernel
  rw [← he]
  constructor
  · rintro ⟨w, hw, hp, hl, hs⟩
    obtain ⟨a, b, rfl⟩ := (eight_iff w).mp ⟨hw, hp, hl⟩
    exact ⟨a, b, register.mask_unique fun i v ↦
      (hs i v).symm.trans (spelling_relative a b i v)⟩
  rintro ⟨a, b, rfl⟩
  obtain ⟨hw, hp, hl⟩ := (eight_iff _).mpr ⟨a, b, rfl⟩
  exact ⟨_, hw, hp, hl, spelling_relative a b⟩

end TDCSG.Physics.LiftSpan.Square
end
