/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftSpanPaths
import Mathlib.Tactic.Group

/-! # Three proper families covering every lift at the positional minimum -/

@[expose] public section

open Equiv Metric TDCSG.Family

namespace TDCSG.Physics.LiftSpan.Square

open SpinMask HingeSpin

private def fired : Word → Site → Word
  | [], _ => []
  | (b, k) :: w, i => if active b (run w i) then (b, k) :: fired w i else fired w i

private theorem idle (b : Bool) (k : ℤ) (x : SpinBundle)
    (h : x.1 ∉ closedBall (center b) 2) : (gate 4 4 2 b ^ k).2 x = x := by
  rw [gate_zpow_snd]
  apply Perm.zpow_apply_eq_self_of_apply_eq_self
  obtain ⟨z, v⟩ := x
  have hn : z ∉ closedBall (center b) 2 := h
  have hr : (0 : ℝ) ≤ 2 := by norm_num
  simp only [gate, spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr]
  rw [diskPerm_apply, diskRotation_of_notMem hn,
    spinMatrix_of_notMem (by rwa [norm_encode_sq _ hr]), Matrix.one_mulVec]

private theorem fired_eval (w : Word) (i : Site) (v : SpinFiber) :
    (eval 4 4 2 w).2 (site i, v) = (eval 4 4 2 (fired w i)).2 (site i, v) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    rw [fired]
    split_ifs with h
    · simp only [eval, Prod.snd_mul, Perm.mul_apply, ih]
    rw [eval, Prod.snd_mul, Perm.mul_apply, idle, ih]
    simpa only [eval_fst, eval_position, mem_iff] using h

private theorem fired_route (j : Fin 3) (i : Site) :
    fired (route j) i =
      let k : ℤ := ![1, 2, -1] j
      let busy : Word := [(false, k), (true, -1), (true, -1), (true, 2), (false, -k)]
      let free : Word := [(false, k), (false, -k), (false, k), (false, -k)]
      ![[(true, -1), (true, -1), (false, k), (false, -k)],
        if j = 0 then busy else free, if j = 1 then busy else free, if j = 2 then busy else free,
        [(true, -1), (true, -1), (true, 2)],
        [(true, -1), (false, -k), (false, k), (true, 2)],
        [(false, k), (false, -k), (true, -1), (true, 2)]] i := by
  revert j i
  decide +kernel

private theorem route_action (j : Fin 3) (i : Site) : eval 4 4 2 (fired (route j) i) =
    gate 4 4 2 true ^ (![(-2 : ℤ), 0, 0, 0, 0, 1, 1] i) := by
  rw [fired_route]
  fin_cases i <;> simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceFinMk, Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd] <;>
    (try split_ifs) <;> simp [eval] <;> group

/-- These choices of representatives have the same lift on all seven fibres. -/
theorem route_eq (j : Fin 3) : register.restriction (route j) = register.restriction (route 0) := by
  funext i v
  change (eval 4 4 2 (route j)).2 (site i, v) = (eval 4 4 2 (route 0)).2 (site i, v)
  rw [fired_eval, fired_eval (route 0), route_action, route_action]

/-- Binary column list for direct finite tests. -/
def supports : Word → List (Site → ZMod 2)
  | [] => []
  | (b, _) :: w => (fun i ↦ if active b (run w i) then 1 else 0) :: supports w

theorem columns_eq (w : Word) : columns 4 4 2 register.site w = supports w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    rw [columns, supports, ih]
    congr 1
    funext i
    simp only [column, register, eval_position, mem_iff]

private theorem compatible_iff (w : Word) (c : Site → ZMod 2) :
    Compatible (columns 4 4 2 register.site w) c ↔
      (supports w).all (fun x ↦ (∑ i, x i * c i) == 0) = true := by
  simp [Compatible, columns_eq]

/-- Even masks agreeing on the two left sites unused for temporary storage. -/
def accepts (j : Fin 3) (S : Finset Site) : Bool :=
  S.card % 2 == 0 && (decide (![2, 1, 1] j ∈ S) == decide (![3, 3, 2] j ∈ S))

/-- Each shortest positional word gives one parity equation in addition to total parity. -/
theorem route_iff (j : Fin 3) (S : Finset Site) :
    (∃ u, Edited 4 4 u (route j) ∧ register.relativeSign u (route 0) S) ↔
      accepts j S = true := by
  have he (u : Word) : register.relativeSign u (route 0) S ↔
      register.relativeSign u (route j) S := by
    rw [Register.relativeSign, Register.relativeSign, route_eq j]
  simp only [he, coloring_iff, compatible_iff]
  clear he
  revert j S
  decide +kernel

/-- Sizes of each family, the intersection of each pair and the common intersection. -/
theorem sizes (i j : Fin 3) (h : i ≠ j) :
    (Finset.univ.filter fun S ↦ accepts i S).card = 32 ∧
    (Finset.univ.filter fun S ↦ accepts i S && accepts j S).card = 16 ∧
    (Finset.univ.filter fun S ↦ accepts 0 S && accepts 1 S && accepts 2 S).card = 16 := by
  revert i j h
  decide +kernel

/-- All the lifts occur at seven blocks if and only if all three routes are used. -/
theorem cover_iff (J : Finset (Fin 3)) :
    (∀ S : Finset Site, Even S.card → ∃ j ∈ J,
      ∃ u, Edited 4 4 u (route j) ∧ register.relativeSign u (route 0) S) ↔ J = Finset.univ := by
  simp only [route_iff, Nat.even_iff]
  revert J
  decide +kernel

/-- Every possible lift has a shortest realization. -/
theorem optimal (S : Finset Site) :
    (∃ w, run w = cycle ∧ w.length = 7 ∧ register.relativeSign w (route 0) S) ↔
      Even S.card := by
  constructor
  · rintro ⟨w, -, -, hw⟩
    have h := (relative_masks register (route 0) S).mp ⟨w, hw⟩
    exact (h.resolve_left (by decide)).resolve_left (by decide)
  intro he
  obtain ⟨j, -, u, hu, hs⟩ := (cover_iff Finset.univ).mpr rfl S he
  exact ⟨u, (run_edit hu).trans (run_route j), hu.length, hs⟩

/-- No single shortest word admits every lift by full-turn edits. -/
theorem no_single (w : Word) (hp : run w = cycle) (hl : w.length = 7) :
    ¬ Spans register w := by
  intro h
  obtain ⟨j, hj⟩ := (shortest_iff w).mp ⟨hp, hl.le⟩
  have he : ({j} : Finset (Fin 3)) = Finset.univ := by
    apply (cover_iff _).mp
    intro S hs
    obtain ⟨u, hu, -, hus⟩ := (optimal S).mpr hs
    obtain ⟨v, hv, hvu⟩ := h u (fun i ↦ by
      simp only [register, eval_position, hu, hp])
    refine ⟨j, Finset.mem_singleton_self _, v, hv.trans hj, fun i a ↦ ?_⟩
    rw [hvu]
    exact hus i a
  have hc := congrArg Finset.card he
  simp at hc

/-- The six-block control covers all 64 lifts with a single word. -/
theorem control_spans : Spans register control := by
  rw [spans_iff]
  simp only [compatible_iff]
  decide +kernel

end TDCSG.Physics.LiftSpan.Square
end
