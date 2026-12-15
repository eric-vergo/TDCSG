/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumPaths
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-! # Ten shortest families of full spin lifts -/

@[expose] public section

open Equiv Metric TDCSG.Family

namespace TDCSG.Physics.RouteSpectrum.Hinge

open SpinMask HingeSpin LiftSpan

/-- The two selected hexagon inputs have indices `h` and `k` in the right cycle. -/
def route (j : Fin 10) : Word :=
  let h : ℤ := (pair j).1.val - (3 : ℤ)
  let k : ℤ := (pair j).2.val - (3 : ℤ)
  [(true, k), (false, -2), (true, h-k), (false, 1), (true, -h), (false, 2),
    (true, k), (false, -1), (true, h-k), (false, -2), (true, -h)]

theorem run_route (j : Fin 10) : run (route j) = target := by
  funext i
  revert j i
  decide +kernel

private def fired : Word → Site → Word
  | [], _ => []
  | (b, k) :: w, i => if active b (run w i) then (b, k) :: fired w i else fired w i

private theorem idle (b : Bool) (k : ℤ) (x : SpinBundle)
    (h : x.1 ∉ closedBall (center b) (3 / 2)) : (gate 4 6 (3 / 2) b ^ k).2 x = x := by
  rw [gate_zpow_snd]
  apply Perm.zpow_apply_eq_self_of_apply_eq_self
  obtain ⟨z, v⟩ := x
  have hn : z ∉ closedBall (center b) (3 / 2) := h
  have hr : (0 : ℝ) ≤ 3 / 2 := by norm_num
  simp only [gate, spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr]
  rw [diskPerm_apply, diskRotation_of_notMem hn,
    spinMatrix_of_notMem (by rwa [norm_encode_sq _ hr]), Matrix.one_mulVec]

private theorem fired_eval (w : Word) (i : Site) (v : SpinFiber) :
    (eval 4 6 (3 / 2) w).2 (site i, v) = (eval 4 6 (3 / 2) (fired w i)).2 (site i, v) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    rw [fired]
    split_ifs with h
    · simp only [eval, Prod.snd_mul, Perm.mul_apply, ih]
    rw [eval, Prod.snd_mul, Perm.mul_apply, idle, ih]
    simpa only [eval_fst, eval_position, mem_iff] using h

private theorem fired_route (j : Fin 10) (i : Site) :
    fired (route j) i =
      let h : ℤ := (pair j).1.val - (3 : ℤ)
      let k : ℤ := (pair j).2.val - (3 : ℤ)
      let r : Word := if i = (pair j).1 then
          [(true, k), (true, h-k), (false, 1), (false, 2), (false, -1), (false, -2), (true, -h)]
        else if i = (pair j).2 then
          [(true, k), (false, -2), (false, 1), (false, 2), (false, -1), (true, h-k), (true, -h)]
        else [(true, k), (true, h-k), (true, -h), (true, k), (true, h-k), (true, -h)]
      ![[(false, -2), (false, 1), (false, 2), (true, k), (true, h-k), (true, -h)],
        [(true, k), (true, h-k), (true, -h), (false, 2), (false, -1), (false, -2)],
        [(false, -2), (false, 1), (true, -h), (true, k), (true, h-k), (false, -2)],
        [(false, -2), (true, h-k), (true, -h), (true, k), (false, -1), (false, -2)],
        r, r, r, r, r] i := by
  revert j i
  decide +kernel

private theorem route_action (j : Fin 10) (i : Site) :
    eval 4 6 (3 / 2) (fired (route j) i) =
      gate 4 6 (3 / 2) false ^ (![1, -1, -3, -5, 0, 0, 0, 0, 0] i : ℤ) := by
  rw [fired_route]
  fin_cases i <;> simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceFinMk, Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd] <;>
    (try split_ifs) <;> simp [eval] <;> group

/-- The ten representatives agree on all nine spin fibres. -/
theorem route_eq (j : Fin 10) : register.restriction (route j) =
    register.restriction (route 0) := by
  funext i v
  change (eval 4 6 (3 / 2) (route j)).2 (site i, v) =
    (eval 4 6 (3 / 2) (route 0)).2 (site i, v)
  rw [fired_eval, fired_eval (route 0), route_action, route_action]

theorem reference_right (i : Site) (hi : 4 ≤ i.val) (v : SpinFiber) :
    register.restriction (route 0) i v = (site i, v) := by
  change (eval 4 6 (3 / 2) (route 0)).2 (site i, v) = _
  rw [fired_eval, route_action]
  have hz : (![1, -1, -3, -5, 0, 0, 0, 0, 0] i : ℤ) = 0 := by revert i; decide +kernel
  rw [hz, zpow_zero]
  rfl

private theorem fired_right (w : Word) (i : Site) (h : rightOnly w i) :
    eval 4 6 (3 / 2) (fired w i) = gate 4 6 (3 / 2) true ^ total w := by
  induction w with
  | nil => simp [fired, total]
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    simp only [rightOnly, Bool.and_eq_true, beq_iff_eq] at h
    rw [fired, h.1, total]
    cases b <;> simp [eval, ih h.2, zpow_add]

/-- A hexagon-only input sees the same sign for any fixed power sum. -/
private theorem right_sign (w : Word) (ht : total w % 6 = 0) :
    ∃ s : Bool, ∀ i : Site, 4 ≤ i.val → rightOnly w i → ∀ v : SpinFiber,
      register.restriction w i v = (site i, if s then -v else v) := by
  let g := gate 4 6 (3 / 2) true
  let f : Lift := (1, signPerm (closedBall (center true) (3 / 2)))
  have he : g ^ (6 : ℤ) = f := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact spinLiftGenerator_pow (by decide) register.radius_pos _
  have hf : f ^ (2 : ℤ) = 1 := by
    norm_cast
    exact Prod.ext (one_pow _) (signPerm_sq _)
  have ht' : g ^ total w = 1 ∨ g ^ total w = f := by
    have hm : total w = 6 * (2 * (total w / 12)) ∨
        total w = 6 * (2 * (total w / 12) + 1) := by omega
    rcases hm with hm | hm
    · left
      rw [hm, zpow_mul, he, zpow_mul, hf, one_zpow]
    right
    rw [hm, zpow_mul, he, zpow_add, zpow_mul, hf, one_zpow, one_mul, zpow_one]
  rcases ht' with ht' | ht'
  · refine ⟨false, fun i _ hi v ↦ ?_⟩
    change (eval 4 6 (3 / 2) w).2 (site i, v) = _
    rw [fired_eval, fired_right w i hi, ht']
    rfl
  refine ⟨true, fun i hi h v ↦ ?_⟩
  change (eval 4 6 (3 / 2) w).2 (site i, v) = _
  rw [fired_eval, fired_right w i h, ht']
  have hm : site i ∈ closedBall (center true) (3 / 2) :=
    (mem_iff true i).mpr (by simp [active, hi])
  simp only [f, signPerm_apply, hm, ite_true]

/-- The triple outside the selected pair must have one common sign. -/
def tied (j : Fin 10) (S : Finset Site) : Prop :=
  ∀ i k, inside j i → inside j k → (i ∈ S ↔ k ∈ S)

instance (j : Fin 10) (S : Finset Site) : Decidable (tied j S) := by
  unfold tied
  infer_instance

theorem tied_of_rightOnly {w u : Word} {S : Finset Site} (j : Fin 10)
    (hj : ∀ i, inside j i → rightOnly w i) (ht : total w % 6 = 0)
    (hu : Edited 4 6 u w) (hs : register.relativeSign u (route 0) S) : tied j S := by
  obtain ⟨s, hsign⟩ := right_sign u (Eq.trans (total_edit hu) ht)
  have ht (i : Site) (hi : inside j i) : i ∈ S ↔ s := by
    have h₄ : 4 ≤ i.val := by simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at hi; tauto
    have hz := (hsign i h₄ (by rw [rightOnly_edit hu]; exact hj i hi) ![1, 0]).symm.trans
      (hs i ![1, 0])
    rw [reference_right i h₄] at hz
    have hc := congrArg (fun a : SpinBundle ↦ a.2 0) hz
    cases s <;> by_cases hm : i ∈ S <;> simp [hm] <;> norm_num [hm] at hc
  exact fun i k hi hk ↦ (ht i hi).trans (ht k hk).symm

/-- One fixed triple works for the whole edit family of any shortest word. -/
theorem tied_of_shortest {w : Word} (h : run w = target) (hl : w.length = 11) :
    ∃ j, ∀ u S, Edited 4 6 u w → register.relativeSign u (route 0) S → tied j S := by
  obtain ⟨ht, j, hj⟩ := triple h hl
  exact ⟨j, fun _ _ ↦ tied_of_rightOnly j hj ht⟩

end TDCSG.Physics.RouteSpectrum.Hinge
end
