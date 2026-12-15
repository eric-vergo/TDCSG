/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinMaskWord
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Strict registers with two disk cycles and one shared site -/

@[expose] public section

open Equiv Metric Set TDCSG.Family

namespace TDCSG.Physics.HingeSpin

open SpinMask

noncomputable section

/-- The order of the disk selected by a word block. -/
def order (N M : ℕ) (b : Bool) : ℕ := if b then M else N

/-- The two active sets cover the register and meet at just the joint. Each
is one complete orbit for its disk turn. Strict tests avoid both rims. -/
structure Register (ι : Type*) [Fintype ι] (N M : ℕ) (R : ℝ) where
  site : ι → ℂ
  injective : Function.Injective site
  radius_pos : 0 < R
  joint : ι
  turn : Bool → Perm ι
  step : ∀ b i, (gate N M R b).1 (site i) = site (turn b i)
  clear : ∀ b i, dist (site i) (center b) ≠ R
  cover : ∀ i, dist (site i) (center false) < R ∨ dist (site i) (center true) < R
  overlap : ∀ i, (dist (site i) (center false) < R ∧ dist (site i) (center true) < R)
    ↔ i = joint
  reachable : ∀ b i, dist (site i) (center b) < R → ∃ k : ℕ, (turn b ^ k) joint = i
  card_active : ∀ b, Nat.card {i // dist (site i) (center b) < R} = order N M b

variable {ι : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}

/-- Membership passes the strict test in the chosen disk. -/
def Register.active (P : Register ι N M R) (b : Bool) (i : ι) : Prop :=
  dist (P.site i) (center b) < R

/-- A sign test on labels, implemented by an actual word fixing the entire plane. -/
def Signs (P : Register ι N M R) (w : Word) (s : ι → Prop) : Prop := by
  classical
  exact (eval N M R w).1 = 1 ∧ ∀ i (v : SpinFiber),
    (eval N M R w).2 (P.site i, v) = (P.site i, if s i then -v else v)

/-- A word fixes the whole plane and negates exactly the selected full spin fibres
among the register sites. -/
def Realizes (P : Register ι N M R) (w : Word) (S : Finset ι) : Prop :=
  Signs P w (fun i ↦ i ∈ S)

/-- At least one odd order permits every mask. Two even orders permit precisely
the even masks. -/
def Classification (P : Register ι N M R) : Prop :=
  ∀ S : Finset ι, (∃ w, Realizes P w S) ↔ Odd N ∨ Odd M ∨ Even S.card

namespace Register

variable (P : Register ι N M R)

theorem active_joint (b : Bool) : P.active b P.joint := by
  have h := (P.overlap P.joint).mpr rfl
  cases b
  · exact h.1
  · exact h.2

theorem mem_closedBall_iff (b : Bool) (i : ι) :
    P.site i ∈ closedBall (center b) R ↔ P.active b i :=
  ⟨fun h ↦ lt_of_le_of_ne (Metric.mem_closedBall.mp h) (P.clear b i), le_of_lt⟩

include P in
theorem order_ne_zero (b : Bool) : order N M b ≠ 0 := by
  rw [← P.card_active]
  exact Nat.card_ne_zero.mpr ⟨⟨⟨P.joint, P.active_joint b⟩⟩, inferInstance⟩

theorem turn_fixed (b : Bool) (i : ι) (h : ¬ P.active b i) : P.turn b i = i := by
  apply P.injective
  rw [← P.step, gate_fst P.radius_pos.le, diskPerm_apply]
  exact diskRotation_of_notMem ((P.mem_closedBall_iff b i).not.mpr h)

theorem active_turn (b : Bool) (i : ι) : P.active b (P.turn b i) ↔ P.active b i := by
  by_cases h : P.active b i
  · have hm := (P.mem_closedBall_iff b i).mpr h
    change dist (P.site (P.turn b i)) (center b) < R ↔ _
    rw [← P.step, gate_fst P.radius_pos.le, diskPerm_apply, diskRotation_of_mem hm,
      dist_rotation]
    rfl
  · rw [P.turn_fixed b i h]

theorem step_zpow (b : Bool) (k : ℤ) (i : ι) :
    (eval N M R [(b, k)]).1 (P.site i) = P.site ((P.turn b ^ k) i) := by
  let g := (gate N M R b).1
  let p := P.turn b
  have h (k : ℕ) (i : ι) : (g ^ k) (P.site i) = P.site ((p ^ k) i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [pow_succ, Perm.mul_apply, show g (P.site i) = P.site (p i)
        from P.step b i, ih]
  rw [eval_single, gate_zpow_fst P.radius_pos.le, ← gate_fst P.radius_pos.le]
  change (g ^ k) (P.site i) = P.site ((p ^ k) i)
  cases k with
  | ofNat k => exact h k i
  | negSucc k =>
    simp only [zpow_negSucc]
    apply (g ^ (k + 1)).injective
    change (g ^ (k + 1)) ((g ^ (k + 1)).symm (P.site i)) =
      (g ^ (k + 1)) (P.site ((p ^ (k + 1)).symm i))
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

end Register

end
end TDCSG.Physics.HingeSpin
