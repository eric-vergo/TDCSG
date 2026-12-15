/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.HingeFrames
import Mathlib.Tactic.FinCases

/-! # Two strict squares sharing zero -/

@[expose] public section

open Complex Equiv Metric TDCSG.Family

namespace TDCSG.Physics.LiftSpan.Square

open SpinMask HingeSpin

abbrev Site := Fin 7

/-- The first three nonzero sites follow the left turn. The last three follow the right. -/
noncomputable def site : Site → ℂ := ![0, -1 - I, -2, -1 + I, 1 + I, 2, 1 - I]

def turn (b : Bool) : Perm Site :=
  if b then
    ⟨![4, 1, 2, 3, 5, 6, 0], ![6, 1, 2, 3, 0, 4, 5], by decide, by decide⟩
  else
    ⟨![1, 2, 3, 0, 4, 5, 6], ![3, 0, 1, 2, 4, 5, 6], by decide, by decide⟩

def active (b : Bool) (i : Site) : Bool :=
  if b then i == 0 || 4 ≤ i.val else i.val < 4

def distSq (b : Bool) : Site → ℝ :=
  if b then ![1, 5, 9, 5, 1, 1, 1] else ![1, 1, 1, 1, 5, 9, 5]

theorem dist_sq (b : Bool) (i : Site) :
    dist (site i) (center b) ^ 2 = distSq b i := by
  cases b <;> fin_cases i <;> rw [dist_sq_eq_re_im] <;>
    norm_num [site, center, distSq, leftCenter, rightCenter]

theorem active_iff (b : Bool) (i : Site) :
    dist (site i) (center b) < 2 ↔ active b i := by
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq]
  cases b <;> fin_cases i <;> norm_num [distSq, active]

theorem mem_iff (b : Bool) (i : Site) : site i ∈ closedBall (center b) 2 ↔ active b i := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq]
  cases b <;> fin_cases i <;> norm_num [distSq, active]

theorem site_injective : Function.Injective site := by
  intro i j h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (norm_num [site] at hre; done)
    | norm_num [site] at him

theorem step_site (b : Bool) (i : Site) :
    (gate 4 4 2 b).1 (site i) = site (turn b i) := by
  have hf : exp (-(2 * Real.pi * I / (4 : ℕ))) = -I := by
    convert exp_neg_pi_div_two_mul_I using 1
    congr 1
    push_cast
    ring
  rw [gate_fst (by norm_num : (0 : ℝ) ≤ 2), diskPerm_apply, diskRotation, mem_iff, ite_self]
  cases b <;> fin_cases i <;> norm_num [active, turn] <;>
    rw [rotation, hf] <;> apply Complex.ext <;>
      norm_num [site, center, leftCenter, rightCenter, mul_re, mul_im]

/-- A radius-two register with both active turns of exact order four. -/
noncomputable def register : Register Site 4 4 2 where
  site := site
  injective := site_injective
  radius_pos := by norm_num
  joint := 0
  turn := turn
  step := step_site
  clear b i h := by
    have hs := dist_sq b i
    rw [h] at hs
    cases b <;> fin_cases i <;> norm_num [distSq] at hs
  cover i := by
    simp only [active_iff]
    fin_cases i <;> decide
  overlap i := by
    simp only [active_iff]
    fin_cases i <;> decide
  reachable b i h := by
    have hg : ∀ b i, active b i → ∃ k : Fin 4, (turn b ^ k.val) (0 : Site) = i := by decide
    obtain ⟨k, hk⟩ := hg b i ((active_iff b i).mp h)
    exact ⟨k.val, hk⟩
  card_active b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ active_iff b i),
      Nat.card_eq_fintype_card]
    cases b <;> decide

/-- The reduced signed exponent at the selected centre. -/
def step (b : Bool) (j : ℤ) (i : Site) : Site :=
  if b then
    if active true i then
      let v := if i == 0 then 0 else i.val - 3
      let k := ((v : ℤ) + j) % 4
      Fin.ofNat 7 (if k = 0 then 0 else k.toNat + 3)
    else i
  else if active false i then Fin.ofNat 7 (((i.val : ℤ) + j) % 4).toNat else i

/-- Positional action in multiplication order. -/
def run : Word → Site → Site
  | [] => id
  | (b, k) :: w => fun i ↦ step b k (run w i)

theorem step_mod (b : Bool) {j k : ℤ} (h : j ≡ k [ZMOD 4]) (i : Site) :
    step b j i = step b k i := by
  unfold step
  have he (x : ℤ) : (x + j) % 4 = (x + k) % 4 := h.add_left x
  simp only [he]

theorem step_pow (b : Bool) (k : ℤ) (i : Site) : step b k i = (turn b ^ k) i := by
  have h : turn b ^ (4 : ℤ) = 1 := by
    ext i
    revert b i
    decide +kernel
  let r : Fin 4 := ⟨(k % 4).toNat, by omega⟩
  have he : k = ↑r.val + 4 * (k / 4) := by dsimp [r]; omega
  have hm : k ≡ ↑r.val [ZMOD 4] := by unfold Int.ModEq; dsimp [r]; omega
  rw [step_mod b hm]
  conv => rhs; rw [he, zpow_add, zpow_mul, h, one_zpow, mul_one]
  exact (by decide +kernel :
    ∀ b (r : Fin 4) (i : Site), step b (r.val : ℤ) i = (turn b ^ (r.val : ℤ)) i) b r i

theorem eval_position (w : Word) (i : Site) :
    (eval 4 4 2 w).1 (site i) = site (run w i) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    simp only [eval, Prod.fst_mul, Perm.mul_apply, ih, run, step_pow]
    simpa only [eval_single, register] using register.step_zpow b k (run w i)

end TDCSG.Physics.LiftSpan.Square
end
