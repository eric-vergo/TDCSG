/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftSpanBasic
import Mathlib.Tactic.FinCases

/-! # A square and a hexagon with one shared site -/

@[expose] public section

open Complex Equiv Metric TDCSG.Family
open scoped Real

namespace TDCSG.Physics.RouteSpectrum.Hinge

open SpinMask HingeSpin

abbrev Site := Fin 9

/-- Radius three halves keeps the two regular polygons strictly separated away from zero. -/
noncomputable def site : Site → ℂ :=
  ![0, -1 - I, -2, -1 + I, ⟨1 / 2, √3 / 2⟩, ⟨3 / 2, √3 / 2⟩, 2,
    ⟨3 / 2, -√3 / 2⟩, ⟨1 / 2, -√3 / 2⟩]

def turn (b : Bool) : Perm Site :=
  if b then
    ⟨![4, 1, 2, 3, 5, 6, 7, 8, 0], ![8, 1, 2, 3, 0, 4, 5, 6, 7], by decide, by decide⟩
  else
    ⟨![1, 2, 3, 0, 4, 5, 6, 7, 8], ![3, 0, 1, 2, 4, 5, 6, 7, 8], by decide, by decide⟩

def active (b : Bool) (i : Site) : Bool :=
  if b then i == 0 || 4 ≤ i.val else i.val < 4

private def distSq (b : Bool) (i : Site) : ℝ :=
  if b then ![1, 5, 9, 5, 1, 1, 1, 1, 1] i else ![1, 1, 1, 1, 3, 7, 9, 7, 3] i

private theorem dist_sq (b : Bool) (i : Site) :
    dist (site i) (center b) ^ 2 = distSq b i := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  cases b <;> fin_cases i <;> rw [dist_sq_eq_re_im] <;>
    norm_num [site, center, distSq, leftCenter, rightCenter] <;> nlinarith only [hs]

private theorem active_iff (b : Bool) (i : Site) :
    dist (site i) (center b) < 3 / 2 ↔ active b i := by
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), dist_sq]
  cases b <;> fin_cases i <;> norm_num [distSq, active]

theorem mem_iff (b : Bool) (i : Site) :
    site i ∈ closedBall (center b) (3 / 2) ↔ active b i := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), dist_sq]
  cases b <;> fin_cases i <;> norm_num [distSq, active]

theorem site_injective : Function.Injective site := by
  intro i j h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have ht : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (norm_num [site] at hre; done)
    | norm_num [site] at him
  all_goals linarith only [him, ht]

private theorem factor_six :
    exp (-(2 * π * I / (6 : ℕ))) = ⟨1 / 2, -√3 / 2⟩ := by
  rw [show -(2 * (π : ℂ) * I / (6 : ℕ)) = ((-(π / 3) : ℝ) : ℂ) * I by
    push_cast; ring]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re]
    exact (Real.cos_neg _).trans Real.cos_pi_div_three
  · rw [exp_ofReal_mul_I_im]
    change Real.sin (-(π / 3)) = -√3 / 2
    rw [Real.sin_neg, Real.sin_pi_div_three, neg_div]

private theorem factor_four : exp (-(2 * π * I / (4 : ℕ))) = -I := by
  convert exp_neg_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

theorem step_site (b : Bool) (i : Site) :
    (gate 4 6 (3 / 2) b).1 (site i) = site (turn b i) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [gate_fst (by norm_num : (0 : ℝ) ≤ 3 / 2), diskPerm_apply, diskRotation, mem_iff]
  cases b <;> fin_cases i <;> simp only [turn, Bool.false_eq_true, ite_false, ite_true] <;>
    norm_num [active] <;> first
    | rw [rotation, factor_six]
      apply Complex.ext <;> norm_num [site, center, rightCenter, mul_re, mul_im] <;>
        nlinarith only [hs]
    | rw [rotation, factor_four]
      apply Complex.ext <;> norm_num [site, center, leftCenter, mul_re, mul_im]

/-- A strict nine-site register of the actual disks. -/
noncomputable def register : Register Site 4 6 (3 / 2) where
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
    have hg : ∀ b i, active b i → ∃ k : Fin 6, (turn b ^ k.val) (0 : Site) = i := by decide
    obtain ⟨k, hk⟩ := hg b i ((active_iff b i).mp h)
    exact ⟨k.val, hk⟩
  card_active b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ active_iff b i),
      Nat.card_eq_fintype_card]
    cases b <;> decide

/-- Reduced action of a signed power. -/
def step (b : Bool) (j : ℤ) (i : Site) : Site :=
  if b then
    if active true i then
      let v := if i == 0 then 0 else i.val - 3
      let k := ((v : ℤ) + j) % 6
      Fin.ofNat 9 (if k = 0 then 0 else k.toNat + 3)
    else i
  else if active false i then Fin.ofNat 9 (((i.val : ℤ) + j) % 4).toNat else i

/-- Positional evaluation in multiplication order. -/
def run : Word → Site → Site
  | [] => id
  | (b, k) :: w => fun i ↦ step b k (run w i)

def period (b : Bool) : ℤ := if b then 6 else 4

theorem step_mod (b : Bool) {j k : ℤ} (h : j ≡ k [ZMOD period b]) (i : Site) :
    step b j i = step b k i := by
  have he (x : ℤ) : (x + j) % period b = (x + k) % period b := h.add_left x
  cases b <;> simp only [period, Bool.false_eq_true, ite_false, ite_true] at he <;>
    simp only [step, Bool.false_eq_true, ite_false, ite_true, he]

theorem step_pow (b : Bool) (k : ℤ) (i : Site) : step b k i = (turn b ^ k) i := by
  have hm : (turn b ^ period b) = 1 := by revert b; decide +kernel
  have hp : turn b ^ k = turn b ^ (k % period b) := by
    conv => lhs; rw [← Int.emod_add_mul_ediv k (period b)]
    rw [zpow_add, zpow_mul, hm, one_zpow, mul_one]
  rw [hp, step_mod b (show k ≡ k % period b [ZMOD period b] by simp [Int.ModEq])]
  have hk : 0 ≤ k % period b ∧ k % period b < period b := by
    cases b <;> simp only [period, Bool.false_eq_true, ite_false, ite_true] <;> omega
  generalize k % period b = j at *
  obtain ⟨h₀, h₁⟩ := hk
  cases b <;> simp only [period, Bool.false_eq_true, ite_false, ite_true] at h₁ <;>
    interval_cases j <;> revert i <;> decide +kernel

theorem eval_position (w : Word) (i : Site) :
    (eval 4 6 (3 / 2) w).1 (site i) = site (run w i) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    simp only [eval, Prod.fst_mul, Perm.mul_apply, ih, run, step_pow]
    simpa only [eval_single, register] using register.step_zpow b k (run w i)

/-- The two left swaps fixing all five right-hand inputs. -/
def target : Site → Site := ![1, 0, 3, 2, 4, 5, 6, 7, 8]

end TDCSG.Physics.RouteSpectrum.Hinge
end
