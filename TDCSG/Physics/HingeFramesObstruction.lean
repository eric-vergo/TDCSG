/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeFramesBasic
public import TDCSG.Family.SpinKernel
import Mathlib.Tactic.FinCases

/-! # Two common sites and lifts with nontrivial squared phase -/

@[expose] public section

open Complex Equiv Metric TDCSG.Family
open scoped Real

namespace TDCSG.Physics.HingeSpin

open SpinMask

/-- Displacements from distinct centres give different transport ratios
between two distinct points. -/
theorem two_center_ratios_ne {c d p q : ℂ} (hcd : c ≠ d) (hpq : p ≠ q)
    (hpc : p ≠ c) (hpd : p ≠ d) :
    (q - c) / (p - c) ≠ (q - d) / (p - d) := by
  intro h
  have hm := (div_eq_div_iff (sub_ne_zero.mpr hpc) (sub_ne_zero.mpr hpd)).mp h
  have hz : (q - p) * (c - d) = 0 := by linear_combination hm
  exact (mul_ne_zero (sub_ne_zero.mpr hpq.symm) (sub_ne_zero.mpr hcd)) hz

namespace DoubleJoint

noncomputable section

/-- Two radius-two quarter-turn cycles with two common sites, labeled zero and one. -/
def site : Fin 6 → ℂ := ![I, -I, -2 - I, -2 + I, 2 + I, 2 - I]

/-- The two four-cycles in clockwise order, with two inactive sites per disk. -/
def turn (b : Bool) : Perm (Fin 6) :=
  if b then
    ⟨![4, 0, 2, 3, 5, 1], ![1, 5, 2, 3, 0, 4], by decide, by decide⟩
  else
    ⟨![1, 2, 3, 0, 4, 5], ![3, 0, 1, 2, 4, 5], by decide, by decide⟩

private def active (b : Bool) (i : Fin 6) : Bool :=
  if b then i.val < 2 || 4 ≤ i.val else i.val < 4

theorem site_injective : Function.Injective site := by
  intro i j h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (norm_num [site] at hre; done)
    | norm_num [site] at him

private theorem dist_sq (b : Bool) (i : Fin 6) :
    dist (site i) (center b) ^ 2 = if active b i then 2 else 10 := by
  cases b <;> fin_cases i <;> rw [dist_sq_eq_re_im] <;>
    norm_num [site, active, center, leftCenter, rightCenter]

theorem off_rim (b : Bool) (i : Fin 6) : dist (site i) (center b) ≠ 2 := by
  intro h
  have hd := dist_sq b i
  rw [h] at hd
  split at hd <;> norm_num at hd

private theorem mem_disk (b : Bool) (i : Fin 6) :
    site i ∈ closedBall (center b) 2 ↔ active b i := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq]
  cases active b i <;> norm_num

/-- The two common sites pass both strict disk tests. -/
theorem common_iff (i : Fin 6) :
    (dist (site i) leftCenter < 2 ∧ dist (site i) rightCenter < 2) ↔ i = 0 ∨ i = 1 := by
  rw [show leftCenter = center false from rfl, show rightCenter = center true from rfl]
  have strict (b : Bool) : dist (site i) (center b) < 2 ↔ active b i :=
    (lt_iff_le_and_ne.trans (and_iff_left (off_rim b i))).trans (mem_disk b i)
  rw [strict false, strict true]
  fin_cases i <;> decide

private theorem factor_four : exp (-(2 * π * I / (4 : ℕ))) = -I := by
  convert exp_neg_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

/-- The actual plane gates permute the six registered sites by the indicated cycles. -/
theorem step (b : Bool) (i : Fin 6) :
    (gate 4 4 2 b).1 (site i) = site (turn b i) := by
  rw [gate_fst (by norm_num : (0 : ℝ) ≤ 2), diskPerm_apply, diskRotation, mem_disk]
  cases b <;> fin_cases i <;> norm_num [active, turn, ite_false, ite_true] <;>
    rw [rotation, factor_four] <;> apply Complex.ext <;>
    norm_num [site, center, leftCenter, rightCenter, mul_re, mul_im]

/-- One clockwise left turn performed after one clockwise right turn. -/
def pair : Word := [(false, 1), (true, 1)]

/-- Five repetitions of the two-block word. -/
def round : Word := (List.replicate 5 pair).flatten

private def run : Perm (Fin 6) := turn false * turn true

private theorem eval_pair :
    eval 4 4 2 pair = gate 4 4 2 false * gate 4 4 2 true := by simp [pair, eval]

private theorem eval_round : eval 4 4 2 round = eval 4 4 2 pair ^ 5 := by
  have rep (k : ℕ) : eval 4 4 2 (List.replicate k pair).flatten = eval 4 4 2 pair ^ k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, eval_append, ih, pow_succ']
  exact rep 5

private theorem pair_step (i : Fin 6) :
    (eval 4 4 2 pair).1 (site i) = site (run i) := by
  rw [eval_pair, Prod.fst_mul, Perm.mul_apply, step, step, run, Perm.mul_apply]

private theorem pow_step (k : ℕ) (i : Fin 6) :
    (eval 4 4 2 pair ^ k).1 (site i) = site ((run ^ k) i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Prod.fst_mul, Perm.mul_apply, ih, pair_step,
      pow_succ', Perm.mul_apply]

/-- The positional permutation of the fivefold word is the identity on the entire register. -/
theorem round_fixes (i : Fin 6) : (eval 4 4 2 round).1 (site i) = site i := by
  have h : ∀ j : Fin 6, (run ^ 5) j = j := by decide
  rw [eval_round, pow_step, h]

/-- The active half-angle phase of either order-four disk. -/
def alpha : ℂ := phase (encode 4 2)

theorem alpha_sq : alpha ^ 2 = -I := by
  rw [alpha, phase_encode _ (by norm_num : (0 : ℝ) < 2), ← Complex.exp_nat_mul, ← factor_four]
  congr 1
  push_cast
  ring

private theorem alpha_pow_four : alpha ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, alpha_sq, neg_sq, I_sq]

private theorem gate_mem (b : Bool) : gate 4 4 2 b ∈ spinLiftGroup 4 2 := by
  apply Subgroup.subset_closure
  cases b <;> simp

private theorem pair_mem : eval 4 4 2 pair ∈ spinLiftGroup 4 2 := by
  rw [eval_pair]
  exact Subgroup.mul_mem _ (gate_mem false) (gate_mem true)

private theorem phase_step (b : Bool) (i : Fin 6) :
    spinLiftPhase (gate 4 4 2 b) (site i) = alpha ^ (if active b i then 1 else 0 : ℕ) := by
  classical
  have hc : center b ∈ ({leftCenter, rightCenter} : Set ℂ) := by cases b <;> simp [center]
  rw [show gate 4 4 2 b = spinLiftGenerator 4 2 (center b) by cases b <;> rfl,
    spinLiftPhase_spinLiftGenerator (by decide) (by norm_num) hc, spinGatePhase,
    norm_encode_sq _ (by norm_num : (0 : ℝ) ≤ 2), mem_disk]
  split_ifs <;> simp [alpha]

private def stepCount (i : Fin 6) : ℕ :=
  (if active false (turn true i) then 1 else 0) + (if active true i then 1 else 0)

private def count : ℕ → Fin 6 → ℕ
  | 0, _ => 0
  | k + 1, i => stepCount ((run ^ k) i) + count k i

private theorem pair_phase (i : Fin 6) :
    spinLiftPhase (eval 4 4 2 pair) (site i) = alpha ^ stepCount i := by
  rw [eval_pair, spinLiftPhase_mul (by decide) (by norm_num) (gate_mem false) (gate_mem true),
    step, phase_step, phase_step, stepCount, pow_add]

private theorem pow_phase (k : ℕ) (i : Fin 6) :
    spinLiftPhase (eval 4 4 2 pair ^ k) (site i) = alpha ^ count k i := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [pow_succ', spinLiftPhase_mul (by decide) (by norm_num) pair_mem
      ((spinLiftGroup 4 2).pow_mem pair_mem k), pow_step, pair_phase, ih, count, pow_add]

/-- The fixed joint label one accumulates ten active turns, and each of the other
five labels accumulates six, so their two half-angle phases differ by a sign. -/
theorem round_phase (i : Fin 6) :
    spinLiftPhase (eval 4 4 2 round) (site i) = if i = 1 then alpha ^ 10 else alpha ^ 6 := by
  have h : ∀ j : Fin 6, count 5 j = if j = 1 then 10 else 6 := by decide
  rw [eval_round, pow_phase, h]
  split_ifs <;> rfl

/-- Every site has squared phase minus one under the word fixing the register.
Thus its full fibre action differs from the identity by more than a scalar sign. -/
theorem round_phase_sq (i : Fin 6) :
    spinLiftPhase (eval 4 4 2 round) (site i) ^ 2 = -1 := by
  rw [round_phase]
  split_ifs
  · rw [← pow_mul, show (10 : ℕ) * 2 = 4 * 5 by decide, pow_mul, alpha_pow_four]
    norm_num
  · rw [← pow_mul, show (6 : ℕ) * 2 = 4 * 3 by decide, pow_mul, alpha_pow_four]
    norm_num

/-- The two single-disk paths from label zero to label one have opposite squared phases. -/
theorem single_paths :
    (eval 4 4 2 [(false, 1)]).1 (site 0) = site 1 ∧
    (eval 4 4 2 [(true, -1)]).1 (site 0) = site 1 ∧
    spinLiftPhase (eval 4 4 2 [(false, 1)]) (site 0) ^ 2 = -I ∧
    spinLiftPhase (eval 4 4 2 [(true, -1)]) (site 0) ^ 2 = I := by
  have hi : (gate 4 4 2 true).1.symm (site 0) = site 1 := by
    apply (gate 4 4 2 true).1.symm_apply_eq.mpr
    rw [step]
    rfl
  simp only [eval_single, zpow_one, zpow_neg, Prod.fst_inv, Perm.inv_def, hi]
  refine ⟨by rw [step]; rfl, True.intro, ?_, ?_⟩
  · rw [phase_step, show active false 0 = true by decide,
      ite_eq_left (rfl : true = true), pow_one, alpha_sq]
  · rw [spinLiftPhase_inv (by decide) (by norm_num) (gate_mem true), hi, phase_step,
      show active true 1 = true by decide, ite_eq_left (rfl : true = true),
      pow_one, inv_pow, alpha_sq]
    simp

/-- The relative fibre map of the fivefold word and the empty word fails the sign
test on the first frame vector at every registered site. -/
theorem round_ne_signed (i : Fin 6) (negate : Bool) :
    (eval 4 4 2 round).2 (site i, ![1, 0]) ≠
      (site i, if negate then -(![1, 0] : SpinFiber) else ![1, 0]) := by
  have hg : eval 4 4 2 round ∈ spinLiftGroup 4 2 :=
    eval_round ▸ (spinLiftGroup 4 2).pow_mem pair_mem 5
  intro h
  have hc := congrArg (fun x : SpinBundle ↦ x.2 0) h
  rw [spinLift_apply_first_frame_vec (by decide) (by norm_num) hg] at hc
  have hs := round_phase_sq i
  cases negate <;> simp at hc <;> norm_num [hc] at hs

end
end DoubleJoint
end TDCSG.Physics.HingeSpin
end
