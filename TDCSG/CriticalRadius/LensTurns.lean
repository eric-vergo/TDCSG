/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TDCSG.CriticalRadius.Basic

/-!
# Consecutive turns in the lens

The points of a single rotation cycle in the intersection of the disks can be joined
by consecutive turns that stay in the intersection.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG

private theorem dist_polar_sub_one_sq (ρ t : ℝ) :
    dist ((ρ : ℂ) * exp ((t : ℂ) * I) - 1) 1 ^ 2 =
      ρ ^ 2 + 4 - 4 * ρ * Real.cos t := by
  rw [dist_eq_norm, show (ρ : ℂ) * exp ((t : ℂ) * I) - 1 - 1 =
    (ρ : ℂ) * exp ((t : ℂ) * I) - 2 by ring, ← normSq_eq_norm_sq, normSq_sub]
  rw [normSq_mul, normSq_ofReal, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  simp [mul_re, exp_ofReal_mul_I_re]
  ring

private theorem mem_lens_polar_of_abs_le {ρ r R a t : ℝ} (hρ : 0 ≤ ρ)
    (ha : (ρ : ℂ) * exp ((a : ℂ) * I) - 1 ∈ leftDisk r ∩ rightDisk R)
    (haπ : |a| ≤ π) (ht : |t| ≤ |a|) :
    (ρ : ℂ) * exp ((t : ℂ) * I) - 1 ∈ leftDisk r ∩ rightDisk R := by
  have hcos : Real.cos a ≤ Real.cos t := by
    rw [← Real.cos_abs a, ← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) haπ ht
  obtain ⟨hl, hr⟩ := ha
  have hdist (θ : ℝ) : dist ((ρ : ℂ) * exp ((θ : ℂ) * I) - 1) leftCenter = ρ := by
    rw [leftCenter, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_mul,
      norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
  change dist _ leftCenter ≤ r at hl
  change dist _ rightCenter ≤ R at hr
  have hr₀ := dist_nonneg.trans hr
  constructor
  · change dist _ leftCenter ≤ r
    rwa [hdist t, ← hdist a]
  · change dist _ (1 : ℂ) ≤ R
    apply (pow_le_pow_iff_left₀ dist_nonneg hr₀ two_ne_zero).1
    rw [dist_polar_sub_one_sq]
    have hs := pow_le_pow_left₀ dist_nonneg hr 2
    rw [rightCenter, dist_polar_sub_one_sq] at hs
    linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ 4 * ρ by positivity)]

private theorem mem_of_between_int {P : ℤ → Prop} (m : ℤ) (h0 : P 0)
    (hpos : ∀ j : ℤ, 0 ≤ j → j < m → P j → P (j + 1))
    (hneg : ∀ j : ℤ, m < j → j ≤ 0 → P j → P (j - 1)) : P m := by
  refine (Int.induction_on (motive := fun j ↦ j ∈ uIcc 0 m → P j) m
    (fun _ ↦ h0) ?_ ?_) right_mem_uIcc
  · intro j ih hj
    have hj' := mem_uIcc.1 hj
    have hcast : (0 : ℤ) ≤ j := Int.natCast_nonneg _
    have hjm : (j : ℤ) < m := by omega
    exact hpos j hcast hjm (ih (mem_uIcc_of_le hcast hjm.le))
  · intro j ih hj
    have hj' := mem_uIcc.1 hj
    have hcast : -(j : ℤ) ≤ 0 := neg_nonpos.2 (Int.natCast_nonneg _)
    have hmj : m < -(j : ℤ) := by omega
    exact hneg (-j) hmj hcast (ih (mem_uIcc_of_ge hmj.le hcast))

private theorem left_iterate_mem_of_step_closed {n : ℕ} (hn : n ≠ 0) {r R : ℝ}
    {S : Set ℂ} (hS : S ⊆ leftDisk r ∩ rightDisk R)
    (hnext : ∀ z ∈ S, rotation n leftCenter z ∈ leftDisk r ∩ rightDisk R →
      rotation n leftCenter z ∈ S)
    (hprev : ∀ z ∈ S, ∀ w ∈ leftDisk r ∩ rightDisk R, rotation n leftCenter w = z → w ∈ S)
    {z : ℂ} (hz : z ∈ S) (k : ℕ)
    (hk : (rotation n leftCenter)^[k] z ∈ leftDisk r ∩ rightDisk R) :
    (rotation n leftCenter)^[k] z ∈ S := by
  set w := z + 1
  set w' := (rotation n leftCenter)^[k] z + 1
  let θ : ℝ := 2 * π / n
  have hθpos : 0 < θ := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    positivity
  have hθ : ((θ : ℝ) : ℂ) * I = 2 * π * I / n := by
    push_cast [θ]
    ring
  have hrot : w' = exp (-((k : ℂ) * ((θ : ℂ) * I))) * w := by
    have hpow : exp (-(2 * π * I / n)) ^ k = exp (-((k : ℂ) * ((θ : ℂ) * I))) := by
      rw [← exp_nat_mul, hθ, mul_neg]
    simp only [w', w, iterate_rotation, leftCenter, sub_neg_eq_add, hpow]
    ring
  by_cases hw : w = 0
  · have he : (rotation n leftCenter)^[k] z = z := by
      have h := hrot
      rw [hw, mul_zero] at h
      exact add_right_cancel (h.trans hw.symm)
    rwa [he]
  have hnorm : ‖w'‖ = ‖w‖ := by
    rw [hrot, norm_mul, show -((k : ℂ) * ((θ : ℂ) * I)) = ((-(k : ℝ) * θ : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  have he : exp (arg w' * I) = exp (arg w * I - k * ((θ : ℂ) * I)) := by
    refine mul_left_cancel₀ (a := (‖w‖ : ℂ)) (by exact_mod_cast norm_ne_zero_iff.2 hw) ?_
    conv_lhs => rw [← hnorm, norm_mul_exp_arg_mul_I]
    rw [hrot, sub_eq_add_neg, exp_add]
    calc
      _ = exp (-((k : ℂ) * ((θ : ℂ) * I))) * (↑‖w‖ * exp (arg w * I)) := by
        rw [norm_mul_exp_arg_mul_I]
      _ = _ := by ring
  obtain ⟨i, hi⟩ := exp_eq_exp_iff_exists_int.1 he
  let m := i * (n : ℤ) - (k : ℤ)
  have harg : arg w' = arg w + (m : ℝ) * θ := by
    have hre := congrArg im hi
    norm_num [mul_im, mul_re] at hre
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    calc
      arg w' = arg w - (k : ℝ) * θ + (i : ℝ) * (2 * π) := by linarith only [hre]
      _ = arg w + (m : ℝ) * θ := by push_cast [m, θ]; field_simp; ring
  let angle (j : ℤ) : ℝ := arg w + (j : ℝ) * θ
  let point (j : ℤ) : ℂ := (‖w‖ : ℂ) * exp ((angle j : ℂ) * I) - 1
  have hp0 : point 0 = z := by simp [point, angle, norm_mul_exp_arg_mul_I, w]
  have hpm : point m = (rotation n leftCenter)^[k] z := by
    simp only [point, show angle m = arg w' from harg.symm, ← hnorm, norm_mul_exp_arg_mul_I,
      w', add_sub_cancel_right]
  have hstep (j : ℤ) : rotation n leftCenter (point (j + 1)) = point j := by
    have ha : ((angle (j + 1) : ℝ) : ℂ) * I =
        ((angle j : ℝ) : ℂ) * I + (θ : ℂ) * I := by push_cast [angle]; ring
    simp only [rotation, leftCenter, point, sub_neg_eq_add, sub_add_cancel, ← hθ, ha, exp_add]
    rw [show exp (-((θ : ℂ) * I)) * (↑‖w‖ *
        (exp (↑(angle j) * I) * exp (↑θ * I))) =
        (‖w‖ : ℂ) * exp (↑(angle j) * I) *
          (exp (↑θ * I) * exp (-(↑θ * I))) by ring, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    ring
  have hmem (j : ℤ) (hj : j ∈ uIcc 0 m) : point j ∈ leftDisk r ∩ rightDisk R := by
    have hmono : Monotone angle := fun a b hab ↦
      add_le_add_right
        (mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab) hθpos.le) _
    have habs : |angle j| ≤ max |arg w| |arg w'| := by
      have h0 : angle 0 = arg w := by simp [angle]
      have hm : angle m = arg w' := harg.symm
      have hangle : angle j ∈ uIcc (arg w) (arg w') := by
        simpa only [h0, hm] using hmono.mapsTo_uIcc hj
      exact abs_le.2 (uIcc_subset_Icc (abs_le.1 (le_max_left |arg w| |arg w'|))
        (abs_le.1 (le_max_right |arg w| |arg w'|)) hangle)
    rcases le_total |arg w| |arg w'| with h | h
    · rw [max_eq_right h] at habs
      apply mem_lens_polar_of_abs_le (norm_nonneg w) ?_ (abs_arg_le_pi w') habs
      simpa only [← hnorm, norm_mul_exp_arg_mul_I, w', add_sub_cancel_right] using hk
    · rw [max_eq_left h] at habs
      apply mem_lens_polar_of_abs_le (norm_nonneg w) ?_ (abs_arg_le_pi w) habs
      simpa only [norm_mul_exp_arg_mul_I, w, add_sub_cancel_right] using hS hz
  rw [← hpm]
  refine mem_of_between_int (P := fun j ↦ point j ∈ S) m (hp0 ▸ hz) ?_ ?_
  · intro j hj hjm hS'
    exact hprev _ hS' _ (hmem _ (mem_uIcc_of_le (by omega) (by omega))) (hstep j)
  · intro j hjm hj hS'
    have heq : rotation n leftCenter (point j) = point (j - 1) := by
      simpa only [sub_add_cancel] using hstep (j - 1)
    rw [← heq]
    apply hnext _ hS'
    rw [heq]
    exact hmem _ (mem_uIcc_of_ge (by omega) (by omega))

private theorem neg_mem_lens_iff {z : ℂ} {r R : ℝ} :
    -z ∈ leftDisk r ∩ rightDisk R ↔ z ∈ leftDisk R ∩ rightDisk r := by
  simp only [mem_inter_iff, leftDisk, rightDisk, leftCenter, rightCenter, mem_closedBall,
    dist_eq_norm]
  rw [show -z - (-1 : ℂ) = -(z - 1) by ring, show -z - 1 = -(z - (-1 : ℂ)) by ring,
    norm_neg, norm_neg, and_comm]

private theorem rotation_left_neg (n : ℕ) (z : ℂ) :
    rotation n leftCenter (-z) = -rotation n rightCenter z := by
  simp only [rotation, leftCenter, rightCenter]
  ring

private theorem right_iterate_mem_of_step_closed {n : ℕ} (hn : n ≠ 0) {r R : ℝ}
    {S : Set ℂ} (hS : S ⊆ leftDisk r ∩ rightDisk R)
    (hnext : ∀ z ∈ S, rotation n rightCenter z ∈ leftDisk r ∩ rightDisk R →
      rotation n rightCenter z ∈ S)
    (hprev : ∀ z ∈ S, ∀ w ∈ leftDisk r ∩ rightDisk R, rotation n rightCenter w = z → w ∈ S)
    {z : ℂ} (hz : z ∈ S) (k : ℕ)
    (hk : (rotation n rightCenter)^[k] z ∈ leftDisk r ∩ rightDisk R) :
    (rotation n rightCenter)^[k] z ∈ S := by
  let T : Set ℂ := {w | -w ∈ S}
  have hiter (k : ℕ) :
      (rotation n leftCenter)^[k] (-z) = -(rotation n rightCenter)^[k] z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotation_left_neg]
  have hrot (w : ℂ) : -(rotation n leftCenter w) = rotation n rightCenter (-w) := by
    simpa using congrArg Neg.neg (rotation_left_neg n (-w))
  have hT : T ⊆ leftDisk R ∩ rightDisk r := fun w hw ↦ neg_mem_lens_iff.1 (hS hw)
  have hnextT (w) (hw : w ∈ T) (h : rotation n leftCenter w ∈ leftDisk R ∩ rightDisk r) :
      rotation n leftCenter w ∈ T := by
    change -(rotation n leftCenter w) ∈ S
    rw [hrot]
    exact hnext (-w) hw (hrot w ▸ neg_mem_lens_iff.2 h)
  have hprevT (w) (hw : w ∈ T) (v) (hv : v ∈ leftDisk R ∩ rightDisk r)
      (he : rotation n leftCenter v = w) : v ∈ T :=
    hprev (-w) hw (-v) (neg_mem_lens_iff.2 hv)
      ((hrot v).symm.trans (congrArg Neg.neg he))
  have hnegz : -z ∈ T := by simpa [T] using hz
  have hnegk : (rotation n leftCenter)^[k] (-z) ∈ leftDisk R ∩ rightDisk r := by
    rw [hiter]
    exact neg_mem_lens_iff.2 hk
  have h := left_iterate_mem_of_step_closed hn hT hnextT hprevT hnegz k hnegk
  rw [hiter] at h
  simpa [T] using h

/-- A subset of the intersection of two disks closed under consecutive forward and backward
turns about a centre contains every point of those rotation cycles in the intersection. -/
theorem iterate_rotation_mem_of_lens_steps_of_radii {n : ℕ} (hn : n ≠ 0) {r R : ℝ}
    {c : ℂ} (hc : c = leftCenter ∨ c = rightCenter)
    {S : Set ℂ} (hS : S ⊆ leftDisk r ∩ rightDisk R)
    (hnext : ∀ z ∈ S, rotation n c z ∈ leftDisk r ∩ rightDisk R → rotation n c z ∈ S)
    (hprev : ∀ z ∈ S, ∀ w ∈ leftDisk r ∩ rightDisk R, rotation n c w = z → w ∈ S)
    {z : ℂ} (hz : z ∈ S) (k : ℕ)
    (hk : (rotation n c)^[k] z ∈ leftDisk r ∩ rightDisk R) :
    (rotation n c)^[k] z ∈ S := by
  rcases hc with rfl | rfl
  · exact left_iterate_mem_of_step_closed hn hS hnext hprev hz k hk
  · exact right_iterate_mem_of_step_closed hn hS hnext hprev hz k hk

/-- A subset of the lens closed under consecutive forward and backward turns about a centre
contains every point of those generator cycles that lies in the lens. -/
theorem iterate_rotation_mem_of_lens_steps {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {c : ℂ} (hc : c = leftCenter ∨ c = rightCenter)
    {S : Set ℂ} (hS : S ⊆ leftDisk r ∩ rightDisk r)
    (hnext : ∀ z ∈ S, rotation n c z ∈ leftDisk r ∩ rightDisk r → rotation n c z ∈ S)
    (hprev : ∀ z ∈ S, ∀ w ∈ leftDisk r ∩ rightDisk r, rotation n c w = z → w ∈ S)
    {z : ℂ} (hz : z ∈ S) (k : ℕ)
    (hk : (rotation n c)^[k] z ∈ leftDisk r ∩ rightDisk r) :
    (rotation n c)^[k] z ∈ S :=
  iterate_rotation_mem_of_lens_steps_of_radii hn hc hS hnext hprev hz k hk

end TDCSG

end
