/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimumLower
public import TDCSG.Physics.MarkerOptimumModes
import Mathlib.Tactic

/-! # Joint decoding converse for two adjustable logical modes -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate MarkerTilt PairedLoss.Examples LossCirculation

variable {D Z : Type*} [Fintype D] [Fintype Z]
  (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ)

private def common (e : Bool) (b : ℝ) :=
  amplitude • traces d (sector e * bulk) + (b : ℂ) • traces d (sector e * sym)

private def changed (e : Bool) (u : ℝ) :=
  (u : ℂ) • traces d (sector e * MarkerTilt.neg)

omit [Fintype D] in
private theorem output (e r : Bool) (u b : ℝ) (x : EuclideanSpace ℂ Z) :
    traces d (sector e * (shift r * weights u b)) x =
      if r then common d e b x - changed d e u x else common d e b x + changed d e u x := by
  rw [shift_weights]
  cases r <;> ext i <;>
    simp [common, changed, traces, blocks, Matrix.mul_add, Matrix.mul_smul, trace_add,
      trace_smul, sub_eq_add_neg]

variable [DecidableEq Z] (hd : ∑ i, (d i)ᴴ * d i = 1)
section
include hd

private theorem common_le (e : Bool) (b : ℝ) (x : EuclideanSpace ℂ Z) :
    ‖common d e b x‖ ≤ (8 * Real.sqrt (1 / 2) + |b|) * ‖x‖ := by
  have hs : (sector e)ᴴ * sector e = 1 := by simp [sector_gram]
  have h₀ := traces_le d hd _ hs _ bulk_gram x
  have h₁ := traces_le d hd _ hs _ sym_gram x
  rw [trace_bulk, Complex.re_ofNat] at h₀
  rw [trace_sym, Complex.one_re, one_mul] at h₁
  rw [common, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, amplitude, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg b))).trans_eq (by ring)

private theorem changed_le (e : Bool) (u : ℝ) (x : EuclideanSpace ℂ Z) :
    ‖changed d e u x‖ ≤ |u| * ‖x‖ := by
  have hs : (sector e)ᴴ * sector e = 1 := by simp [sector_gram]
  have h := traces_le d hd _ hs _ neg_gram x
  rw [MarkerTilt.trace_neg, Complex.one_re, one_mul] at h
  rw [changed, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg u)

end

/-- Universal bound for a complete joint decoder with any real sector coefficients.
With both pairs normalized, the encoder is the isometry of `MarkerTilt.both_isometry`. -/
theorem joint_both_lower (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)
    (u v b c : ℝ) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ) (hd : ∑ i, (d i)ᴴ * d i = 1) :
    1 - rating ((1 - bias a z) / 2) |u| |v| |b| |c| / 100 ≤
      infidelity lost kept a z (both u v b c) d := by
  have h₀ (r : Bool) (x : EuclideanSpace ℂ Z) :
      ‖traces d (lossBranch (lost r) (kept r) false * both u v b c) x‖ ≤
      (8 * Real.sqrt (1 / 2) + |b| + |u|) * ‖x‖ := by
    rw [packed_both, Bool.and_false, ite_eq_right Bool.false_ne_true, output,
      ite_eq_right Bool.false_ne_true, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (common_le d hd false b x)
      (changed_le d hd false u x))
  have h₁ (r : Bool) (x : EuclideanSpace ℂ Z) :
      traces d (lossBranch (lost r) (kept r) true * both u v b c) x =
        if r then common d true c x - changed d true v x
        else common d true c x + changed d true v x := by
    rw [packed_both, Bool.and_true, ite_eq_left rfl, output]
  have h := joint_lower_of_traces lost kept a ha z hz _ d _ _ h₀ h₁
    (common_le d hd true c) (changed_le d hd true v)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  refine le_trans (le_of_eq ?_) h
  unfold rating
  ring

/-- No finite complete joint decoder on marker and receiver can beat this value
with the original isometry. The decoder may couple all sectors and logical modes. -/
theorem joint_lower (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ) (hd : ∑ i, (d i)ᴴ * d i = 1) :
    9 / 100 * (1 - bias a v) ≤ infidelity lost kept a v encoder d := by
  let p := Real.sqrt (1 / 2)
  have hp : p ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h := joint_both_lower a ha v hv p p p p d hd
  rw [both_balanced, abs_of_nonneg (show 0 ≤ p from Real.sqrt_nonneg _), rating] at h
  refine le_trans (le_of_eq ?_) h
  change 9 / 100 * (1 - bias a v) = 1 -
    ((8 * p + p + p) ^ 2 + (1 - (1 - bias a v) / 2) * (8 * p + p + p) ^ 2 +
      (1 - bias a v) / 2 * (8 * p + p - p) ^ 2) / 100
  linear_combination (182 / 100 + 18 / 100 * bias a v) * hp

end TDCSG.Physics.MarkerOptimum
