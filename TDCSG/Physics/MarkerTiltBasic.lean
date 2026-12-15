/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRate
import Mathlib.Tactic

/-! # Two logical modes of the reflected ten-column encoder -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerTilt

open MarkerRate PairedLoss.Examples LossCirculation RouteOverlap

/-- The projection onto the antisymmetric combination of logical columns eight and nine. -/
def neg : Matrix (Fin 10) (Fin 10) ℂ := (1 / 2 : ℂ) • (1 - shift true)

/-- The projection onto the symmetric combination of logical columns eight and nine. -/
def sym : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.of fun i j ↦ if 8 ≤ i.val ∧ 8 ≤ j.val then 1 / 2 else 0

/-- The amplitudes in one sector, with independent weights for the two last-column modes. -/
def weights (u b : ℝ) : Matrix (Fin 10) (Fin 10) ℂ :=
  amplitude • 1 + ((u : ℂ) - amplitude) • neg + ((b : ℂ) - amplitude) • sym

/-- An encoder with amplitudes `u, v` on the antisymmetric mode and `b, c` on the
symmetric mode, each pair ordered by erased sector. -/
def both (u v b c : ℝ) : Matrix (Fin 27) (Fin 10) ℂ :=
  sector false * weights u b + sector true * weights v c

/-- Vary only the antisymmetric mode. -/
def singleMode (u v : ℝ) : Matrix (Fin 27) (Fin 10) ℂ :=
  both u v (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2))

private theorem exchange_symm (t : Bool) (i j : Fin 10) :
    exchange t i = j ↔ exchange t j = i :=
  (by decide : ∀ s x y, exchange s x = y ↔ exchange s y = x) t i j

private theorem shift_adjoint (t : Bool) : (shift t)ᴴ = shift t := by
  ext i j
  simp [shift, write_apply, exchange_symm t i j]

private theorem neg_adjoint : negᴴ = neg := by
  simp [neg, shift_adjoint]

private theorem sym_adjoint : symᴴ = sym := by
  ext i j
  by_cases h : 8 ≤ i.val ∧ 8 ≤ j.val
  · norm_num [sym, h, h.1, h.2, Complex.star_def]
  · have h' : ¬ (8 ≤ j.val ∧ 8 ≤ i.val) := fun h' ↦ h h'.symm
    simp [sym, h, h']

private theorem neg_mul_neg : neg * neg = neg := by
  unfold neg
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, shift_self, smul_sub]
  module

private theorem tail_card : (Finset.univ.filter fun k : Fin 10 ↦ 8 ≤ k.val).card = 2 := by
  decide

private theorem sym_mul_sym : sym * sym = sym := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : 8 ≤ i.val ∧ 8 ≤ j.val
  · have he (k : Fin 10) : sym i k * sym k j = if 8 ≤ k.val then 1 / 4 else 0 := by
      by_cases hk : 8 ≤ k.val <;> norm_num [sym, h.1, h.2, hk]
    simp only [he]
    rw [← Finset.sum_filter, Finset.sum_const, tail_card]
    norm_num [sym, h]
  · rcases not_and_or.mp h with hi | hj
    · simp [sym, hi]
    · simp [sym, hj]

private theorem shift_mul_sym (t : Bool) : shift t * sym = sym := by
  ext i j
  have h (k : Fin 10) : shift t i k = if k = exchange t i then 1 else 0 := by
    simp only [shift, write_apply, (exchange_symm t k i).trans eq_comm]
  have he : 8 ≤ (exchange t i).val ↔ 8 ≤ i.val :=
    (by decide : ∀ s k, 8 ≤ (exchange s k).val ↔ 8 ≤ k.val) t i
  simp only [Matrix.mul_apply, h, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  simp [sym, he]

private theorem neg_mul_sym : neg * sym = 0 := by
  simp [neg, Matrix.sub_mul, shift_mul_sym]

private theorem sym_mul_neg : sym * neg = 0 := by
  simpa only [conjTranspose_mul, neg_adjoint, sym_adjoint, conjTranspose_zero]
    using congrArg conjTranspose neg_mul_sym

private theorem shift_mul_neg (t : Bool) :
    shift t * neg = if t then -neg else neg := by
  cases t
  · simp [shift_false]
  · simp only [neg, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, shift_self,
      ite_true, smul_sub]
    abel

theorem trace_neg : neg.trace = 1 := by
  norm_num [neg, trace_smul, trace_sub, trace_one, shift_true_trace, smul_eq_mul]

theorem trace_sym : sym.trace = 1 := by
  simp only [trace, diag_apply, sym, Matrix.of_apply, and_self, ← Finset.sum_filter,
    Finset.sum_const, tail_card]
  norm_num

private theorem neg_apply_of_lt {i : Fin 10} (hi : i.val < 8) (j : Fin 10) : neg i j = 0 := by
  have he : exchange true i = i :=
    (by decide : ∀ k : Fin 10, k.val < 8 → exchange true k = k) i hi
  have h : exchange true j = i ↔ i = j := (exchange_symm true j i).trans (by rw [he])
  simp only [neg, Matrix.smul_apply, Matrix.sub_apply, shift, write_apply, Matrix.one_apply,
    h, sub_self, smul_zero]

private theorem sym_apply_of_lt {i : Fin 10} (hi : i.val < 8) (j : Fin 10) : sym i j = 0 := by
  simp [sym, Nat.not_le_of_lt hi]

/-- A row occupied by either of the last two columns has the same erased bit in both routes. -/
theorem tail_lost_agree (r : Bool) (x : Fin 27) (i : Fin 10)
    (hi : 8 ≤ i.val) (hx : owner x = some i) : lost r x = lost false x :=
  (by decide : ∀ r' x' (i' : Fin 10), 8 ≤ i'.val →
    owner x' = some i' → lost r' x' = lost false x') r x i hi hx

private theorem wrong_sector_apply (r b : Bool) (y : Fin 27) (i : Fin 10) (hi : 8 ≤ i.val) :
    (lossBranch (lost r) (kept r) b * sector (!b)) y i = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases ho : owner x = some i
  · have he := tail_lost_agree r x i hi ho
    cases b <;> cases h : lost false x <;> simp [lossBranch, sector, he, h]
  · simp [sector, ho]

private theorem wrong_sector (r b : Bool) (B : Matrix (Fin 10) (Fin 10) ℂ)
    (hB : ∀ i : Fin 10, i.val < 8 → ∀ j, B i j = 0) :
    lossBranch (lost r) (kept r) b * (sector (!b) * B) = 0 := by
  rw [← Matrix.mul_assoc]
  ext y j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases lt_or_ge i.val 8 with hi | hi
  · rw [hB i hi, mul_zero]
  · rw [wrong_sector_apply r b y i hi, zero_mul]

/-- The antisymmetric mode has no component in the wrong erased sector. -/
theorem wrong_sector_neg (r b : Bool) :
    lossBranch (lost r) (kept r) b * (sector (!b) * neg) = 0 :=
  wrong_sector r b neg fun _ hi ↦ neg_apply_of_lt hi

/-- The symmetric mode has no component in the wrong erased sector. -/
theorem wrong_sector_sym (r b : Bool) :
    lossBranch (lost r) (kept r) b * (sector (!b) * sym) = 0 :=
  wrong_sector r b sym fun _ hi ↦ sym_apply_of_lt hi

private theorem amplitude_power : amplitude ^ 2 = (1 / 2 : ℂ) := by
  simpa [amplitude, pow_two] using amplitude_gram

private theorem weights_gram (u b : ℝ) :
    (weights u b)ᴴ * weights u b =
      (1 / 2 : ℂ) • (1 - neg - sym) + ((u : ℂ) ^ 2) • neg + ((b : ℂ) ^ 2) • sym := by
  have hc : conj amplitude = amplitude := by simp [amplitude]
  simp only [weights, conjTranspose_add, conjTranspose_smul, conjTranspose_one, neg_adjoint,
    sym_adjoint, Complex.star_def, map_sub, Complex.conj_ofReal, hc]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, neg_mul_neg, neg_mul_sym, sym_mul_neg, sym_mul_sym,
    smul_zero, add_zero, smul_sub]
  have h : amplitude * amplitude = (1 / 2 : ℂ) := by simpa [pow_two] using amplitude_power
  rw [← h]
  module

/-- Normalizing the two amplitude pairs makes the 27-by-10 encoder an isometry. -/
theorem both_isometry {u v b c : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (hbc : b ^ 2 + c ^ 2 = 1) :
    (both u v b c)ᴴ * both u v b c = 1 := by
  have h (j k : Bool) (X Y : Matrix (Fin 10) (Fin 10) ℂ) :
      (sector j * X)ᴴ * (sector k * Y) = if j = k then Xᴴ * Y else 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sector j)ᴴ, sector_gram]
    split <;> simp
  simp only [both, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, h, eq_self, ite_true,
    Bool.false_eq_true, Bool.true_eq_false, ite_false, zero_add, add_zero, weights_gram]
  have hu : ((u : ℂ) ^ 2) + ((v : ℂ) ^ 2) = 1 := by exact_mod_cast huv
  have hb : ((b : ℂ) ^ 2) + ((c : ℂ) ^ 2) = 1 := by exact_mod_cast hbc
  calc
    _ = ((1 / 2 : ℂ) + 1 / 2) • (1 - neg - sym) +
        (((u : ℂ) ^ 2) + ((v : ℂ) ^ 2)) • neg + (((b : ℂ) ^ 2) + ((c : ℂ) ^ 2)) • sym := by
      simp only [add_smul]
      abel
    _ = _ := by rw [hu, hb]; norm_num; abel

theorem singleMode_isometry {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    (singleMode u v)ᴴ * singleMode u v = 1 := by
  refine both_isometry huv ?_
  norm_num [Real.sq_sqrt]

private theorem packed_mode (r b : Bool) (B : Matrix (Fin 10) (Fin 10) ℂ)
    (hB : lossBranch (lost r) (kept r) b * (sector (!b) * B) = 0) :
    lossBranch (lost r) (kept r) b * (sector b * B) = sector b * (shift (r && b) * B) := by
  have h := congrArg (· * B) (packed r b)
  have ha : amplitude ≠ 0 := by simp [amplitude]
  apply (smul_right_injective _ ha)
  simp only [encoder, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, smul_add] at h
  cases b
  · simp only [Bool.not_false] at hB
    simpa only [hB, smul_zero, add_zero] using h
  · simp only [Bool.not_true] at hB
    simpa only [hB, smul_zero, zero_add] using h

private theorem both_expanded (u v b c : ℝ) :
    both u v b c = encoder + ((u : ℂ) - amplitude) • (sector false * neg) +
      ((v : ℂ) - amplitude) • (sector true * neg) +
      ((b : ℂ) - amplitude) • (sector false * sym) +
      ((c : ℂ) - amplitude) • (sector true * sym) := by
  simp only [both, weights, encoder, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add]
  abel

/-- Equal amplitudes in both modes recover the original ten-column encoder. -/
theorem both_balanced :
    both (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) =
      encoder := by
  rw [both_expanded]
  simp only [amplitude, sub_self, zero_smul, add_zero]

theorem packed_both (r e : Bool) (u v b c : ℝ) :
    lossBranch (lost r) (kept r) e * both u v b c =
      sector e * (shift (r && e) * (if e then weights v c else weights u b)) := by
  have hn := packed_mode r e neg (wrong_sector_neg r e)
  have hs := packed_mode r e sym (wrong_sector_sym r e)
  have hon := wrong_sector_neg r e
  have hos := wrong_sector_sym r e
  rw [both_expanded]
  simp only [Matrix.mul_add, Matrix.mul_smul, packed]
  cases e <;> simp_all [weights, Matrix.mul_add, Matrix.mul_smul]

/-- The decoder's occupied block is a weighted logical swap. All other blocks vanish. -/
theorem correct_both (r g e : Bool) (d : Bool ⊕ Fin 27) (u v b c : ℝ) :
    correct g d * (lossBranch (lost r) (kept r) e * both u v b c) =
      if d = Sum.inl e then shift ((r != g) && e) * (if e then weights v c else weights u b)
      else 0 := by
  rw [packed_both]
  cases d with
  | inl f =>
    rw [correct, Sum.elim_inl, Matrix.mul_assoc, ← Matrix.mul_assoc (sector f)ᴴ, sector_gram]
    by_cases h : f = e
    · subst f
      cases r <;> cases g <;> cases e <;> simp [shift_false, ← Matrix.mul_assoc, shift_self]
    · simp [h]
  | inr y =>
    rw [correct, Sum.elim_inr, Matrix.mul_assoc, ← Matrix.mul_assoc complement, complement_sector]
    simp

theorem trace_shift_weights (t : Bool) (u b : ℝ) :
    (shift t * weights u b).trace =
      ((8 * Real.sqrt (1 / 2) + b + if t then -u else u : ℝ) : ℂ) := by
  unfold weights
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, shift_mul_neg, shift_mul_sym]
  cases t <;>
    simp [shift_false, shift_true_trace, trace_add, trace_smul, trace_neg, trace_sym,
      amplitude, smul_eq_mul, trace_one] <;> ring

end TDCSG.Physics.MarkerTilt
