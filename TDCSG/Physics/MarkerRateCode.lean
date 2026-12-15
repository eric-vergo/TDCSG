/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateBasic
import Mathlib.Tactic

/-! # The ten-column code and the two orthogonal output sectors -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss.Examples LossCirculation RouteOverlap

/-- Amplitude of either erased sector. -/
def amplitude : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)

theorem amplitude_gram : conj amplitude * amplitude = 1 / 2 := by
  simpa [amplitude] using congrArg (fun x : ℝ ↦ (x : ℂ))
    (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))

theorem amplitude_sq : ‖amplitude‖ ^ 2 = 1 / 2 := by
  simp [amplitude, Real.sq_sqrt]

/-- Owner of each occupied row in the ten-column construction. -/
def owner (x : Fin 27) : Option (Fin 10) :=
  if h : 9 ≤ x.val ∧ x.val < 17 then some ⟨x.val - 9, by omega⟩
  else if h : 17 ≤ x.val ∧ x.val < 25 then some ⟨x.val - 17, by omega⟩
  else if x.val = 0 ∨ x.val = 8 ∨ x.val = 25 then some 8
  else if x.val = 1 ∨ x.val = 7 ∨ x.val = 26 then some 9 else none

/-- Number of quarters of the input column placed on an occupied row. -/
def quarters (x : Fin 27) : ℕ := if x.val < 9 then 1 else 2

theorem balanced (b : Bool) (i : Fin 10) :
    (∑ x ∈ Finset.univ.filter (fun x ↦ lost false x = b ∧ owner x = some i), quarters x) = 2 :=
  (by decide : ∀ (c : Bool) (j : Fin 10),
    (∑ x ∈ Finset.univ.filter (fun x ↦ lost false x = c ∧ owner x = some j), quarters x) = 2) b i

/-- Isometry into the receiver sector of erased bit `b`. -/
def sector (b : Bool) : Matrix (Fin 27) (Fin 10) ℂ :=
  Matrix.of fun x i ↦ if lost false x = b ∧ owner x = some i then
    (Real.sqrt (quarters x / 2 : ℝ) : ℝ) else 0

theorem sector_gram (b c : Bool) :
    (sector b)ᴴ * sector c = if b = c then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases he : b = c ∧ i = j
  · obtain ⟨rfl, rfl⟩ := he
    have hw (x : Fin 27) : conj (sector b x i) * sector b x i =
        if lost false x = b ∧ owner x = some i then (quarters x : ℂ) / 2 else 0 := by
      by_cases hx : lost false x = b ∧ owner x = some i
      · simpa [sector, hx] using congrArg (fun u : ℝ ↦ (u : ℂ))
          (Real.mul_self_sqrt (show 0 ≤ (quarters x : ℝ) / 2 by positivity))
      · simp [sector, hx]
    simp only [conjTranspose_apply, Complex.star_def, hw, eq_self, ite_true, Matrix.one_apply_eq]
    rw [← Finset.sum_filter, ← Finset.sum_div, ← Nat.cast_sum, balanced]
    norm_num
  · have hz (x : Fin 27) : conj (sector b x i) * sector c x j = 0 := by
      by_cases hx : lost false x = b ∧ owner x = some i
      · have hn : ¬ (lost false x = c ∧ owner x = some j) := fun h ↦
          he ⟨hx.1.symm.trans h.1, Option.some.inj (hx.2.symm.trans h.2)⟩
        simp [sector, hn]
      · simp [sector, hx]
    simp only [conjTranspose_apply, Complex.star_def, hz, Finset.sum_const_zero]
    by_cases hbc : b = c
    · have hij : i ≠ j := fun h ↦ he ⟨hbc, h⟩
      simp [hbc, hij]
    · simp [hbc]

/-- The two sectors occur with equal weight. -/
def encoder : Matrix (Fin 27) (Fin 10) ℂ := amplitude • (sector false + sector true)

theorem encoder_isometry : encoderᴴ * encoder = 1 := by
  rw [encoder, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, amplitude_gram, conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add]
  simp only [sector_gram, Bool.false_eq_true, Bool.true_eq_false, eq_self, ite_true, ite_false,
    zero_add, add_zero, smul_add]
  rw [← add_smul]
  norm_num

/-- The logical transposition on the last two columns. -/
def exchange (t : Bool) : Equiv.Perm (Fin 10) := if t then Equiv.swap 8 9 else Equiv.refl _

/-- The receiver action of the route on one sector. -/
def shift (t : Bool) : Matrix (Fin 10) (Fin 10) ℂ := write (exchange t)

theorem shift_gram (t : Bool) : (shift t)ᴴ * shift t = 1 :=
  write_gram _ (exchange t).injective

theorem shift_false : shift false = 1 := by
  ext i j
  simp [shift, write_apply, exchange, Matrix.one_apply, eq_comm]

theorem shift_true_trace : (shift true).trace = 8 := by
  have ht : (Finset.univ.filter fun i ↦ exchange true i = i).card = 8 := by decide
  simp only [trace, diag_apply, shift, write_apply, ← Finset.sum_filter, Finset.sum_const,
    ht, nsmul_eq_mul, mul_one]
  norm_num

theorem shift_self (t : Bool) : shift t * shift t = 1 := by
  have h : (shift t)ᴴ = shift t := by
    ext i j
    have he : exchange t i = j ↔ exchange t j = i :=
      (by decide : ∀ (u : Bool) (x y : Fin 10), exchange u x = y ↔ exchange u y = x) t i j
    simp [shift, write_apply, he]
  simpa only [h] using shift_gram t

/-- Exactly one route and sector combination exchanges the last two columns. -/
theorem packed (r b : Bool) : lossBranch (lost r) (kept r) b * encoder =
    amplitude • (sector b * shift (r && b)) := by
  have invol : Function.Involutive (kept r) :=
    (by decide : ∀ s x, kept s (kept s x) = x) r
  ext y i
  have hl : lost r (kept r y) = lost false y :=
    (by decide : ∀ s x, lost s (kept s x) = lost false x) r y
  have hq : quarters (kept r y) = quarters y :=
    (by decide : ∀ s x, quarters (kept s x) = quarters x) r y
  have ho : lost false y = b →
      (owner (kept r y) = some i ↔ owner y = some (exchange (r && b) i)) :=
    (by decide : ∀ s x c j, lost false x = c →
      (owner (kept s x) = some j ↔ owner x = some (exchange (s && c) j))) r y b i
  rw [Matrix.mul_apply, Finset.sum_eq_single (kept r y)]
  · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (exchange (r && b) i)]
    · have he : encoder (kept r y) i = amplitude *
          if owner (kept r y) = some i then (Real.sqrt (quarters y / 2 : ℝ) : ℂ) else 0 := by
        cases ht : lost false (kept r y) <;> simp [encoder, sector, ht, hq]
      by_cases h : lost false y = b
      · simp [lossBranch, hl, h, invol y, he, ho h, sector, shift, write_apply]
      · simp [lossBranch, hl, h, sector]
    · intro j _ hj
      simp [shift, write_apply, Ne.symm hj]
    · simp
  · intro x _ hx
    have h : kept r x ≠ y := fun e ↦ hx ((invol x).symm.trans (congrArg (kept r) e))
    simp [lossBranch, h]
  · simp

end TDCSG.Physics.MarkerRate
