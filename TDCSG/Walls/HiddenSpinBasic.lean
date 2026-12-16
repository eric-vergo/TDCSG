/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReference
import all TDCSG.Tiling.SpinReferenceChannel
import all TDCSG.Tiling.SpinFlipExample

/-! # A cyclic frame for a hidden qubit loss -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip
open TDCSG.Tiling.SpinReference

namespace TDCSG.Walls.HiddenSpin

/-- The receiver always sees slots one and two in the same local register. -/
abbrev Receiver (B : Type) [Fintype B] := Decoder (Fin 2) (Kept 0) B

/-- Write the lost bit first, followed by its next two cyclic neighbours. -/
def cyclic (V : Code) (t : Fin 3) : Code := fun i w ↦ V i (fun j ↦ w (j - t))

/-- In increasing order the two retained slots are exchanged exactly at loss one. -/
def increasing (V : Code) (t : Fin 3) : Code :=
  if t = 1 then fun i w ↦ V i ![w 1, w 0, w 2] else cyclic V t

/-- The three successive powers of the positive cubic root of unity. -/
def χ : Fin 3 → ℂ := ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2]

/-- Product of the local phases at sites one and two. -/
def mask (b c : Bool) : ℂ :=
  (if b then conj (χ 1) else 1) * (if c then conj (χ 2) else 1)

/-- Apply the diagonal phases before losing any qubit. -/
def encoder : Code := fun i w ↦ mask (w 1) (w 2) * sixWordCode i w

/-- Fix the encoder, environment and decoder before the choice of lost site. -/
def Possible (P : {B : Type} → [Fintype B] → Code → (t : Fin 3) →
    Decoder (Fin 2) (Kept t) B → ℝ → Prop) (d : ℝ) : Prop :=
  ∃ V, IsCode V ∧ ∃ (B : Type) (_ : Fintype B) (D : Receiver B), ∀ t, P (cyclic V t) 0 D d

/-- Bell guarantees for one given family of local registers. -/
def Scores (V : Fin 3 → Code) : Set ℝ :=
  {d | ∃ (B : Type) (_ : Fintype B) (D : Receiver B), ∀ t, d ≤ bell (V t) 0 D}

theorem χ_unit (t : Fin 3) : χ t * conj (χ t) = 1 := unit t

theorem χ_add (s t : Fin 3) : χ (s + t) = χ s * χ t := by
  have h : χ 2 = conj (χ 1) := phaseRoot_sq
  have h' : χ 1 * χ 1 = χ 2 := (pow_two _).symm
  have h'' : χ 2 * χ 2 = χ 1 := by rw [h, ← map_mul, h', h, starRingEnd_self_apply]
  have hc : χ 1 * χ 2 = 1 := by rw [h, χ_unit]
  fin_cases s <;> fin_cases t <;>
    first | exact h'.symm | exact h''.symm | exact hc.symm |
      exact hc.symm.trans (mul_comm _ _) | exact (one_mul (χ 0)).symm |
      exact (one_mul (χ 1)).symm | exact (one_mul (χ 2)).symm |
      exact (mul_one (χ 1)).symm | exact (mul_one (χ 2)).symm

theorem χ_sum : χ 0 + χ 1 + χ 2 = 0 := phase_sum

theorem mask_unit (b c : Bool) : conj (mask b c) * mask b c = 1 := by
  cases b <;> cases c <;> simp [mask, χ_unit, mul_mul_mul_comm (χ 1) (χ 2)]

theorem isCode : IsCode encoder := by
  intro i j
  rw [← sixWordCode_isCode i j]
  apply Finset.sum_congr rfl
  intro w _
  simp [encoder, mul_mul_mul_comm (conj (mask _ _)) _ (mask _ _), mask_unit]

theorem support (w : Word 3) :
    (∃ i, encoder i w ≠ 0) ↔ w ∈ Set.range sixWordTable := by
  have h := right_ne_zero_of_mul_eq_one (mask_unit (w 1) (w 2))
  rw [← sixWordCode_support]
  simp [encoder, h]

/-- Single excitation for zero, single hole for one. -/
def minor (i : Fin 2) (j : Fin 3) : Word 3 :=
  fun k ↦ (i == 1) ^^ (j == k)

set_option linter.flexible false in
/-- Both columns have the same three amplitudes in complementary positions. -/
theorem amplitude (i : Fin 2) (j : Fin 3) :
    encoder i (minor i j) = conj (χ j) * ((Real.sqrt 3 / 3 : ℝ) : ℂ) := by
  have h : χ 2 = conj (χ 1) := phaseRoot_sq
  have h' : χ 1 * χ 1 = conj (χ 1) := (pow_two _).symm.trans h
  have h'' : conj (χ 1) * conj (χ 1) = χ 1 := by rw [← map_mul, h', starRingEnd_self_apply]
  have h₀ : χ 0 = 1 := rfl
  have hc := χ_unit 1
  change mask _ _ * codeWith χ _ _ = _
  fin_cases i <;> fin_cases j <;>
    simp [minor, mask, codeWith, h₀, h, TDCSG.Tiling.SpinFlip.q,
      mul_comm (conj (χ 1)) (χ 1), hc] <;>
    first | linear_combination ((Real.sqrt 3 : ℂ) / 3) * h' |
      linear_combination ((Real.sqrt 3 : ℂ) / 3) * h''

theorem cyclic_encoder (t : Fin 3) (i : Fin 2) (w : Word 3) :
    cyclic encoder t i w = conj (χ t) * encoder i w := by
  have hc : ∀ w : Word 3, (∃ j, w = minor i j) ∨
      (encoder i w = 0 ∧ cyclic encoder t i w = 0) := by
    intro z
    obtain ⟨⟨a, b, c⟩, rfl⟩ := wordEquiv.symm.surjective z
    fin_cases i <;> cases a <;> cases b <;> cases c <;>
      first | left; exact ⟨0, by decide⟩ | left; exact ⟨1, by decide⟩ |
      left; exact ⟨2, by decide⟩ |
      right; fin_cases t <;> exact ⟨mul_zero _, mul_zero _⟩
  rcases hc w with ⟨j, rfl⟩ | ⟨h, h'⟩
  · have hm : (fun k ↦ minor i j (k - t)) = minor i (t + j) := by
      exact (by decide : ∀ (i : Fin 2) (j t : Fin 3),
        (fun k ↦ minor i j (k - t)) = minor i (t + j)) i j t
    unfold cyclic
    rw [hm, amplitude, amplitude, χ_add, map_mul, mul_assoc]
  rw [h, h', mul_zero]

/-- Relabelling before loss zero preserves the original erased Gram matrices. -/
theorem gram_cyclic (V : Code) (t : Fin 3) (i j : Fin 2) (a b : Bool) :
    gram (cyclic V t) 0 i j a b = gram V t i j a b := by
  have h (i : Fin 2) (a : Bool) (z : Bool × Bool) :
      branch (cyclic V t) {0} i (fun _ ↦ a) (pair 0 z) =
        branch V {t} i (fun _ ↦ a) (pair t z) := by
    unfold branch cyclic
    congr 1
    funext k
    fin_cases t <;> fin_cases k <;> rfl
  unfold gram unitGram TDCSG.Physics.Code.overlap
  rw [← (pair 0).sum_comp, ← (pair t).sum_comp]
  simp only [h]

theorem cyclic_isCode {V : Code} (hc : IsCode V) (t : Fin 3) : IsCode (cyclic V t) := by
  intro i j
  rw [← hc i j, ← sum_unitGram (cyclic V t) {0}, ← sum_unitGram V {t},
    ← (bit 0).sum_comp, ← (bit t).sum_comp]
  exact Finset.sum_congr rfl fun a _ ↦ gram_cyclic V t i j a a

/-- Select the site before any choice of receiver, even with a disclosed label. -/
theorem obstruction {V : Code} (hc : IsCode V) :
    ∃ t, ∀ (B : Type) [Fintype B] (D : Receiver B),
      bell (cyclic V t) 0 D ≤ (2 + Real.sqrt 3) / 4 := by
  obtain ⟨t, ht⟩ := exists_leak hc
  have hl : 1 / 6 ≤ leak (cyclic V t) 0 := by simpa only [leak, gram_cyclic] using ht
  refine ⟨t, fun B _ D ↦ le_of_not_gt fun h ↦ ?_⟩
  exact h.ne (at_threshold (cyclic_isCode hc t) hl D h.le).2.symm

end TDCSG.Walls.HiddenSpin
