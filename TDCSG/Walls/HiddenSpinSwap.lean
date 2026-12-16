/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.HiddenSpinFixed
import all TDCSG.Tiling.SpinReferenceChannel

/-! # The cost of a transposition in increasing order -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip
open TDCSG.Tiling.SpinReference

namespace TDCSG.Walls.HiddenSpin

variable {B : Type} [Fintype B]

/-- Exchanging the two survivors exchanges just the two overlapping branches. -/
def swapOdd (t : Fin 3) (z : Fin 2 × Bool) : Fin 2 × Bool :=
  if t = 1 ∧ (z.1 == 1) = z.2 then (1 - z.1, !z.2) else z

private theorem row_eq (a b c : Bool) (i : Fin 2) :
    cut encoder i a (pair 0 (b, c)) = encoder i ![a, b, c] := by
  unfold cut branch
  apply congrArg (encoder i)
  funext k
  fin_cases k <;> rfl

private theorem row_swap (i : Fin 2) (a b c : Bool) :
    encoder i ![a, c, b] =
      encoder (swapOdd 1 (i, a)).1 ![(swapOdd 1 (i, a)).2, b, c] := by
  have h (i : Fin 2) (j : Fin 3) :
      encoder i (minor i j) = encoder (1 - i) (minor (1 - i) j) := by rw [amplitude, amplitude]
  fin_cases i <;> cases a <;> cases b <;> cases c <;>
    first | rfl | exact h 0 1 | exact h 0 2 | exact h 1 1 | exact h 1 2 |
      exact (mul_zero _).trans (mul_zero _).symm

theorem cut_increasing (t : Fin 3) (i : Fin 2) (a : Bool) :
    cut (increasing encoder t) i a = conj (χ t) •
      cut encoder (swapOdd t (i, a)).1 (swapOdd t (i, a)).2 := by
  by_cases ht : t = 1
  · subst t
    ext w
    obtain ⟨⟨b, c⟩, rfl⟩ := (pair 0).surjective w
    change cyclic encoder 1 i ![a, c, b] = conj (χ 1) * cut encoder _ _ _
    rw [cyclic_encoder, row_eq, row_swap]
  simp only [increasing, ht, ↓reduceIte, swapOdd, false_and]
  ext w
  exact cyclic_encoder t i _

theorem bell_increasing (D : Receiver B) (t : Fin 3) :
    4 * bell (increasing encoder t) 0 D =
      ‖read D 0 (if t = 1 then cut encoder 1 true else cut encoder 0 false) +
        read D 1 (cut encoder 1 false)‖ ^ 2 +
      ‖read D 0 (cut encoder 0 true) +
        read D 1 (if t = 1 then cut encoder 0 false else cut encoder 1 true)‖ ^ 2 := by
  rw [bell_cut]
  by_cases h : t = 1 <;>
    simp [cut_increasing, swapOdd, h, ← smul_add, norm_smul, χ_norm]

private theorem pair_bound (x y z : Vec B) :
    ‖x + z‖ ^ 2 + ‖y + z‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x + y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h := sq_nonneg ‖x + y - z‖
  rw [norm_sub_sq_real, inner_add_left] at h
  rw [norm_add_sq_real x z, norm_add_sq_real y z]
  linarith

/-- No receiver for the two orientations can exceed one half in both. -/
theorem increasing_bound (D : Receiver B) :
    bell (increasing encoder 0) 0 D + bell (increasing encoder 1) 0 D ≤ 1 := by
  let x := cut encoder 0 false
  let y := cut encoder 1 true
  let z := cut encoder 1 false
  let w := cut encoder 0 true
  have hs := read_le D (x + y)
  rw [map_add, map_add, encoder_shape.sum] at hs
  have hz := read_le D z
  have hw := read_le D w
  have hx := read_le D x
  have hy := read_le D y
  rw [encoder_shape.x] at hx
  rw [encoder_shape.y] at hy
  rw [encoder_shape.z] at hz
  rw [encoder_shape.w] at hw
  have ha := bell_increasing D 0
  have hb := bell_increasing D 1
  simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
    add_comm (read D 0 (cut encoder 0 true))] at ha hb
  linarith [pair_bound (read D 0 x) (read D 0 y) (read D 1 z),
    pair_bound (read D 1 x) (read D 1 y) (read D 0 w),
    sq_nonneg ‖read D 0 z‖, sq_nonneg ‖read D 1 w‖]

theorem increasing_isCode {V : Code} (h : IsCode V) (t : Fin 3) :
    IsCode (increasing V t) := by
  by_cases ht : t = 1
  · let e : Word 3 ≃ Word 3 := {
      toFun := fun w ↦ ![w 1, w 0, w 2]
      invFun := fun w ↦ ![w 1, w 0, w 2]
      left_inv := fun w ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun w ↦ by funext i; fin_cases i <;> rfl }
    intro i j
    rw [← h i j]
    unfold TDCSG.Physics.Code.overlap
    simp only [increasing, ht, ↓reduceIte]
    exact e.sum_comp (fun w ↦ conj (V i w) * V j w)
  simpa only [increasing, ht, ↓reduceIte] using cyclic_isCode h t

theorem increasing_obstruction (D : Receiver B) : ∃ t, ∀ d : ℝ,
    (Fidelity (increasing encoder t) 0 D d → d ≤ 1 / 2) ∧
    (Gap (increasing encoder t) 0 D d → 1 / 2 ≤ d) ∧
    (Diamond (increasing encoder t) 0 D d → 1 ≤ d) := by
  have hb : ∃ t, bell (increasing encoder t) 0 D ≤ 1 / 2 := by
    by_contra! h
    linarith [increasing_bound D, h 0, h 1]
  obtain ⟨t, ht⟩ := hb
  refine ⟨t, fun d ↦ ⟨fun h ↦ h.bell_bound.trans ht, ?_, ?_⟩⟩
  · intro h
    linarith [h.bell_bound]
  intro h
  linarith [h.bell_bound (increasing_isCode isCode t)]

end TDCSG.Walls.HiddenSpin
