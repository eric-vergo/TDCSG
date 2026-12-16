/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.HiddenSpinChannel
import all TDCSG.Tiling.SpinReferenceChannel

/-! # Bell tests for two complementary pairs of branches -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip
open TDCSG.Tiling.SpinReference

namespace TDCSG.Walls.HiddenSpin

variable {B : Type} [Fintype B]

/-- Projection onto one successful output letter. -/
def read (D : Receiver B) (i : Fin 2) : Vec (Kept 0) →ₗ[ℂ] Vec B where
  toFun x := WithLp.toLp 2 fun b ↦ (D x).snd (i, b)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem read_le (D : Receiver B) (x : Vec (Kept 0)) :
    ‖read D 0 x‖ ^ 2 + ‖read D 1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (D x)
  rw [D.norm_map, EuclideanSpace.norm_sq_eq (D x).snd, Fintype.sum_prod_type,
    Fin.sum_univ_two] at h
  rw [h, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Erased bit branch in the local register. -/
def cut (V : Code) (i : Fin 2) (a : Bool) : Vec (Kept 0) :=
  WithLp.toLp 2 (branch V {0} i (fun _ ↦ a))

theorem bell_cut (V : Code) (D : Receiver B) :
    4 * bell V 0 D =
      ‖read D 0 (cut V 0 false) + read D 1 (cut V 1 false)‖ ^ 2 +
      ‖read D 0 (cut V 0 true) + read D 1 (cut V 1 true)‖ ^ 2 := by
  rw [bell, mul_div_cancel₀ _ (by norm_num), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, ← (bit 0).sum_comp, Fintype.sum_bool, add_comm,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rfl

/-- Two overlapping rays on the odd pair and the two remaining orthogonal rays. -/
structure Shape (V : Code) : Prop where
  x : ‖cut V 0 false‖ ^ 2 = 2 / 3
  y : ‖cut V 1 true‖ ^ 2 = 2 / 3
  z : ‖cut V 1 false‖ ^ 2 = 1 / 3
  w : ‖cut V 0 true‖ ^ 2 = 1 / 3
  sum : ‖cut V 0 false + cut V 1 true‖ ^ 2 = 2 / 3

theorem six_shape : Shape sixWordCode := by
  have h (i j : Fin 2) (a b : Bool) :
      ⟪cut sixWordCode i a, cut sixWordCode j b⟫_ℂ =
        branchGram (TDCSG.Tiling.SpinFlip.phase 0) i j a b :=
    (inner_toLp_overlap _ _).trans (gram_sixWordCode 0 i j a b)
  have hp : TDCSG.Tiling.SpinFlip.phase 0 = 1 := rfl
  constructor <;> rw [norm_sq_eq_re_inner (𝕜 := ℂ)] <;>
    simp only [inner_add_left, inner_add_right, h] <;>
    norm_num [branchGram, hp, Complex.div_re, Complex.div_im]

theorem cut_undo (i : Fin 2) (a : Bool) :
    undo (cut encoder i a) = cut sixWordCode i a := by
  have h : cyclic encoder 0 = encoder := by ext; simp [cyclic]
  have h₀ : χ 0 = 1 := rfl
  simpa only [cut, h, h₀, map_one, one_smul] using undo_branch 0 i (fun _ ↦ a)

theorem encoder_shape : Shape encoder := by
  constructor
  · rw [← undo.norm_map, cut_undo, six_shape.x]
  · rw [← undo.norm_map, cut_undo, six_shape.y]
  · rw [← undo.norm_map, cut_undo, six_shape.z]
  · rw [← undo.norm_map, cut_undo, six_shape.w]
  rw [← undo.norm_map, map_add, cut_undo, cut_undo, six_shape.sum]

end TDCSG.Walls.HiddenSpin
