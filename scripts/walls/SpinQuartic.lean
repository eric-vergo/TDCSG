/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open Matrix
open TDCSG.Tiling.SpinReference (Code)
open TDCSG.Tiling.SpinFlip (Index sign)
open TDCSG.Walls.SpinQuartic

namespace TDCSG.Walls.SpinQuarticCheck

def probe : Code :=
  fun i w ↦ if w 0 = (i == 1) ∧ w 1 = w 2 then 1 else 0

private theorem probe_middle : increasing probe 1 = 1 := by
  ext ⟨i, b⟩ ⟨j, c⟩
  fin_cases i <;> cases b <;> fin_cases j <;> cases c <;> norm_num [probe, Matrix.one_apply]

private theorem probe_last : increasing probe 2 = 1 := by
  ext ⟨i, b⟩ ⟨j, c⟩
  fin_cases i <;> cases b <;> fin_cases j <;> cases c <;> norm_num [probe, Matrix.one_apply]

theorem middle_det : (increasing probe 1).det = 1 := by simp [probe_middle]

theorem cyclic_middle_det : (cyclic probe 1).det = -1 := by simp [cyclic_det_one, probe_middle]

-- The alternating determinant identity fails in cyclic order.
theorem cyclic_alternating : (cyclic probe 0).det - (cyclic probe 1).det + (cyclic probe 2).det = 2 := by
  have h := cyclic_det_relation probe
  rw [Fin.sum_univ_three] at h
  simp only [cyclic_det_one, probe_middle, det_one] at h ⊢
  linear_combination h

theorem initial_quadratic : quadratic (increasing probe 0) = 4 := by
  rw [← increasing_quadratic_eq probe 1, probe_middle]
  norm_num [quadratic, kernel, Fintype.card_prod]

theorem final_quartic : quartic (increasing probe 2) = 4 := by
  norm_num [probe_last, quartic, kernel, Fintype.card_prod]

theorem cyclic_middle_quartic : quartic (cyclic probe 1) = 4 := by
  unfold quartic
  rw [cyclic_kernel_eq, probe_middle]
  norm_num [kernel, Fintype.card_prod]

-- The first flattening has a rank-one block whose squared trace moment is sixteen.
private theorem kernel_first (i j : Index) :
    kernel (increasing probe 0) i j = if i.1 == finTwoEquiv.symm i.2 then
      if j.1 == finTwoEquiv.symm j.2 then 2 else 0 else 0 := by
  rcases i with ⟨i, b⟩
  rcases j with ⟨j, c⟩
  fin_cases i <;> cases b <;> fin_cases j <;> cases c <;>
    norm_num [probe, kernel, Matrix.mul_apply, sharp_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fintype.sum_bool, TDCSG.Tiling.SpinFlip.flip, sign, finTwoEquiv]

theorem initial_quartic : quartic (increasing probe 0) = 16 := by
  norm_num [quartic, pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kernel_first,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, finTwoEquiv]

end TDCSG.Walls.SpinQuarticCheck

#print axioms TDCSG.Walls.SpinQuartic.flatten_eq_cut
#print axioms TDCSG.Walls.SpinQuartic.sharp_mul
#print axioms TDCSG.Walls.SpinQuartic.sharp_conjTranspose
#print axioms TDCSG.Walls.SpinQuartic.sharp_sharp
#print axioms TDCSG.Walls.SpinQuartic.increasing_det_relation
#print axioms TDCSG.Walls.SpinQuartic.increasing_quadratic_eq
#print axioms TDCSG.Walls.SpinQuartic.increasing_quartic_relation
#print axioms TDCSG.Walls.SpinQuartic.cyclic_det_relation
#print axioms TDCSG.Walls.SpinQuartic.cyclic_kernel_eq
#print axioms TDCSG.Walls.SpinQuartic.no_common_ratio
