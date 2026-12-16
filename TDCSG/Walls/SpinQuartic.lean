/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinQuarticBasic

/-! # Polynomial identities for increasing survivor order -/

@[expose] public noncomputable section

namespace TDCSG.Walls.SpinQuartic

open Matrix
open TDCSG.Tiling.SpinReference (Code Kept)
open TDCSG.Tiling.SpinFlip (Index sign)
open TDCSG.Tiling.Distance (branch)

local notation "spinFlip" => TDCSG.Tiling.SpinFlip.flip

/-- Identify a retained row with its computational basis word in the local register. -/
def keptEquiv : Index ≃ Kept 0 :=
  Equiv.ofBijective (fun r j ↦ if j.val = 1 then r.1 == 1 else r.2) (by decide)

theorem flatten_eq_cut (V : Code) (r c : Index) :
    flatten V r c = HiddenSpin.cut V c.1 c.2 (keptEquiv r) := by
  change V c.1 ![c.2, r.1 == 1, r.2] =
    branch V {0} c.1 (fun _ ↦ c.2) (keptEquiv r)
  unfold branch
  congr 1
  funext k
  fin_cases k <;> rfl

@[simp] theorem increasing_apply_zero (V : Code) (r c : Index) :
    increasing V 0 r c = V c.1 ![c.2, r.1 == 1, r.2] := by
  change V c.1 (fun j ↦ ![c.2, r.1 == 1, r.2] (j - 0)) = _
  simp only [sub_zero]

@[simp] theorem increasing_apply_one (V : Code) (r c : Index) :
    increasing V 1 r c = V c.1 ![r.1 == 1, c.2, r.2] := rfl

@[simp] theorem increasing_apply_two (V : Code) (r c : Index) :
    increasing V 2 r c = V c.1 ![r.1 == 1, r.2, c.2] := by
  change V c.1 (fun j ↦ ![c.2, r.1 == 1, r.2] (j - 2)) = _
  congr 1
  funext j
  fin_cases j <;> rfl

private def indexEquiv : Fin 4 ≃ Index :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin 2)).prodCongr finTwoEquiv)

private theorem det_expand (X : Mat) :
    X.det = ∑ j : Fin 4, (-1) ^ (j : ℕ) * X (indexEquiv 0) (indexEquiv j) *
      ((X.submatrix indexEquiv indexEquiv).submatrix Fin.succ j.succAbove).det := by
  rw [← Matrix.det_submatrix_equiv_self indexEquiv X, Matrix.det_succ_row_zero]
  rfl

private theorem det_index_zero : indexEquiv 0 = (0, false) := rfl
private theorem det_index_one : indexEquiv 1 = (0, true) := rfl
private theorem det_index_two : indexEquiv 2 = (1, false) := rfl
private theorem det_index_three : indexEquiv 3 = (1, true) := rfl

private theorem succAbove_zero (j : Fin 3) : (0 : Fin 4).succAbove j = j.succ :=
  Fin.zero_succAbove j

/-- The flattening determinants in increasing order have alternating sum zero. -/
theorem increasing_det_relation (V : Code) :
    (increasing V 0).det - (increasing V 1).det + (increasing V 2).det = 0 := by
  norm_num [det_expand, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    succAbove_zero, Fin.succAbove, det_index_zero, det_index_one, det_index_two, det_index_three]
  ring

private def swapSurvivors : Equiv.Perm Index := Equiv.swap (0, true) (1, false)

private theorem cyclic_one (V : Code) :
    cyclic V 1 = (increasing V 1).submatrix swapSurvivors id := by
  ext ⟨i, b⟩ c
  change V c.1 (fun k ↦ ![c.2, i == 1, b] (k - 1)) =
    increasing V 1 (swapSurvivors (i, b)) c
  rw [increasing_apply_one]
  congr 1
  funext k
  fin_cases i <;> cases b <;> fin_cases k <;> rfl

/-- The middle loss reverses the determinant when the survivors are read in cyclic order. -/
theorem cyclic_det_one (V : Code) : (cyclic V 1).det = -(increasing V 1).det := by
  rw [cyclic_one, Matrix.det_permute, swapSurvivors, Equiv.Perm.sign_swap (by decide)]
  simp

private theorem kernel_swap (X : Mat) :
    kernel (X.submatrix swapSurvivors id) = kernel X := by
  ext i j
  simp only [kernel, Matrix.mul_apply, sharp_apply, Matrix.submatrix_apply, id_eq,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
  rcases i with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [sign, TDCSG.Tiling.SpinFlip.flip, swapSurvivors, Equiv.swap_apply_def] <;> ring

/-- The spin-flip product is insensitive to exchanging the two survivor bits. -/
theorem cyclic_kernel_eq (V : Code) (t : Fin 3) :
    kernel (cyclic V t) = kernel (increasing V t) := by
  fin_cases t
  · rfl
  · exact (congrArg kernel (cyclic_one V)).trans (kernel_swap _)
  · rfl

/-- In cyclic order the determinants have ordinary sum zero. -/
theorem cyclic_det_relation (V : Code) : ∑ t, (cyclic V t).det = 0 := by
  rw [Fin.sum_univ_three, cyclic_det_one]
  change (increasing V 0).det + -(increasing V 1).det + (increasing V 2).det = 0
  simpa only [sub_eq_add_neg] using increasing_det_relation V

private theorem quadratic_expand (X : Mat) :
    quadratic X = ∑ i : Index, ∑ j : Index,
      (sign i * sign j * X (spinFlip j) (spinFlip i)) * X j i := by
  simp only [quadratic, kernel, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sharp_apply]

private theorem quartic_expand (X : Mat) :
    quartic X = ∑ i : Index, ∑ j : Index,
      (∑ k : Index, (sign i * sign k * X (spinFlip k) (spinFlip i)) * X k j) *
      (∑ l : Index, (sign j * sign l * X (spinFlip l) (spinFlip j)) * X l i) := by
  simp only [quartic, kernel, Matrix.trace, Matrix.diag_apply, pow_two, Matrix.mul_apply,
    sharp_apply]

/-- The quadratic spin invariant is independent of the selected loss. -/
theorem increasing_quadratic_eq (V : Code) (t : Fin 3) :
    quadratic (increasing V t) = quadratic (increasing V 0) := by
  fin_cases t <;>
    norm_num [quadratic_expand, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
      sign, TDCSG.Tiling.SpinFlip.flip] <;> ring

/-- The three second trace moments sum to three halves of the squared quadratic invariant. -/
theorem increasing_quartic_relation (V : Code) :
    2 * (∑ t, quartic (increasing V t)) = 3 * quadratic (increasing V 0) ^ 2 := by
  norm_num [Fin.sum_univ_three, quartic_expand, quadratic_expand, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fintype.sum_bool, sign, TDCSG.Tiling.SpinFlip.flip]
  ring

/-- A common nonzero multiplier between the two quartics is impossible at quadratic
invariant zero when the middle flattening is nonsingular. -/
theorem no_common_ratio (V : Code) (c : ℂ) (hc : c ≠ 0)
    (hH : quadratic (increasing V 0) = 0) (hd : (increasing V 1).det ≠ 0)
    (hp : ∀ t, quartic (increasing V t) = c * (increasing V t).det) : False := by
  have hs := increasing_quartic_relation V
  simp only [hp, ← Finset.mul_sum, hH, zero_pow (by decide : 2 ≠ 0), mul_zero] at hs
  have hsum := (mul_eq_zero.mp hs).resolve_left (by norm_num)
  have hz := (mul_eq_zero.mp hsum).resolve_left hc
  rw [Fin.sum_univ_three] at hz
  apply hd
  linear_combination (hz - increasing_det_relation V) / 2

end TDCSG.Walls.SpinQuartic
