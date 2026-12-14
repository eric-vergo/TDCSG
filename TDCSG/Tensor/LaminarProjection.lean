/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarAction

/-!
# The cost of eliminating a single summand

Project only the approximant. Pythagoras bounds the increase in squared error
using the original target, so successive projections need no commutation lemma.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar

open WithLp Module Finset
open scoped InnerProductSpace

noncomputable section

private theorem discard_le {X : Type*} [Fintype X] (W : Submodule ℂ (EuclideanSpace ℂ X))
    (y x t : EuclideanSpace ℂ X) (ht : t ∈ W) :
    ‖y - Wᗮ.starProjection x‖ ^ 2 ≤ ‖y - (x + t)‖ ^ 2 + ‖W.starProjection y‖ ^ 2 := by
  have h : y - Wᗮ.starProjection x = W.starProjection y + Wᗮ.starProjection (y - (x + t)) := by
    simp only [Submodule.starProjection_orthogonal, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, map_add, Submodule.starProjection_eq_self_iff.mpr ht]
    abel
  have ho := W.starProjection_apply_mem y
  have hp := Wᗮ.starProjection_apply_mem (y - (x + t))
  simp only [sq]
  rw [h, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((Submodule.mem_orthogonal W _).mp hp _ ho), add_comm]
  gcongr <;> exact Wᗮ.norm_starProjection_apply_le _

variable {F : Type*} [Fintype F] {D : F → Type*} [∀ x, Fintype (D x)]
    {U : Set F} {Y : (∀ x, D x) → ℂ} {b : ℝ}

open Classical in
theorem mass_eq_columns (T : (∀ x, D x) → ℂ) (S : Set F) :
    mass T = ∑ y, ‖toLp 2 ((flatten T S).col y)‖ ^ 2 := by
  unfold mass
  rw [sum_merge _ S, sum_comm]
  exact sum_congr rfl fun y _ ↦ (PiLp.norm_sq_eq_of_L2 _ (toLp 2 ((flatten T S).col y))).symm

open Classical in
theorem Marginal.project_le (h : Marginal Y U b)
    (W : Submodule ℂ (EuclideanSpace ℂ (Side D U))) :
    ∑ y, ‖W.starProjection (toLp 2 ((flatten Y U).col y))‖ ^ 2 ≤ finrank ℂ W * b := by
  let e := stdOrthonormalBasis ℂ W
  have hproj (v : EuclideanSpace ℂ (Side D U)) :
      ‖W.starProjection v‖ ^ 2 = ∑ i, ‖⟪(e i : EuclideanSpace ℂ (Side D U)), v⟫_ℂ‖ ^ 2 := by
    rw [Submodule.starProjection_apply, Submodule.norm_coe]
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
      (e.sum_sq_norm_inner_right (W.orthogonalProjectionOnto v)).symm
  simp_rw [hproj]
  rw [sum_comm]
  refine (sum_le_sum fun i _ ↦ h (e i) (e.orthonormal.norm_eq_one i)).trans_eq ?_
  simp

private theorem discard_matrix {A B : Type*} [Fintype A] [Fintype B] (T : Matrix A B ℂ) :
    ∃ (W : Submodule ℂ (EuclideanSpace ℂ A)) (M : Module.End ℂ (A → ℂ)),
    finrank ℂ W = T.rank ∧ ∀ (y x : A → ℂ) (i : B),
      ‖toLp 2 (y - M x)‖ ^ 2 ≤ ‖toLp 2 (y - (x + T.col i))‖ ^ 2 +
      ‖W.starProjection (toLp 2 y)‖ ^ 2 := by
  classical
  let e := (WithLp.linearEquiv 2 ℂ (A → ℂ)).symm
  let W : Submodule ℂ (EuclideanSpace ℂ A) := (LinearMap.range T.mulVecLin).map e.toLinearMap
  let M := e.symm.toLinearMap ∘ₗ Wᗮ.starProjection.toLinearMap ∘ₗ e.toLinearMap
  refine ⟨W, M, e.finrank_map_eq (LinearMap.range T.mulVecLin), ?_⟩
  intro y x i
  have hm : toLp 2 (T.col i) ∈ W := by
    refine ⟨T.col i, ?_, rfl⟩
    exact ⟨Pi.single i 1, Matrix.mulVec_single_one _ _⟩
  rw [toLp_sub, toLp_sub, toLp_add]
  exact discard_le W (toLp 2 y) (toLp 2 x) _ hm

open Classical in
/-- On the chosen side, remove the column space of `T` from every remaining term. -/
theorem Marginal.discard (h : Marginal Y U b) (T X : (∀ x, D x) → ℂ) :
    ∃ M : Module.End ℂ (Side D U → ℂ),
      mass (Y - act U M X) ≤ mass (Y - (X + T)) + (flatten T U).rank * b := by
  obtain ⟨W, M, hw, hm⟩ := discard_matrix (flatten T U)
  refine ⟨M, ?_⟩
  rw [mass_eq_columns _ U, mass_eq_columns _ U, ← hw]
  refine le_trans ?_ (add_le_add le_rfl (h.project_le W))
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  change ‖toLp 2 ((flatten Y U).col y - (flatten (act U M X) U).col y)‖ ^ 2 ≤ _
  rw [act_col]
  exact hm ((flatten Y U).col y) ((flatten X U).col y) y

end

end TDCSG.Tensor.Laminar
