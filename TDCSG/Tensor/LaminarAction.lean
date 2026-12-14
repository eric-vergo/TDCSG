/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarBasic

/-!
# A joint operation on one side of a cut cannot raise its rank
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar

open Matrix

noncomputable section

variable {F : Type*} {D : F → Type*} {U V : Set F}

/-- Assignments on one side of a cut. -/
abbrev Side (D : F → Type*) (U : Set F) := ∀ x : U, D x

/-- Apply an arbitrary linear map to the joint coordinates in one region. -/
def act (U : Set F) (M : Module.End ℂ (Side D U → ℂ)) :
    Module.End ℂ ((∀ x, D x) → ℂ) where
  toFun T a := M (fun u ↦ T (merge U u (fun i ↦ a i))) (fun i ↦ a i)
  map_add' T W := by
    funext a
    exact congrFun (map_add M (fun u ↦ T (merge U u (fun i ↦ a i)))
      (fun u ↦ W (merge U u (fun i ↦ a i)))) _
  map_smul' c T := by
    funext a
    exact congrFun (map_smul M c (fun u ↦ T (merge U u (fun i ↦ a i)))) _

variable (M : Module.End ℂ (Side D U → ℂ)) (T : (∀ x, D x) → ℂ)

theorem act_col (y : Side D Uᶜ) :
    (flatten (act U M T) U).col y = M ((flatten T U).col y) := by
  funext a
  have ha : (fun i : U ↦ merge U a y i) = a := by
    funext i
    exact dite_eq_left i.2
  have hy : (fun i : ↥Uᶜ ↦ merge U a y i) = y := by
    funext i
    exact dite_eq_right i.2
  change M (fun u ↦ T (merge U u (fun i ↦ merge U a y i))) (fun i ↦ merge U a y i) = _
  rw [ha, hy]
  rfl

open Classical in
/-- Extend a map to a larger side by holding the other coordinates fixed. -/
private def extendSide (h : U ⊆ V) : Module.End ℂ (Side D V → ℂ) :=
  let replace (a : Side D V) (u : Side D U) (x : V) : D x :=
    if hx : x.val ∈ U then u ⟨x, hx⟩ else a x
  { toFun := fun f a ↦ M (fun u ↦ f (replace a u)) (fun x ↦ a ⟨x, h x.2⟩)
    map_add' := fun f g ↦ by
      funext a
      exact congrFun (map_add M (fun u ↦ f (replace a u)) (fun u ↦ g (replace a u))) _
    map_smul' := fun c f ↦ by
      funext a
      exact congrFun (map_smul M c (fun u ↦ f (replace a u))) _ }

variable [Fintype F] [∀ x, Fintype (D x)]

open Classical in
/-- The acting region may lie on either side of the measured cut. -/
theorem rank_act_le (h : U ⊆ V ∨ U ⊆ Vᶜ) :
    (flatten (act U M T) V).rank ≤ (flatten T V).rank := by
  rcases h with h | h
  · have e : flatten (act U M T) V = LinearMap.toMatrix' (extendSide M h) * flatten T V := by
      ext a b
      change _ = (LinearMap.toMatrix' (extendSide M h) *ᵥ (flatten T V).col b) a
      rw [LinearMap.toMatrix'_mulVec]
      unfold flatten act extendSide
      simp only [of_apply, LinearMap.coe_mk, AddHom.coe_mk, col_apply]
      refine congr (congrArg M ?_) ?_
      · funext u
        congr 1
        funext x
        by_cases hx : x ∈ U
        · simp [merge, hx, h hx]
        · by_cases hy : x ∈ V <;> simp [merge, hx, hy]
      · funext x
        exact dite_eq_left (h x.2)
    rw [e]
    exact rank_mul_le_right ..
  · have e : flatten (act U M T) V = flatten T V * (LinearMap.toMatrix' (extendSide M h))ᵀ := by
      ext a b
      rw [Matrix.mul_apply]
      simp_rw [transpose_apply, mul_comm ((flatten T V) a _)]
      change _ = (LinearMap.toMatrix' (extendSide M h) *ᵥ (flatten T V) a) b
      rw [LinearMap.toMatrix'_mulVec]
      unfold flatten act extendSide
      simp only [of_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine congr (congrArg M ?_) ?_
      · funext u
        congr 1
        funext x
        by_cases hx : x ∈ U
        · simp [merge, hx, show x ∉ V from h hx]
        · by_cases hy : x ∈ V <;> simp [merge, hx, hy]
      · funext x
        exact dite_eq_right (h x.2)
    rw [e]
    exact rank_mul_le_left ..

end

end TDCSG.Tensor.Laminar
