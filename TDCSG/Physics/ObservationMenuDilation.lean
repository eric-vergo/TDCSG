/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ObservationMenuBasic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Square-root isometry for a finite positive operator-valued measure
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.ObservationMenu

variable {α κ : Type} [Fintype α] [Fintype κ]

/-- Stack the positive square roots of the effects as consecutive blocks. -/
def blocks (M : α → K κ →L[ℂ] K κ) : K κ →ₗ[ℂ] K (α × κ) where
  toFun v := WithLp.toLp 2 fun p ↦ CFC.sqrt (M p.1) v p.2
  map_add' v w := by
    refine PiLp.ext fun p ↦ ?_
    simp
  map_smul' c v := by
    refine PiLp.ext fun p ↦ ?_
    simp

variable {M : α → K κ →L[ℂ] K κ}

theorem IsPOVM.block_inner (hM : IsPOVM M) (a : α) (v w : K κ) :
    ∑ i, ⟪blocks M v (a, i), blocks M w (a, i)⟫_ℂ = ⟪v, M a w⟫_ℂ := by
  let R := CFC.sqrt (M a)
  have hR : R.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have he : R * R = M a := CFC.sqrt_mul_sqrt_self _
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hM.1 a))
  change ∑ i, ⟪R v i, R w i⟫_ℂ = _
  rw [← PiLp.inner_apply]
  exact (hR.isSymmetric v (R w)).trans (congrArg (fun T : K κ →L[ℂ] K κ ↦ ⟪v, T w⟫_ℂ) he)

/-- The input isometry depends only on the requested measurement. It is independent
of the occupied sites and the erasure set. Zero and singular effects are allowed. -/
def IsPOVM.isometry (hM : IsPOVM M) : K κ →ₗᵢ[ℂ] K (α × κ) :=
  LinearMap.isometryOfInner (blocks M) fun v w ↦ by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp_rw [hM.block_inner]
    rw [← inner_sum, ← sum_apply, hM.2, one_apply_eq_self]

theorem IsPOVM.isometry_apply (hM : IsPOVM M) (v : K κ) (a : α) (i : κ) :
    hM.isometry v (a, i) = CFC.sqrt (M a) v i := rfl

theorem IsPOVM.isometry_inner (hM : IsPOVM M) (a : α) (v w : K κ) :
    ∑ i, ⟪hM.isometry v (a, i), hM.isometry w (a, i)⟫_ℂ = ⟪v, M a w⟫_ℂ :=
  hM.block_inner a v w

end TDCSG.Physics.ObservationMenu
