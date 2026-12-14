/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LoopSelectorInverse
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Loop products as controlled permutation amplitudes

In finite coordinates the product tensor is indexed by one coordinate for each
factor. Permuting factors acts by a linear isometry on exactly this space.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.Holography.LoopSelector

open SimplexDetector

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The coordinates of a product tensor of finite complex vectors. -/
def productState (x : ι → EuclideanSpace ℂ α) : EuclideanSpace ℂ (ι → α) :=
  WithLp.toLp 2 fun a ↦ ∏ i, x i (a i)

/-- The inner product of product tensors is the product of the original inner products. -/
theorem inner_productState (x y : ι → EuclideanSpace ℂ α) :
    ⟪productState x, productState y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, productState, RCLike.inner_apply,
    map_prod, ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- A product tensor of unit vectors is unit. -/
theorem norm_productState {x : ι → EuclideanSpace ℂ α} (hx : ∀ i, ‖x i‖ = 1) :
    ‖productState x‖ = 1 := by
  have hn : ‖productState x‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_productState]
    simp [inner_self_eq_norm_sq_to_K, hx]
  nlinarith [norm_nonneg (productState x)]

/-- Permute the tensor factors with the orientation `x ↦ x ∘ σ`. -/
def permuteFactors (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ (ι → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → α) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr σ.symm (Equiv.refl α))

theorem permuteFactors_productState (σ : Equiv.Perm ι) (x : ι → EuclideanSpace ℂ α) :
    permuteFactors σ (productState x) = productState (x ∘ σ) := by
  ext a
  change (∏ i, x i (a (σ.symm i))) = ∏ i, x (σ i) (a i)
  apply Fintype.prod_equiv σ.symm
  intro i
  simp

/-- The controlled permutation amplitude agrees with the oriented product of overlaps. -/
theorem inner_permuteFactors (σ : Equiv.Perm ι) (x : ι → EuclideanSpace ℂ α) :
    ⟪productState x, permuteFactors σ (productState x)⟫_ℂ =
      ∏ i, ⟪x i, x (σ i)⟫_ℂ := by
  rw [permuteFactors_productState, inner_productState]
  rfl

/-- The oriented cyclic product of a tuple of vectors, with the last factor followed
by the first. A two-cycle gives the squared overlap magnitude. -/
def cycleProduct {n : ℕ} (x : Fin n → EuclideanSpace ℂ α) : ℂ :=
  ∏ i, ⟪x i, x (finRotate n i)⟫_ℂ

/-- A two-cycle reads one pair magnitude, so only its real quadrature is needed. -/
theorem cycleProduct_two (x : Fin 2 → EuclideanSpace ℂ α) :
    cycleProduct x = (‖⟪x 0, x 1⟫_ℂ‖ : ℂ) ^ 2 := by
  rw [cycleProduct, Fin.prod_univ_two]
  change ⟪x 0, x 1⟫_ℂ * ⟪x 1, x 0⟫_ℂ = _
  rw [← inner_conj_symm (𝕜 := ℂ) (x 1) (x 0), Complex.mul_conj']

/-- The cyclic product of unit vectors is recovered by two flagged positive selector
errors, with the same bound for every cycle length. -/
theorem recover_cycle {n : ℕ} {x : Fin n → EuclideanSpace ℂ α} (hx : ∀ i, ‖x i‖ = 1)
    {E₀ E₁ t₀ t₁ ε₀ ε₁ : ℝ}
    (hE₀ : IsLeast {E | Realizable
      (labels Three.triangle Three.basis (productState x)
        (permuteFactors (finRotate n) (productState x)) 1 (1 / 2)) Three.basis E} E₀)
    (hE₁ : IsLeast {E | Realizable
      (labels Three.triangle Three.basis (productState x)
        (permuteFactors (finRotate n) (productState x)) (-Complex.I) (1 / 2)) Three.basis E} E₁)
    (h₀ : |t₀ - E₀| ≤ ε₀) (h₁ : |t₁ - E₁| ≤ ε₁) :
    ‖readAmplitude 3 t₀ t₁ - cycleProduct x‖ ≤ 36 * Real.sqrt (ε₀ ^ 2 + ε₁ ^ 2) := by
  rw [cycleProduct, ← inner_permuteFactors]
  exact recover_three (norm_productState hx) (permuteFactors _) hE₀ hE₁ h₀ h₁

end TDCSG.Physics.Holography.LoopSelector
