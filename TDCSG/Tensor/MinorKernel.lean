/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MinorEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Energy lost to the kernel

Bessel's inequality applied separately to each error row counts a unit of
squared error for every vector of an orthonormal basis of the kernel.
-/

@[expose] public section

open Matrix Finset Module WithLp

namespace TDCSG.Tensor

variable {K : Type*} [Fintype K]

private theorem kernel_energy {I : Type*} [Fintype I] (E : Matrix K K ℝ)
    {v : I → EuclideanSpace ℝ K} (hv : Orthonormal ℝ v)
    (he : ∀ i, E *ᵥ (v i).ofLp = (v i).ofLp) :
    (Fintype.card I : ℝ) ≤ energy E := by
  calc
    _ = ∑ i, ‖v i‖ ^ 2 := by simp [hv.norm_eq_one]
    _ = ∑ i, ∑ j, (E *ᵥ (v i).ofLp) j ^ 2 := by simp_rw [he, EuclideanSpace.real_norm_sq_eq]
    _ ≤ energy E := by
      rw [sum_comm]
      refine sum_le_sum fun j _ ↦ ?_
      have h := hv.sum_inner_products_le (s := univ) (toLp 2 (E j))
      simpa [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq,
        Real.norm_eq_abs, mulVec] using h

/-- A perturbation of the identity loses rank at most its squared Frobenius error. -/
theorem rank_add_energy [DecidableEq K] (B E : Matrix K K ℝ) (h : B + E = 1) :
    (Fintype.card K : ℝ) ≤ B.rank + energy E := by
  let f := B.toEuclideanLin
  let U := LinearMap.ker f
  let e := stdOrthonormalBasis ℝ U
  let v := U.subtypeₗᵢ ∘ e
  have hv : Orthonormal ℝ v := U.subtypeₗᵢ.orthonormal_comp_iff.mpr e.orthonormal
  have he : ∀ i, E *ᵥ (v i).ofLp = (v i).ofLp := by
    intro i
    have hz : B *ᵥ (v i).ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp (e i).property)
    have hh := congrArg (fun M : Matrix K K ℝ ↦ M *ᵥ (v i).ofLp) h
    simpa [add_mulVec, hz] using hh
  have hdim : B.rank + finrank ℝ U = Fintype.card K := by
    rw [B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun K ℝ).toBasis
      (EuclideanSpace.basisFun K ℝ).toBasis]
    exact f.finrank_range_add_finrank_ker.trans finrank_euclideanSpace
  have hk := kernel_energy E hv he
  rw [Fintype.card_fin] at hk
  rw [← hdim, Nat.cast_add]
  exact add_le_add_right hk _

end TDCSG.Tensor
