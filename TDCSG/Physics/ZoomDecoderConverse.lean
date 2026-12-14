/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ZoomDecoderOptimal
public import Mathlib.LinearAlgebra.Trace

/-!
# Dimension and singleton-fiber converses for occupation erasures

A lost pattern projects onto its fiber of rows. The rank bound persists through
arbitrary pre- and post-composed matrices, including all Kraus branches of mixed
encoders and decoders. The maximally entangled reference test converts this into
a dimension bound. Singleton fibers give a weighted version of the converse.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.ZoomDecoder

variable {S X I J : Type*}

/-- Orthogonal projection onto one erased-pattern fiber in the retained row basis. -/
def fiberProjection (word : X → S → Bool) (U : Finset S) (e : Lost U) : Matrix X X ℂ := by
  classical
  exact Matrix.diagonal fun x ↦ if lost U (word x) = e then 1 else 0

variable [Fintype X] [Fintype I]

/-- In the occupied retained basis, the erasure deletes precisely the
matrix entries between rows with different lost patterns. -/
theorem fiber_channel [DecidableEq S] (word : X → S → Bool) (U : Finset S)
    (ρ : Matrix X X ℂ) (x y : X) :
    (∑ e : Lost U, fiberProjection word U e * ρ * fiberProjection word U e) x y =
      if lost U (word x) = lost U (word y) then ρ x y else 0 := by
  classical
  simp only [Matrix.sum_apply, fiberProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Finset.sum_eq_single (lost U (word x))]
  · by_cases h : lost U (word x) = lost U (word y) <;> simp [h, eq_comm]
  · intro e _ he
    simp [Ne.symm he]
  · simp

/-- Even with an arbitrary encoding and decoder branch, the rank is at most the
number of source words having the given erased string. -/
theorem branch_rank_le (word : X → S → Bool) (U : Finset S) (e : Lost U)
    (A : Matrix X I ℂ) (D : Matrix I X ℂ) :
    (D * fiberProjection word U e * A).rank ≤
      (Finset.univ.filter fun x ↦ lost U (word x) = e).card := by
  classical
  calc
    _ ≤ (fiberProjection word U e).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ _ := by
      apply Matrix.rank_le_card_of_support_subset
      rw [Function.support_subset_iff']
      intro x hx
      have he : lost U (word x) ≠ e := by simpa using hx
      funext y
      by_cases hxy : x = y
      · subst y
        simp [Matrix.row, fiberProjection, he]
      · simp [Matrix.row, fiberProjection, hxy]

/-- Squared Frobenius norm, also the total weight of the columns. -/
def matrixWeight {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ j, ∑ i, ‖A i j‖ ^ 2

/-- The ideal maximally entangled projector accepts a matrix branch with weight
proportional to the square of its trace. Its trace bound uses its actual rank. -/
theorem trace_sq_le_rank_weight (A : Matrix I I ℂ) :
    ‖A.trace‖ ^ 2 ≤ (A.rank : ℝ) * matrixWeight A := by
  classical
  let b := (EuclideanSpace.basisFun I ℂ).toBasis
  let F := Matrix.toLin b b A
  let W := LinearMap.range F
  let w := stdOrthonormalBasis ℂ W
  let y (j : I) : W := ⟨F (b j), ⟨b j, rfl⟩⟩
  have hy (i j : I) : ((y j : W) : EuclideanSpace ℂ I) i = A i j := by
    change (F (b j)) i = A i j
    calc
      _ = b.repr (F (b j)) i := by
        simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      _ = _ := by
        rw [show F (b j) = ∑ t : I, A t j • b t from Matrix.toLin_self b b A j]
        simp [Finsupp.single_apply]
  let B : Matrix I (Fin (Module.finrank ℂ W)) ℂ := Matrix.of fun i t ↦
    ((w t : W) : EuclideanSpace ℂ I) i
  let C : Matrix (Fin (Module.finrank ℂ W)) I ℂ := Matrix.of fun t j ↦ w.repr (y j) t
  have hBC : B * C = A := by
    ext i j
    let l : W →ₗ[ℂ] ℂ := (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : I ↦ ℂ) i).comp W.subtype
    have hs := congrArg l (w.sum_repr (y j))
    simp only [map_sum, map_smul, smul_eq_mul] at hs
    change (∑ t, w.repr (y j) t * B i t) = ((y j : W) : EuclideanSpace ℂ I) i at hs
    rw [hy] at hs
    rw [Matrix.mul_apply, ← hs]
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm _ _
  have hB : matrixWeight B = (A.rank : ℝ) := by
    rw [A.rank_eq_finrank_range_toLin b b]
    unfold matrixWeight
    calc
      _ = ∑ t : Fin (Module.finrank ℂ W), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t _
        change (∑ i, ‖((w t : W) : EuclideanSpace ℂ I) i‖ ^ 2) = 1
        rw [← EuclideanSpace.norm_sq_eq]
        change ‖w t‖ ^ 2 = 1
        rw [w.orthonormal.1 t, one_pow]
      _ = _ := by simp [W, F]
  have hC : matrixWeight C = matrixWeight A := by
    apply Finset.sum_congr rfl
    intro j _
    change (∑ t, ‖w.repr (y j) t‖ ^ 2) = ∑ i, ‖A i j‖ ^ 2
    rw [← EuclideanSpace.norm_sq_eq, w.repr.norm_map]
    change ‖((y j : W) : EuclideanSpace ℂ I)‖ ^ 2 = _
    simp only [EuclideanSpace.norm_sq_eq, hy]
  let f (p : I × Fin (Module.finrank ℂ W)) : ℂ := B p.1 p.2
  let g (p : I × Fin (Module.finrank ℂ W)) : ℂ := C p.2 p.1
  have ht : A.trace = ∑ p, f p * g p := by
    rw [← hBC, Matrix.trace, Fintype.sum_prod_type]
    rfl
  rw [ht]
  have hf : ∑ p, ‖f p‖ ^ 2 = matrixWeight B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hg : ∑ p, ‖g p‖ ^ 2 = matrixWeight C := by
    rw [Fintype.sum_prod_type]
    rfl
  calc
    _ ≤ (∑ p, ‖f p‖ * ‖g p‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun p ↦ f p * g p)
    _ ≤ (∑ p, ‖f p‖ ^ 2) * (∑ p, ‖g p‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hf, hg, hB, hC]

variable {E M : Type*} [Fintype E] [Fintype M]

/-- Weighted rank converse. The index `m` can include the Kraus indices of
both a mixed encoder and an arbitrary decoder. The normalized branch weights
enter directly, making the bound sensitive to the distribution of fiber sizes. -/
theorem weighted_reference_bound (T : E → M → Matrix I I ℂ) (b : E → ℕ)
    (hr : ∀ e m, (T e m).rank ≤ b e) :
    (∑ e, ∑ m, ‖(T e m).trace‖ ^ 2) ≤
      ∑ e, (b e : ℝ) * ∑ m, matrixWeight (T e m) := by
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ ↦ (trace_sq_le_rank_weight _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hr e m)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- The uniform branch rank bound implies the usual dimension converse for the
maximally entangled reference. The branch weights sum to the input dimension. -/
theorem dimension_bound [Nonempty I] (T : E → M → Matrix I I ℂ) (B : ℕ)
    (hr : ∀ e m, (T e m).rank ≤ B)
    (ht : ∑ e, ∑ m, matrixWeight (T e m) = Fintype.card I) :
    (∑ e, ∑ m, ‖(T e m).trace‖ ^ 2) / (Fintype.card I : ℝ) ^ 2 ≤ B / (Fintype.card I : ℝ) := by
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (sq_pos_of_pos hk)).2
  calc
    _ ≤ ∑ e, (B : ℝ) * ∑ m, matrixWeight (T e m) := weighted_reference_bound T _ hr
    _ = (B : ℝ) * Fintype.card I := by rw [← Finset.mul_sum, ht]
    _ = _ := by field_simp

/-- A fraction of branch mass in singleton fibers gives at least that fraction
times `1 - 1/k` of entanglement infidelity. The remaining branches may have full
rank. The same statement holds for zero fibers. -/
theorem singleton_infidelity [Nonempty I] (T : E → M → Matrix I I ℂ) (Q : Finset E)
    (hq : ∀ e ∈ Q, ∀ m, (T e m).rank ≤ 1)
    (ht : ∑ e, ∑ m, matrixWeight (T e m) = Fintype.card I)
    (δ : ℝ) (hw : δ * Fintype.card I ≤ ∑ e ∈ Q, ∑ m, matrixWeight (T e m)) :
    δ * (1 - (Fintype.card I : ℝ)⁻¹) ≤
      1 - (∑ e, ∑ m, ‖(T e m).trace‖ ^ 2) / (Fintype.card I : ℝ) ^ 2 := by
  classical
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by
    change (0 : ℝ) < ↑(Fintype.card I)
    exact_mod_cast Fintype.card_pos (α := I)
  have hk' : 1 ≤ k := by
    change (1 : ℝ) ≤ ↑(Fintype.card I)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := I))
  let Z (e : E) := ∑ m, matrixWeight (T e m)
  have hr (e : E) (m : M) :
      (T e m).rank ≤ if e ∈ Q then 1 else Fintype.card I := by
    split_ifs with he
    · exact hq e he m
    · exact Matrix.rank_le_card_height _
  have h := weighted_reference_bound T _ hr
  have he (e : E) :
      ((if e ∈ Q then 1 else Fintype.card I : ℕ) : ℝ) * Z e =
        k * Z e - (if e ∈ Q then (k - 1) * Z e else 0) := by
    split_ifs <;> push_cast <;> ring
  change (∑ e, ∑ m, ‖(T e m).trace‖ ^ 2) ≤
    ∑ e, ((if e ∈ Q then 1 else Fintype.card I : ℕ) : ℝ) * Z e at h
  simp_rw [he] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ e, Z e = k from ht,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum] at h
  have hh := h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hk')) _)
  change δ * (1 - k⁻¹) ≤ 1 - (∑ e, ∑ m, ‖(T e m).trace‖ ^ 2) / k ^ 2
  have hh' : (∑ e, ∑ m, ‖(T e m).trace‖ ^ 2) / k ^ 2 ≤ 1 - δ * (1 - k⁻¹) := by
    apply (div_le_iff₀ (sq_pos_of_pos hk)).2
    have hz : (1 - δ * (1 - k⁻¹)) * k ^ 2 = k * k - (k - 1) * (δ * k) := by
      field_simp
    rwa [hz]
  linarith

end TDCSG.Physics.ZoomDecoder
