/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# An operator norm bound modulo compact operators

A uniformly bounded sequence that converges weakly to zero, preserves vector
norms asymptotically up to a fixed positive scale, and commutes asymptotically
with an operator gives a lower bound on every compact perturbation of that
operator.
-/

@[expose] public section

open ContinuousLinearMap Filter Metric Topology

namespace TDCSG.SpinPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem tendsto_compact_apply {u : ℕ → E} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C)
    (hu : ∀ y : E, Tendsto (fun n ↦ inner ℂ y (u n)) atTop (𝓝 0))
    {K : E →L[ℂ] E} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ K (u n)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact C
  refine hS.tendsto_nhds_of_unique_mapClusterPt
    (.of_forall fun n ↦ hKS ⟨u n, by simpa using hC n, rfl⟩) ?_
  intro y _ hy
  have hweak : Tendsto (fun n ↦ inner ℂ y (K (u n))) atTop (𝓝 0) := by
    simpa only [adjoint_inner_left] using hu (K.adjoint y)
  have hinner := hy.continuousAt_comp (continuous_const.inner continuous_id).continuousAt
    (f := fun z ↦ inner ℂ y z)
  have hzero : inner ℂ y y = 0 := by
    by_contra hne
    have h := inf_le_inf_left (𝓝 (inner ℂ y y)) hweak
    rw [(disjoint_nhds_nhds.mpr hne).eq_bot] at h
    exact hinner.ne (le_bot_iff.mp h)
  exact inner_self_eq_zero.mp hzero

/-- A weakly null, asymptotically norm preserving sequence gives an essential
norm lower bound whenever its commutators with the operator tend to zero. -/
theorem norm_le_norm_add_of_tendsto_commutator {V : ℕ → E →L[ℂ] E} {C c : ℝ}
    (hC : ∀ n, ‖V n‖ ≤ C) (hc : 0 < c)
    (hweak : ∀ x y : E, Tendsto (fun n ↦ inner ℂ y (V n x)) atTop (𝓝 0))
    (hnorm : ∀ x : E, Tendsto (fun n ↦ ‖V n x‖) atTop (𝓝 (c * ‖x‖)))
    {T K : E →L[ℂ] E} (hT : Tendsto (fun n ↦ T * V n - V n * T) atTop (𝓝 0))
    (hK : IsCompactOperator K) : ‖T‖ ≤ ‖T + K‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hcomm : Tendsto (fun n ↦ (T * V n - V n * T) x) atTop (𝓝 0) := by
    have h := ((apply ℂ E x).continuous.tendsto 0).comp hT
    simpa only [Function.comp_def, apply_apply, zero_apply] using h
  have hcompact := tendsto_compact_apply (fun n ↦
    ((V n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (hweak x) hK
  have herror : Tendsto (fun n ↦ (T + K) (V n x) - V n (T x)) atTop (𝓝 0) := by
    convert hcomm.add hcompact using 1
    · funext n
      change T (V n x) + K (V n x) - V n (T x) =
        T (V n x) - V n (T x) + K (V n x)
      abel
    · simp
  have hle : c * ‖T x‖ ≤ ‖T + K‖ * (c * ‖x‖) + 0 :=
    le_of_tendsto_of_tendsto' (hnorm (T x))
      (((hnorm x).const_mul _).add (by simpa using herror.norm)) fun n ↦ by
        calc
          ‖V n (T x)‖ ≤ ‖(T + K) (V n x)‖ + ‖(T + K) (V n x) - V n (T x)‖ := by
            simpa only [norm_sub_rev] using norm_le_insert' (V n (T x)) ((T + K) (V n x))
          _ ≤ _ := add_le_add_left ((T + K).le_opNorm _) _
  rw [add_zero, mul_left_comm ‖T + K‖ c ‖x‖] at hle
  exact le_of_mul_le_mul_left hle hc

/-- Asymptotic commutation in operator norm with a fixed sequence. -/
def CommutesAsymptotically (V : ℕ → E →L[ℂ] E) : Subalgebra ℂ (E →L[ℂ] E) where
  carrier := {T | Tendsto (fun n ↦ T * V n - V n * T) atTop (𝓝 0)}
  add_mem' := by
    intro T S hT hS
    change Tendsto (fun n ↦ (T + S) * V n - V n * (T + S)) atTop (𝓝 0)
    convert hT.add hS using 1
    · funext n
      noncomm_ring
    · simp
  mul_mem' := by
    intro T S hT hS
    have hleft := tendsto_const_nhds (x := T) |>.mul hS
    have hright := hT.mul (tendsto_const_nhds (x := S))
    change Tendsto (fun n ↦ (T * S) * V n - V n * (T * S)) atTop (𝓝 0)
    convert hleft.add hright using 1
    · funext n
      noncomm_ring
    · simp
  algebraMap_mem' := by
    intro c
    change Tendsto (fun n ↦ algebraMap ℂ (E →L[ℂ] E) c * V n -
      V n * algebraMap ℂ (E →L[ℂ] E) c) atTop (𝓝 0)
    simp_rw [Algebra.commutes c (V _), sub_self]
    exact tendsto_const_nhds

omit [CompleteSpace E] in
@[simp]
theorem mem_commutesAsymptotically {V : ℕ → E →L[ℂ] E} {T : E →L[ℂ] E} :
    T ∈ CommutesAsymptotically V ↔ Tendsto (fun n ↦ T * V n - V n * T) atTop (𝓝 0) :=
  Iff.rfl

omit [CompleteSpace E] in
/-- Uniform bounds on the multipliers make asymptotic commutation closed. -/
theorem isClosed_commutesAsymptotically {V : ℕ → E →L[ℂ] E} {C : ℝ}
    (hC : ∀ n, ‖V n‖ ≤ C) : IsClosed (CommutesAsymptotically V : Set (E →L[ℂ] E)) := by
  refine isClosed_of_closure_subset fun T hT ↦ ?_
  rw [SetLike.mem_coe, mem_commutesAsymptotically, Metric.tendsto_atTop]
  intro ε hε
  have hbound : 0 < 2 * (max C 1) := by positivity
  obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.mp hT (ε / 2 / (2 * max C 1)) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem_commutesAsymptotically.mp hS) (ε / 2)
    (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hS' := hN n hn
  rw [dist_zero_right] at hS' ⊢
  rw [dist_eq_norm] at hTS
  have heq : T * V n - V n * T =
      (S * V n - V n * S) + ((T - S) * V n - V n * (T - S)) := by noncomm_ring
  rw [heq]
  calc
    _ ≤ ‖S * V n - V n * S‖ + (‖(T - S) * V n‖ + ‖V n * (T - S)‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ ‖S * V n - V n * S‖ + (2 * max C 1) * ‖T - S‖ := by
      have hV := (hC n).trans (le_max_left C 1)
      have hl := (norm_mul_le (T - S) (V n)).trans
        (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
      have hr := (norm_mul_le (V n) (T - S)).trans
        (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
      linarith
    _ < ε := by
      have hsmall := (lt_div_iff₀ hbound).mp hTS
      linarith

omit [CompleteSpace E] in
/-- The preceding bound excludes all nonzero compact operators. -/
theorem eq_zero_of_isCompactOperator {A : Subalgebra ℂ (E →L[ℂ] E)}
    (hA : ∀ T ∈ A, ∀ K : E →L[ℂ] E, IsCompactOperator K → ‖T‖ ≤ ‖T + K‖)
    {T : E →L[ℂ] E} (hT : T ∈ A) (hK : IsCompactOperator T) : T = 0 := by
  simpa using hA T hT (-T) hK.neg

omit [CompleteSpace E] in
/-- Any compact target has distance at least half its norm from an algebra
satisfying the compact perturbation bound. -/
theorem half_norm_le_dist {A : Subalgebra ℂ (E →L[ℂ] E)}
    (hA : ∀ T ∈ A, ∀ K : E →L[ℂ] E, IsCompactOperator K → ‖T‖ ≤ ‖T + K‖)
    {T Q : E →L[ℂ] E} (hT : T ∈ A) (hQ : IsCompactOperator Q) :
    ‖Q‖ / 2 ≤ ‖Q - T‖ := by
  have h := hA T hT (-Q) hQ.neg
  rw [← sub_eq_add_neg, norm_sub_rev] at h
  have htriangle := norm_le_insert' Q T
  linarith

omit [CompleteSpace E] in
private theorem isCompactOperator_starProjection (W : Submodule ℂ E) [FiniteDimensional ℂ W] :
    IsCompactOperator W.starProjection :=
  ((isCompactOperator_id_iff_finiteDimensional.mpr
    (inferInstance : FiniteDimensional ℂ W)).comp_clm W.orthogonalProjectionOnto).clm_comp
      W.subtypeL

omit [CompleteSpace E] in
/-- Half the identity is a closest element of such an algebra to every
nonzero finite-rank orthogonal projector. -/
theorem infDist_starProjection_eq_half {A : Subalgebra ℂ (E →L[ℂ] E)}
    (hA : ∀ T ∈ A, ∀ K : E →L[ℂ] E, IsCompactOperator K → ‖T‖ ≤ ‖T + K‖)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hW : W ≠ ⊥) :
    infDist W.starProjection (A : Set (E →L[ℂ] E)) = 1 / 2 := by
  have hcompact := isCompactOperator_starProjection W
  have hnorm := W.norm_starProjection hW
  refine le_antisymm ?_ ((le_infDist ⟨1, A.one_mem⟩).mpr fun T hT ↦ ?_)
  · have hhalf : (1 / 2 : ℂ) • (1 : E →L[ℂ] E) ∈ A := A.smul_mem A.one_mem _
    refine (infDist_le_dist_of_mem hhalf).trans ?_
    rw [dist_eq_norm]
    refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖W.starProjection x - (1 / 2 : ℂ) • x‖ ≤ _
    have heq : W.starProjection x - (1 / 2 : ℂ) • x =
        (1 / 2 : ℂ) • (W.starProjection x - (x - W.starProjection x)) := by module
    rw [heq, norm_smul]
    have horth := W.starProjection_inner_eq_zero x (W.starProjection x)
      (W.starProjection_apply_mem x)
    have he : ‖W.starProjection x - (x - W.starProjection x)‖ = ‖x‖ := by
      apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
      have horth' : inner ℂ (W.starProjection x) (x - W.starProjection x) = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      rw [norm_sub_sq (𝕜 := ℂ), horth', map_zero, mul_zero, sub_zero]
      simpa [Submodule.starProjection_orthogonal] using
        (W.norm_sq_eq_add_norm_sq_starProjection x).symm
    have hc : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [he, hc]
  · rw [dist_eq_norm]
    simpa only [hnorm] using half_norm_le_dist hA hT hcompact

omit [CompleteSpace E] in
/-- A contraction fixing the range of a nonzero finite-rank orthogonal projector
has distance one from it if the contraction belongs to the algebra. -/
theorem norm_starProjection_sub_eq_one {A : Subalgebra ℂ (E →L[ℂ] E)}
    (hA : ∀ T ∈ A, ∀ K : E →L[ℂ] E, IsCompactOperator K → ‖T‖ ≤ ‖T + K‖)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (hW : W ≠ ⊥)
    {T : E →L[ℂ] E} (hT : T ∈ A) (h₀ : ‖T‖ ≤ 1) (hfix : ∀ x ∈ W, T x = x) :
    ‖W.starProjection - T‖ = 1 := by
  have hcompact := isCompactOperator_starProjection W
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hnorm : 1 ≤ ‖T‖ := by
    have h := T.le_opNorm x
    rw [hfix x hx, ← one_mul ‖x‖] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) (norm_pos_iff.mpr hne)
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun y ↦ ?_) ?_
  · have he : W.starProjection y - T y = -(T (y - W.starProjection y)) := by
      rw [map_sub, hfix _ (W.starProjection_apply_mem y), neg_sub]
    rw [sub_apply, he, norm_neg, one_mul]
    calc
      ‖T (y - W.starProjection y)‖ ≤ ‖T‖ * ‖y - W.starProjection y‖ := T.le_opNorm _
      _ ≤ 1 * ‖y - W.starProjection y‖ := mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)
      _ ≤ ‖y‖ := by
        simpa only [one_mul, Submodule.starProjection_orthogonal, sub_apply, id_apply] using
          Wᗮ.norm_starProjection_apply_le y
  · have h := hA T hT (-W.starProjection) hcompact.neg
    rw [← sub_eq_add_neg, norm_sub_rev T W.starProjection] at h
    exact hnorm.trans h

end TDCSG.SpinPropagation
