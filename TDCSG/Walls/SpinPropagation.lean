/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinPropagationTransfer
public import TDCSG.Walls.SpinPropagationWaves
public import TDCSG.Walls.MeasureTransport
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
import TDCSG.Walls.FiniteErrors

/-!
# Compact perturbations on the fivefold two-disk register

The explicit five Fibonacci waves act as scalar multipliers on each detector
component. They are asymptotically isometric up to a fixed scalar, and weakly
null. The corresponding closed algebra contains the fivefold pullbacks and
bounded measurable pointwise operators.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter MeasureTheory TDCSG.Supercritical
open scoped ComplexConjugate ENNReal Topology

namespace TDCSG.Five

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The area Hilbert space on the closed union with detector space `E`. -/
noncomputable abbrev SpatialL2 (r : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume.restrict (closedUnion r))

/-- Multiplication on `L²` by an essentially bounded scalar function. -/
noncomputable def scalarMultiplier {μ : Measure ℂ} (f : Lp ℂ ∞ μ) :
    Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ f • g
      map_add' := Lp.add_smul f
      map_smul' := fun c g ↦ (Lp.smul_comm c f g).symm }
    ‖f‖ (Lp.norm_smul_le f)

omit [CompleteSpace E] in
private theorem ae_scalarMultiplier_apply {μ : Measure ℂ} (f : Lp ℂ ∞ μ) (g : Lp E 2 μ) :
    scalarMultiplier f g =ᵐ[μ] fun z ↦ f z • g z :=
  Lp.coeFn_lpSMul f g

private theorem norm_goldenMode_le (n : ℕ) (z : ℂ) : ‖goldenMode n z‖ ≤ 5 := by
  calc
    ‖goldenMode n z‖ ≤ ∑ j : Fin 5, ‖planeWave (goldenFrequency n * dir j) z‖ :=
      by simpa only [goldenMode, waveSum] using
        (norm_sum_le Finset.univ fun j : Fin 5 ↦ planeWave (goldenFrequency n * dir j) z)
    _ = 5 := by simp [norm_planeWave]

/-- The Fibonacci wave sum is essentially bounded on the disk union. -/
theorem memLp_goldenMode (r : ℝ) (n : ℕ) :
    MemLp (goldenMode n) ∞ (volume.restrict (closedUnion r)) :=
  memLp_top_of_bound (continuous_goldenMode n).aestronglyMeasurable 5
    (.of_forall (norm_goldenMode_le n))

/-- Scalar multiplication by the five Fibonacci waves on a detector-valued register. -/
noncomputable def goldenMultiplier (r : ℝ) (n : ℕ) : SpatialL2 r E →L[ℂ] SpatialL2 r E :=
  scalarMultiplier ((memLp_goldenMode r n).toLp (goldenMode n))

omit [CompleteSpace E] in
theorem ae_goldenMultiplier_apply {r : ℝ} (n : ℕ) (g : SpatialL2 r E) :
    goldenMultiplier r n g =ᵐ[volume.restrict (closedUnion r)] fun z ↦ goldenMode n z • g z := by
  filter_upwards [ae_scalarMultiplier_apply ((memLp_goldenMode r n).toLp (goldenMode n)) g,
    (memLp_goldenMode r n).coeFn_toLp] with z hz h
  exact hz.trans (congrArg (· • g z) h)

omit [CompleteSpace E] in
theorem norm_goldenMultiplier_le (r : ℝ) (n : ℕ) :
    ‖goldenMultiplier (E := E) r n‖ ≤ 5 := by
  refine opNorm_le_bound _ (by norm_num) fun g ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ae_goldenMultiplier_apply n g] with z hz
  rw [hz, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_goldenMode_le n z) (norm_nonneg _)

omit [CompleteSpace E] in
theorem tendsto_inner_goldenMultiplier (r : ℝ) (g h : SpatialL2 r E) :
    Tendsto (fun n ↦ inner ℂ h (goldenMultiplier r n g)) atTop (𝓝 0) := by
  have he (n : ℕ) : inner ℂ h (goldenMultiplier r n g) =
      ∫ z in closedUnion r, goldenMode n z * inner ℂ (h z) (g z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_goldenMultiplier_apply n g] with z hz
    rw [hz, inner_smul_right]
  simp_rw [he]
  exact tendsto_integral_goldenMode_mul (isClosed_closedUnion r).measurableSet
    (L2.integrable_inner h g)

omit [CompleteSpace E] in
theorem tendsto_norm_goldenMultiplier (r : ℝ) (g : SpatialL2 r E) :
    Tendsto (fun n ↦ ‖goldenMultiplier r n g‖) atTop (𝓝 (Real.sqrt 5 * ‖g‖)) := by
  have he (n : ℕ) : (‖goldenMultiplier r n g‖ ^ 2 : ℂ) =
      ∫ z in closedUnion r, (‖goldenMode n z‖ ^ 2 : ℂ) * inner ℂ (g z) (g z) := by
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (goldenMultiplier r n g)).symm.trans ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_goldenMultiplier_apply n g] with z hz
    rw [hz, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (goldenMode n z • g z),
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g z), norm_smul]
    push_cast
    exact mul_pow _ _ _
  have hs : Tendsto (fun n ↦ (‖goldenMultiplier r n g‖ ^ 2 : ℂ)) atTop
      (𝓝 (5 * (‖g‖ ^ 2 : ℂ))) := by
    have hg : (‖g‖ ^ 2 : ℂ) = ∫ z in closedUnion r, inner ℂ (g z) (g z) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g).symm
    simp_rw [he, hg]
    exact tendsto_integral_norm_goldenMode_sq_mul (isClosed_closedUnion r).measurableSet
      (L2.integrable_inner g g)
  have hs' : Tendsto (fun n ↦ ‖goldenMultiplier r n g‖ ^ 2) atTop (𝓝 (5 * ‖g‖ ^ 2)) := by
    simpa only [Function.comp_def, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp hs)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : 0 ≤ (5 : ℝ))] using
    hs'.sqrt

/-- An operator that asymptotically commutes with the five waves has its full
operator norm modulo compact perturbations. -/
theorem norm_le_norm_add_compact {r : ℝ} {T K : SpatialL2 r E →L[ℂ] SpatialL2 r E}
    (hT : T ∈ SpinPropagation.CommutesAsymptotically (goldenMultiplier r))
    (hK : IsCompactOperator K) : ‖T‖ ≤ ‖T + K‖ := by
  exact SpinPropagation.norm_le_norm_add_of_tendsto_commutator
    (V := goldenMultiplier (E := E) r) (norm_goldenMultiplier_le r)
    (Real.sqrt_pos.mpr (by norm_num)) (tendsto_inner_goldenMultiplier r)
    (tendsto_norm_goldenMultiplier r) (SpinPropagation.mem_commutesAsymptotically.mp hT) hK

/-- Pullback by an actual fivefold disk permutation. -/
noncomputable def diskPullback (r : ℝ) (g : GG 5 5 r r) : SpatialL2 r E →L[ℂ] SpatialL2 r E :=
  (Lp.compMeasurePreservingₗᵢ ℂ g.val (diskInvariant_restrict_volume r g)).toContinuousLinearMap

omit [CompleteSpace E] in
private theorem norm_diskPullback_commutator_le {r C : ℝ} (g : GG 5 5 r r) (n : ℕ)
    (hC : 0 ≤ C) (h : ∀ z, ‖goldenMode n (g.val z) - goldenMode n z‖ ≤ C) :
    ‖diskPullback (E := E) r g * goldenMultiplier r n -
      goldenMultiplier r n * diskPullback r g‖ ≤ C := by
  let μ := volume.restrict (closedUnion r)
  let mp := diskInvariant_restrict_volume r g
  refine opNorm_le_bound _ hC fun f ↦ ?_
  have hcomp (u : SpatialL2 r E) : diskPullback r g u =ᵐ[μ] fun z ↦ u (g.val z) :=
    Lp.coeFn_compMeasurePreserving u mp
  have he (z : ℂ) : ((goldenMode n (g.val z) - goldenMode n z) • f (g.val z)) =
      goldenMode n (g.val z) • f (g.val z) - goldenMode n z • f (g.val z) := sub_smul _ _ _
  have hdef := mp.quasiMeasurePreserving.ae_eq_comp (ae_goldenMultiplier_apply n f)
  have hnorm :
      ‖diskPullback r g (goldenMultiplier r n f) - goldenMultiplier r n (diskPullback r g f)‖ ≤
        C * ‖diskPullback r g f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (diskPullback r g (goldenMultiplier r n f))
      (goldenMultiplier r n (diskPullback r g f)), hcomp (goldenMultiplier r n f), hdef,
      ae_goldenMultiplier_apply n (diskPullback r g f), hcomp f] with z hsub hg hd hp hf
    simp only [Pi.sub_apply, Function.comp_apply] at hsub hd
    rw [hsub, hg, hd, hp, hf, ← he z, norm_smul]
    exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)
  simpa [diskPullback] using hnorm

omit [CompleteSpace E] in
/-- Every measure-preserving pullback with uniformly vanishing Fibonacci defects
belongs to the algebra of operators asymptotically commuting with the waves. -/
theorem diskPullback_mem_commutesAsymptotically {r : ℝ} (g : GG 5 5 r r) {C : ℕ → ℝ}
    (hC : Tendsto C atTop (𝓝 0)) (h₀ : ∀ n, 0 ≤ C n)
    (h : ∀ n z, ‖goldenMode n (g.val z) - goldenMode n z‖ ≤ C n) :
    diskPullback (E := E) r g ∈ SpinPropagation.CommutesAsymptotically (goldenMultiplier r) := by
  rw [SpinPropagation.mem_commutesAsymptotically, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hC ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  exact (norm_diskPullback_commutator_le g n (h₀ n) (h n)).trans_lt
    (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (h₀ n)] using hN n hn)

omit [CompleteSpace E] in
/-- A bounded operator represented by a pointwise field commutes with scalar
multiplication, including for a detector with more than one component. -/
theorem mem_commutesAsymptotically_of_pointwise {r : ℝ}
    {T : SpatialL2 r E →L[ℂ] SpatialL2 r E} (A : ℂ → E →L[ℂ] E)
    (hA : ∀ f : SpatialL2 r E, T f =ᵐ[volume.restrict (closedUnion r)] fun z ↦ A z (f z)) :
    T ∈ SpinPropagation.CommutesAsymptotically (goldenMultiplier r) := by
  rw [SpinPropagation.mem_commutesAsymptotically]
  have he (n : ℕ) : T * goldenMultiplier r n = goldenMultiplier r n * T := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hA (goldenMultiplier r n f), ae_goldenMultiplier_apply n (T f),
      hA f, ae_goldenMultiplier_apply n f] with z h₁ h₂ h₃ h₄
    change (T (goldenMultiplier r n f)) z = (goldenMultiplier r n (T f)) z
    rw [h₁, h₂, h₃, h₄, map_smul]
  simp_rw [he, sub_self]
  exact tendsto_const_nhds

open scoped Real goldenRatio in
private theorem exists_bound_goldenMode_defect {r : ℝ} (g : GG 5 5 r r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, ‖goldenMode n (g.val z) - goldenMode n z‖ ≤
      C * (20 * π * |ψ| ^ n) := by
  obtain ⟨w, rfl⟩ := FiniteErrors.exists_wordPerm_eq g
  exact ⟨w.length, Nat.cast_nonneg _, fun n z ↦ by
    simpa only [FiniteErrors.wordPerm_apply] using goldenMode_defect_applyWord_le n r w z⟩

omit [CompleteSpace E] in
/-- All actual fivefold disk pullbacks asymptotically commute with the waves. -/
theorem diskPullback_mem_golden {r : ℝ} (g : GG 5 5 r r) :
    diskPullback (E := E) r g ∈ SpinPropagation.CommutesAsymptotically (goldenMultiplier r) := by
  obtain ⟨C, hC, hg⟩ := exists_bound_goldenMode_defect g
  apply diskPullback_mem_commutesAsymptotically g
    (by simpa using tendsto_goldenMode_bound.const_mul C) (fun n ↦ ?_) hg
  positivity

/-- The norm closure of the algebra generated by actual disk pullbacks and
bounded operators acting pointwise by detector fields. -/
noncomputable def spatialAlgebra (r : ℝ) :
    Subalgebra ℂ (SpatialL2 r E →L[ℂ] SpatialL2 r E) :=
  Subalgebra.topologicalClosure (Algebra.adjoin ℂ (Set.range (diskPullback (E := E) r) ∪
    {T | ∃ A : ℂ → E →L[ℂ] E,
      ∀ f : SpatialL2 r E, T f =ᵐ[volume.restrict (closedUnion r)] fun z ↦ A z (f z)}))

omit [CompleteSpace E] in
theorem spatialAlgebra_le_commutesAsymptotically (r : ℝ) :
    spatialAlgebra (E := E) r ≤ SpinPropagation.CommutesAsymptotically (goldenMultiplier r) := by
  unfold spatialAlgebra
  refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_)
    (SpinPropagation.isClosed_commutesAsymptotically (norm_goldenMultiplier_le r))
  rintro T (⟨g, rfl⟩ | ⟨A, hA⟩)
  · exact diskPullback_mem_golden g
  · exact mem_commutesAsymptotically_of_pointwise A hA

/-- The operator norm of a fivefold spatial operator is its norm modulo compacts. -/
theorem norm_le_norm_add_compact_of_mem_spatialAlgebra {r : ℝ}
    {T K : SpatialL2 r E →L[ℂ] SpatialL2 r E} (hT : T ∈ spatialAlgebra r)
    (hK : IsCompactOperator K) : ‖T‖ ≤ ‖T + K‖ :=
  norm_le_norm_add_compact (T := T) (K := K)
    (spatialAlgebra_le_commutesAsymptotically (E := E) r hT) hK

/-- The fivefold spatial algebra contains no nonzero compact operator. -/
theorem eq_zero_of_mem_spatialAlgebra_of_isCompactOperator {r : ℝ}
    {T : SpatialL2 r E →L[ℂ] SpatialL2 r E} (hT : T ∈ spatialAlgebra r)
    (hK : IsCompactOperator T) : T = 0 :=
  SpinPropagation.eq_zero_of_isCompactOperator (A := spatialAlgebra (E := E) r)
    (fun _ hT _ hK ↦ norm_le_norm_add_compact_of_mem_spatialAlgebra hT hK) hT hK

/-- The distance from a nonzero finite-rank orthogonal projector to the
fivefold spatial algebra is exactly one half. -/
theorem infDist_starProjection_spatialAlgebra {r : ℝ}
    (W : Submodule ℂ (SpatialL2 r E)) [FiniteDimensional ℂ W] (hW : W ≠ ⊥) :
    Metric.infDist W.starProjection (spatialAlgebra (E := E) r) =
      1 / 2 :=
  SpinPropagation.infDist_starProjection_eq_half (A := spatialAlgebra (E := E) r)
    (fun _ hT _ hK ↦ norm_le_norm_add_compact_of_mem_spatialAlgebra hT hK) W hW

/-- A spatial contraction preserving the code pointwise is at distance one
from its nonzero finite-rank orthogonal projector. -/
theorem norm_starProjection_sub_eq_one_of_mem_spatialAlgebra {r : ℝ}
    (W : Submodule ℂ (SpatialL2 r E)) [FiniteDimensional ℂ W] (hW : W ≠ ⊥)
    {T : SpatialL2 r E →L[ℂ] SpatialL2 r E} (hT : T ∈ spatialAlgebra r) (h₀ : ‖T‖ ≤ 1)
    (hfix : ∀ x ∈ W, T x = x) : ‖W.starProjection - T‖ = 1 :=
  SpinPropagation.norm_starProjection_sub_eq_one (A := spatialAlgebra (E := E) r)
    (fun _ hU _ hK ↦ norm_le_norm_add_compact_of_mem_spatialAlgebra hU hK) W hW hT h₀ hfix

end TDCSG.Five
