/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ZoomDecoder
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Optimal reference fidelity for finite occupation records

Each contraction is the correct logical output component of a decoder's
Stinespring isometry. The grouped decoder attains the sharp bound on every
diagonally purified input at once.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.ZoomDecoder

open scoped InnerProductSpace

variable {I E H : Type*} [Fintype I] [Fintype E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Squared fidelity of the reference test after projecting onto the
correct output letter, with the erased outcomes still orthogonal. -/
def referenceFidelity (v : I → E → H) (p : I → ℝ) : ℝ :=
  ∑ e, ‖∑ i, p i • v i e‖ ^ 2

/-- The fidelity of coherent histogram grouping on input weights `p`. -/
def histogramFidelity (h : I → E → ℝ) (p : I → ℝ) : ℝ :=
  ∑ e, (∑ i, p i * Real.sqrt (h i e)) ^ 2

/-- An arbitrary correct-output contraction cannot improve the reference test
over aligning all residual vectors separately within each erased branch. -/
theorem referenceFidelity_le (h : I → E → ℝ) (v : I → E → H) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i e, ‖v i e‖ ≤ Real.sqrt (h i e)) :
    referenceFidelity v p ≤ histogramFidelity h p := by
  unfold referenceFidelity histogramFidelity
  refine Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc
    _ ≤ ∑ i, ‖p i • v i e‖ := norm_sum_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp _)]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i e) (hp i)

/-- Aligning the correct output vectors with a unit tag attains the bound
for all reference probabilities simultaneously. -/
theorem referenceFidelity_aligned (h : I → E → ℝ) (p : I → ℝ) {t : H} (ht : ‖t‖ = 1) :
    referenceFidelity (fun i e ↦ Real.sqrt (h i e) • t) p = histogramFidelity h p := by
  simp only [referenceFidelity, histogramFidelity, smul_smul, ← Finset.sum_smul, norm_smul,
    Real.norm_eq_abs, ht, mul_one, sq_abs]

/-- The imported record radius gives the same threshold for these real
square-root histogram vectors. -/
theorem histogram_center [Nonempty I] (h : I → E → ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ p : I → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → r ^ 2 ≤ histogramFidelity h p) ↔
      ∃ c : EuclideanSpace ℝ E, ‖c‖ = 1 ∧
        ∀ i, r ≤ ⟪c, WithLp.toLp 2 (fun e ↦ Real.sqrt (h i e))⟫_ℝ := by
  have he (p : I → ℝ) :
      ‖∑ i, p i • WithLp.toLp 2 (fun e ↦ Real.sqrt (h i e))‖ ^ 2 =
        histogramFidelity h p := by
    rw [EuclideanSpace.real_norm_sq_eq, histogramFidelity]
    simp [WithLp.ofLp_sum, Pi.smul_apply, smul_eq_mul]
  simpa only [he] using
    (RecordRadius.worst_iff_center
      (fun i ↦ (WithLp.toLp 2 (fun e ↦ Real.sqrt (h i e)) : EuclideanSpace ℝ E)) hr)

namespace Preparation

open Code

variable {S X : Type*} [Fintype X] [DecidableEq I]
  (P : Preparation X I) (word : X → S → Bool) (U : Finset S)

omit [Fintype I] in
/-- The occupied retained slice has Euclidean norm equal to the root probability. -/
theorem slice_norm (i : I) (e : Lost U) :
    ‖(WithLp.toLp 2 (P.slice word U i e) : EuclideanSpace ℂ X)‖ =
      Real.sqrt (P.histogram word U i e) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (P.histogram_nonneg word U i e), histogram]
  simp [Complex.normSq_eq_norm_sq]

/-- Upper bound for the actual occupation preparation. `D i` is the
correct-output component of a decoder on the occupied retained space. -/
theorem decoder_reference_le [DecidableEq S] (D : I → EuclideanSpace ℂ X →ₗ[ℂ] H)
    (hD : ∀ i x, ‖D i x‖ ≤ ‖x‖) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    referenceFidelity (fun i e ↦ D i (WithLp.toLp 2 (P.slice word U i e))) p ≤
      histogramFidelity (P.histogram word U) p := by
  apply referenceFidelity_le _ _ _ hp
  intro i e
  exact (hD i _).trans_eq (P.slice_norm word U i e)

/-- The probability-vector objective is the quadratic form of the logical multiplier. -/
theorem histogramFidelity_eq_gram [DecidableEq S] (p : I → ℝ) :
    histogramFidelity (P.histogram word U) p =
      ∑ i, ∑ j, p i * p j * P.gram word U i j := by
  unfold histogramFidelity gram
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

end Preparation

end TDCSG.Physics.ZoomDecoder
