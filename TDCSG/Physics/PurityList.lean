/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HeatRecordPurity
public import TDCSG.Physics.PurityListMoments
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Finite Gaussian preparations

A list can repeat its sites. The diagonal estimates count entries, while
the overlap matrix gives the actual coherent-state purity.
-/

@[expose] public section

namespace TDCSG.Physics.PurityList

open Finset MeasureTheory

noncomputable section

/-- The kernel at physical amplitude scale. -/
def gaussian (z : ℂ) : ℝ := Real.exp (-Complex.normSq z)

/-- Gaussian energy with explicit preparation weights, including repeated sites. -/
def pairEnergy {ι : Type*} [Fintype ι] (X : ι → ℂ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * gaussian (X i - X j)

/-- Mean photon number of the weighted coherent list. -/
def meanPhoton {ι : Type*} [Fintype ι] (X : ι → ℂ) (w : ι → ℝ) : ℝ :=
  ∑ i, w i * Complex.normSq (X i)

/-- The Gaussian square completion before integration. -/
theorem gaussian_midpoint (x y z : ℂ) :
    gaussian (x - y) ^ 2 * gaussian (x - z) ^ 2 =
      gaussian (y - z) * gaussian (x - (y + z) / 2) ^ 4 := by
  simp only [gaussian, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [show (y + z) / 2 = ((1 / 2 : ℝ) : ℂ) * (y + z) by push_cast; ring]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

/-- The planar Gaussian convolution identity at preparation scale. -/
theorem integral_gaussian_midpoint (y z : ℂ) :
    (∫ x : ℂ, gaussian (x - y) ^ 2 * gaussian (x - z) ^ 2) =
      (Real.pi / 4) * gaussian (y - z) := by
  simp_rw [gaussian_midpoint]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x : ℂ ↦ gaussian x ^ 4) ((y + z) / 2)]
  suffices h : (∫ x : ℂ, gaussian x ^ 4) = Real.pi / 4 by rw [h, mul_comm]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
    (fun x ↦ gaussian x ^ 4)]
  change (∫ x : ℝ × ℝ, gaussian (Complex.measurableEquivRealProd.symm x) ^ 4
    ∂(volume.prod volume)) = _
  have hf (x : ℝ × ℝ) : gaussian (Complex.measurableEquivRealProd.symm x) ^ 4 =
      Real.exp (-(4 : ℝ) * x.1 ^ 2) * Real.exp (-(4 : ℝ) * x.2 ^ 2) := by
    rw [gaussian, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simp only [Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply]
    ring
  simp_rw [hf]
  rw [integral_prod_mul (fun u : ℝ ↦ Real.exp (-(4 : ℝ) * u ^ 2))
    (fun u : ℝ ↦ Real.exp (-(4 : ℝ) * u ^ 2)), integral_gaussian, ← pow_two,
    Real.sq_sqrt (by positivity)]

/-- Keeping the diagonal bounds every positive pair sum with a nonnegative kernel.
Injectivity of the site map is unnecessary. -/
theorem diagonal_le_weighted_sum {ι : Type*} [Fintype ι] (X : ι → ℂ) (w : ι → ℝ)
    (K : ℂ → ℝ) (hw : ∀ i, 0 ≤ w i) (hK : ∀ z, 0 ≤ K z) :
    K 0 * (∑ i, w i ^ 2) ≤ ∑ i, ∑ j, w i * w j * K (X i - X j) := by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [sub_self, pow_two, mul_comm (K 0)] using
    (single_le_sum (f := fun j ↦ w i * w j * K (X i - X j))
      (fun j _ ↦ mul_nonneg (mul_nonneg (hw i) (hw j)) (hK _)) (mem_univ i))

/-- Local mass is controlled by the sum of squared weights and the local count. -/
theorem local_mass_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ s, w i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, w i ^ 2 := by
  simpa [mul_comm] using sum_mul_sq_le_sq_mul_sq s w (fun _ ↦ (1 : ℝ))

/-- Equal weights turn the local diagonal into local mass divided by list length. -/
theorem equal_local_sum_sq {N : ℕ} (s : Finset (Fin N)) :
    (∑ _i ∈ s, ((N : ℝ)⁻¹) ^ 2) = (∑ _i ∈ s, (N : ℝ)⁻¹) / N := by
  simp [div_eq_mul_inv, pow_two, mul_assoc]

/-- A weighted coherent-state Gram matrix for nonnegative preparation weights. -/
def weightedGram {ι : Type*} (X : ι → ℂ) (w : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (Real.sqrt (w i) : ℂ) * Real.sqrt (w j) * HeatRecord.overlap 1 (X i) (X j)

/-- The trace of the Gram square is the physical Gaussian energy of the list. -/
theorem weightedGram_purity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (weightedGram X w ^ 2).trace = (pairEnergy X w : ℂ) := by
  rw [pow_two, Matrix.trace, pairEnergy]
  push_cast
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  simp only [weightedGram, Matrix.of_apply]
  rw [show (Real.sqrt (w i) : ℂ) * Real.sqrt (w j) * HeatRecord.overlap 1 (X i) (X j) *
      ((Real.sqrt (w j) : ℂ) * Real.sqrt (w i) * HeatRecord.overlap 1 (X j) (X i)) =
      (Real.sqrt (w i) : ℂ) ^ 2 * (Real.sqrt (w j) : ℂ) ^ 2 *
        (HeatRecord.overlap 1 (X i) (X j) * HeatRecord.overlap 1 (X j) (X i)) by ring,
    HeatRecord.overlap_cycle]
  simp only [← Complex.ofReal_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hw j), neg_mul, one_mul,
    dist_eq_norm, Complex.sq_norm, gaussian]

/-- Scaling the physical amplitudes multiplies the mean photon number. -/
theorem meanPhoton_scale {ι : Type*} [Fintype ι] (X : ι → ℂ) (w : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    meanPhoton (fun i ↦ (Real.sqrt t : ℂ) * X i) w = t * meanPhoton X w := by
  simp only [meanPhoton, mul_sum, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt ht]
  exact sum_congr rfl fun i _ ↦ by rw [mul_left_comm (w i)]

/-- Probe intensity t uses physical amplitudes scaled by the square root of t. -/
theorem pairEnergy_scale_eq_heat {N : ℕ} (X : Fin N → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    pairEnergy (fun i ↦ (Real.sqrt t : ℂ) * X i) (fun _ ↦ (N : ℝ)⁻¹) =
      HeatRecord.heat X t := by
  rw [pairEnergy, HeatRecord.heat, Fintype.sum_prod_type]
  simp only [gaussian, ← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt ht,
    Continuation.MultiplicativeSpectrum.pairDistance, dist_eq_norm, neg_mul, div_eq_mul_inv,
    sum_mul, ← Complex.normSq_eq_norm_sq, ← inv_pow]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pow_two, mul_comm]

end

end TDCSG.Physics.PurityList
