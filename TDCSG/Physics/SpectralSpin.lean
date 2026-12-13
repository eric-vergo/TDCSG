/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinHolonomy
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectrum of the fivefold return

For the N-return pullback weighted by the actual spin phase, G(x) = exp(πix)
conjugates it to translation by Nα times exp(πi(α-1))^N. Thus G times Fourier
modes are orthonormal eigenfunctions with dense eigenvalues on the unit circle.
In the periodic gauge on L² the full spectrum is the unit circle, and that of
its self-adjoint real part is the interval [-1, 1].
The trace of a fixed positive return power on modes 0 through M-1 is bounded
independently of M. At power zero that trace equals M.
-/

@[expose] public section

open TDCSG.Suspension MeasureTheory AddCircle Real Set
open scoped ComplexConjugate

noncomputable section

namespace TDCSG.Physics.Spectral

/-- The phase gained per return after passing to periodic functions. -/
def twist : _root_.Circle := Circle.exp (π * (alpha - 1))

/-- Gauge converting a periodic function to an antiperiodic one on the line. -/
def gauge (x : ℝ) : ℂ := Complex.exp (π * Complex.I * x)

/-- Weighted pullback by the Nth return in the normalized interval coordinate. -/
def pull (n : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  wordPhase 5 (fiveChord.path (fiveChord.phase x) n) * f (Int.fract (x + n * alpha))

theorem gauge_pull (n : ℕ) (f : AddCircle (1 : ℝ) → ℂ) {x : ℝ} (hx : x ∈ Ico 0 1) :
    pull n (fun y ↦ gauge y * f y) x =
      gauge x * ((twist : ℂ) ^ n * f (↑x + ↑((n : ℝ) * alpha))) := by
  rw [pull, five_phase hx, AddCircle.coe_fract, AddCircle.coe_add, ← mul_assoc, ← mul_assoc]
  congr 1
  unfold fiveSign gauge twist
  have hp : Complex.exp (-(π * Complex.I)) = -1 := by
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [← hp, ← Complex.exp_int_mul, Circle.coe_exp,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  simp only [Int.fract, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_natCast, Complex.ofReal_one,
    Int.cast_sub, Int.cast_natCast]
  congr 1
  ring

/-- Half-integer Fourier mode on the normalized section. -/
def mode (k : ℤ) (x : ℝ) : ℂ := gauge x * fourier k (x : AddCircle (1 : ℝ))

/-- Eigenvalue of the spin return on mode k. -/
def value (k : ℤ) : _root_.Circle := twist * toCircle (k • (alpha : AddCircle (1 : ℝ)))

theorem pull_mode (k : ℤ) {x : ℝ} (hx : x ∈ Ico 0 1) :
    pull 1 (mode k) x = (value k : ℂ) * mode k x := by
  unfold mode
  rw [gauge_pull 1 (fourier k) hx]
  simp only [value, Nat.cast_one, one_mul, pow_one, fourier_apply, smul_add,
    toCircle_add, Circle.coe_mul]
  ring

theorem mode_inner (k l : ℤ) :
    (∫ x : ℝ in 0..1, conj (mode k x) * mode l x) = (Pi.single l 1 : ℤ → ℂ) k := by
  rw [← fourierCoeff_fourier (T := 1), fourierCoeff_eq_intervalIntegral _ _ 0,
    zero_add, div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  have h : conj (gauge x) * gauge x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [gauge, Complex.norm_exp]
  dsimp only [mode]
  rw [map_mul, fourier_neg, smul_eq_mul, mul_mul_mul_comm, h, one_mul]

theorem dense_value : DenseRange value := by
  have h : DenseRange (fun k : ℤ ↦ k • (alpha : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_coe_iff.mpr (by simpa only [div_one] using alpha_irrational)
  have hs : Function.Surjective (@toCircle 1) := by
    intro z
    obtain ⟨x, rfl⟩ := (homeomorphCircle (T := 1) one_ne_zero).surjective z
    exact ⟨x, (homeomorphCircle_apply _ _).symm⟩
  exact (Homeomorph.mulLeft twist).surjective.denseRange.comp
    (hs.denseRange.comp h continuous_toCircle) (Homeomorph.mulLeft twist).continuous

/-- Hilbert space in the periodic gauge, with normalized Haar measure. -/
abbrev Space := Lp ℂ 2 (haarAddCircle (T := 1))

/-- Translation by the fivefold increment. -/
def shift : Space →ₗᵢ[ℂ] Space :=
  Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_add_right haarAddCircle (alpha : AddCircle (1 : ℝ)))

/-- Spin return in periodic coordinates. -/
def spin : Space →L[ℂ] Space := (twist : ℂ) • shift.toContinuousLinearMap

theorem spin_basis (k : ℤ) :
    spin (fourierBasis k) = (value k : ℂ) • fourierBasis k := by
  have h := measurePreserving_add_right haarAddCircle (alpha : AddCircle (1 : ℝ))
  have he := coeFn_fourierLp (T := 1) 2 k
  rw [coe_fourierBasis]
  have hs : shift (fourierLp 2 k) =
      (toCircle (k • (alpha : AddCircle (1 : ℝ))) : ℂ) • fourierLp 2 k := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (fourierLp 2 k) h,
      h.quasiMeasurePreserving.ae he, he, Lp.coeFn_smul
        (toCircle (k • (alpha : AddCircle (1 : ℝ))) : ℂ) (fourierLp 2 k)] with x hx hy hz hw
    change Lp.compMeasurePreserving _ h _ x = _
    rw [hx, Function.comp_apply, hy, hw, Pi.smul_apply, hz, smul_eq_mul,
      fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul, mul_comm]
  change (twist : ℂ) • shift (fourierLp 2 k) = _
  rw [hs, smul_smul, value, Circle.coe_mul]

/-- Hermitian part of the gauged return. -/
def observable : Space →L[ℂ] Space := (2 : ℂ)⁻¹ • (spin + star spin)

theorem observable_selfAdjoint : IsSelfAdjoint observable :=
  IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.add_star_self spin)

theorem observable_norm : ‖observable‖ ≤ 1 := by
  have h : ‖spin‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simp [spin, norm_smul]
  rw [observable, norm_smul, norm_inv, Complex.norm_ofNat]
  have ht := norm_add_le spin (star spin)
  change _ ≤ _ + ‖ContinuousLinearMap.adjoint spin‖ at ht
  rw [ContinuousLinearMap.adjoint.norm_map] at ht
  linarith

theorem star_spin_basis (k : ℤ) :
    star spin (fourierBasis k) = conj (value k : ℂ) • fourierBasis k := by
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    spin_basis, inner_smul_left, inner_smul_right]
  by_cases h : j = k
  · rw [h]
  · rw [(fourierBasis (T := 1)).orthonormal.inner_eq_zero h, mul_zero, mul_zero]

private theorem basis_ext {A B : Space →L[ℂ] Space}
    (h : ∀ k, A (fourierBasis k) = B (fourierBasis k)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := (fourierBasis (T := 1)).hasSum_repr x
  have ha := A.hasSum hx
  have hb := B.hasSum hx
  simp only [map_smul, h] at ha hb
  exact ha.unique hb

theorem spin_unitary : spin ∈ unitary (Space →L[ℂ] Space) := by
  constructor <;> apply basis_ext <;> intro k <;>
    simp only [mul_apply_eq_comp, one_apply_eq_self, spin_basis,
      star_spin_basis, map_smul, smul_smul] <;>
    simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem spectrum_of_basis {A : Space →L[ℂ] Space} {z : ℂ} {k : ℤ}
    (h : A (fourierBasis k) = z • fourierBasis k) : z ∈ spectrum ℂ A := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact (Module.End.hasEigenvalue_of_hasEigenvector (f := A.toLinearMap) (μ := z)
    (x := fourierBasis k)
    ⟨Module.End.mem_eigenspace_iff.mpr h,
      (fourierBasis (T := 1)).orthonormal.ne_zero k⟩).mem_spectrum

theorem spin_spectrum : spectrum ℂ spin = Metric.sphere 0 1 := by
  apply Subset.antisymm (spectrum.subset_circle_of_unitary spin_unitary)
  intro z hz
  exact dense_value.induction_on (p := fun w ↦ (w : ℂ) ∈ spectrum ℂ spin) ⟨z, hz⟩
    ((spectrum.isClosed spin).preimage continuous_subtype_val)
    (fun k ↦ spectrum_of_basis (spin_basis k))

theorem observable_basis (k : ℤ) :
    observable (fourierBasis k) = (↑(value k : ℂ).re : ℂ) • fourierBasis k := by
  rw [observable, smul_apply, add_apply,
    spin_basis, star_spin_basis, ← add_smul, smul_smul, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat, inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem spectrum_contraction {A : Type*} [CStarAlgebra A] [NormOneClass A]
    {a : A} (ha : IsSelfAdjoint a) (h : ‖a‖ ≤ 1) :
    spectrum ℂ a ⊆ Complex.ofReal '' Icc (-1) 1 := by
  intro z hz
  have he := ha.mem_spectrum_eq_re hz
  have hn := (spectrum.norm_le_norm_of_mem hz).trans h
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hn
  exact ⟨z.re, abs_le.mp hn, he.symm⟩

theorem observable_spectrum :
    spectrum ℂ observable = Complex.ofReal '' Icc (-1) 1 := by
  let _ : Nontrivial Space := ⟨_, _, (fourierBasis (T := 1)).orthonormal.ne_zero 0⟩
  apply Subset.antisymm (spectrum_contraction (a := observable)
    observable_selfAdjoint observable_norm)
  · rintro _ ⟨x, hx, rfl⟩
    have h := dense_value.induction_on
      (p := fun w ↦ (↑(w : ℂ).re : ℂ) ∈ spectrum ℂ observable)
      (Circle.exp (arccos x))
      ((spectrum.isClosed observable).preimage
        (Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_subtype_val)))
      (fun k ↦ spectrum_of_basis (observable_basis k))
    rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_arccos hx.1 hx.2] at h

theorem mode_exp (k : ℤ) (x : ℝ) :
    mode k x = Complex.exp (2 * π * Complex.I * (k + 1 / 2 : ℂ) * x) := by
  rw [mode, gauge, fourier_coe_apply, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Trace of the nth power restricted to the first M nonnegative Fourier modes. -/
def blockTrace (n M : ℕ) : ℂ := ∑ k ∈ Finset.range M, (value k : ℂ) ^ n

theorem blockTrace_zero (M : ℕ) : blockTrace 0 M = M := by simp [blockTrace]

private theorem step_ne_one {n : ℕ} (hn : n ≠ 0) :
    (toCircle (alpha : AddCircle (1 : ℝ)) : ℂ) ^ n ≠ 1 := by
  intro he
  rw [← Circle.coe_pow, ← toCircle_nsmul] at he
  have h : n • (alpha : AddCircle (1 : ℝ)) = 0 := by
    apply injective_toCircle one_ne_zero
    rw [toCircle_zero]
    exact Subtype.ext he
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
  exact (alpha_irrational.natCast_mul hn).ne_int m hm.symm

theorem blockTrace_bound {n : ℕ} (hn : n ≠ 0) (M : ℕ) :
    ‖blockTrace n M‖ ≤ 2 / ‖(toCircle (alpha : AddCircle (1 : ℝ)) : ℂ) ^ n - 1‖ := by
  let z : ℂ := toCircle (alpha : AddCircle (1 : ℝ))
  have he : blockTrace n M = (twist : ℂ) ^ n * ∑ k ∈ Finset.range M, (z ^ n) ^ k := by
    rw [blockTrace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [value, toCircle_zsmul, zpow_natCast, Circle.coe_mul, Circle.coe_pow, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm k]
  rw [he, geom_sum_eq (step_ne_one hn), norm_mul, norm_pow, Circle.norm_coe, one_pow,
    one_mul, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by norm_num [norm_pow])

end TDCSG.Physics.Spectral
