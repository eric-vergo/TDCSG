/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.RingTheory.Algebraic.Integral
public import TDCSG.Physics.BlindSpectrumMatrix

/-!
# A full-spectrum collision on five sites

Two positive laws on the regular pentagon give the same characteristic
polynomials under every common diagonal weight on the Fourier Gram matrix.
The laws are unrelated by a rotation or a reflection.
-/

@[expose] public section

namespace TDCSG.Physics.BlindSpectrum

open ZMod Matrix AddChar
open scoped ZMod ComplexConjugate

/-- The Fourier Gram matrix of a law on the cyclic sites. -/
noncomputable def fourierGram {n : ℕ} [NeZero n] (p : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  fun i j => 𝓕 (fun k => (p k : ℂ)) (i - j)

/-- The matrix after weighting each Fourier mode by the square root of its mass. -/
noncomputable def weightedFourierGram {n : ℕ} [NeZero n] (p d : ZMod n → ℝ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  weight (fun i => (Real.sqrt (d i) : ℂ)) (fun i => (Real.sqrt (d i) : ℂ)) (fourierGram p)

/-- The Fourier Gram matrix is the sum of the phase columns' outer products. -/
theorem fourierGram_apply {n : ℕ} [NeZero n] (p : ZMod n → ℝ) (i j : ZMod n) :
    fourierGram p i j =
      ∑ k, (p k : ℂ) * stdAddChar (-(k * i)) * conj (stdAddChar (-(k * j))) := by
  have norm_char (x : ZMod n) : ‖stdAddChar x‖ = 1 := by simp [stdAddChar_apply]
  simp only [fourierGram, dft_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.inv_eq_conj (norm_char _), ← map_neg_eq_inv, neg_neg, mul_sub, neg_sub,
    sub_eq_add_neg, map_add_eq_mul]
  ring

/-- Fourier modes of the first pentagon law. -/
noncomputable def band (k : ZMod 5) : ℂ :=
  if k = 0 then 1 else (Complex.I / 10) * (-1) ^ k.val

/-- The first law, obtained by inverse Fourier transform. -/
noncomputable def p (j : ZMod 5) : ℝ := (𝓕⁻ band j).re

/-- Doubling the vertex labels of a pentagon. -/
def double : Equiv.Perm (ZMod 5) where
  toFun j := 2 * j
  invFun j := 3 * j
  left_inv j := by
    change 3 * (2 * j) = j
    rw [← mul_assoc, show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
  right_inv j := by
    change 2 * (3 * j) = j
    rw [← mul_assoc, show (2 * 3 : ZMod 5) = 1 by decide, one_mul]

/-- The second pentagon law, obtained by doubling the site labels. -/
noncomputable def q (j : ZMod 5) : ℝ := p (double.symm j)

private noncomputable def phase (j : ZMod 5) : ℂ := (-1) ^ j.val

private theorem phase_ne_zero (j : ZMod 5) : phase j ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private theorem band_neg (k : ZMod 5) : band (-k) = conj (band k) := by
  by_cases hk : k = 0
  · simp [band, hk]
  have hsum : (-k).val + k.val = 5 :=
    (by decide : ∀ a : ZMod 5, a ≠ 0 → (-a).val + a.val = 5) k hk
  have hphase : phase (-k) = -phase k := by
    apply mul_right_cancel₀ (phase_ne_zero k)
    change (-1 : ℂ) ^ (-k).val * (-1) ^ k.val = -((-1) ^ k.val) * (-1) ^ k.val
    rw [← pow_add, hsum, neg_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  simp only [band, ite_eq_right hk, ite_eq_right (neg_ne_zero.mpr hk)]
  change (Complex.I / 10) * phase (-k) = conj ((Complex.I / 10) * phase k)
  rw [hphase]
  simp only [phase, map_mul, map_div₀, Complex.conj_I, map_pow, map_neg, map_one, map_ofNat]
  ring

private theorem inverse_real (j : ZMod 5) : (p j : ℂ) = 𝓕⁻ band j := by
  apply Complex.conj_eq_iff_re.mp
  rw [invDFT_apply]
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sum]
  rw [map_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod 5)) _ _ fun k => ?_
  have hnorm : ‖stdAddChar (k * j)‖ = 1 := by simp [stdAddChar_apply]
  rw [← Complex.inv_eq_conj hnorm, ← map_neg_eq_inv, ← band_neg]
  simp [Equiv.neg_apply, neg_mul]

/-- The Fourier modes of `p` are the specified modes `band`. -/
theorem dft_p : (𝓕 (fun j : ZMod 5 => (p j : ℂ))) = band := by
  simp_rw [inverse_real]
  exact LinearEquiv.apply_symm_apply _ _

private theorem sum_five {A : Type*} [AddCommMonoid A] (f : ZMod 5 → A) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [← (ZMod.finEquiv 5).toEquiv.sum_comp f, Fin.sum_univ_five]
  rfl

private noncomputable def z (j : ZMod 5) : ℂ := -stdAddChar j

private theorem z_pow_five (j : ZMod 5) : z j ^ 5 = -1 := by
  rw [z, neg_pow, ← map_nsmul_eq_pow]
  norm_num [show ∀ x : ZMod 5, 5 • x = 0 by decide]

private theorem inverse_expand (j : ZMod 5) :
    𝓕⁻ band j =
      (5 : ℂ)⁻¹ * (1 + (Complex.I / 10) * (z j + z j ^ 2 + z j ^ 3 + z j ^ 4)) := by
  rw [invDFT_apply, smul_eq_mul, sum_five]
  have hp (n : ℕ) : stdAddChar ((n : ZMod 5) * j) = stdAddChar j ^ n := by
    rw [← nsmul_eq_mul, map_nsmul_eq_pow]
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have h4 : (4 : ZMod 5) ≠ 0 := by decide
  have hv1 : (1 : ZMod 5).val = 1 := by decide
  have hv2 : (2 : ZMod 5).val = 2 := by decide
  have hv3 : (3 : ZMod 5).val = 3 := by decide
  have hv4 : (4 : ZMod 5).val = 4 := by decide
  simp only [band, ite_true, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h4, smul_eq_mul, zero_mul, map_zero_eq_one, one_mul, hv1, hv2, hv3, hv4,
    show stdAddChar ((2 : ZMod 5) * j) = stdAddChar j ^ 2 from hp 2,
    show stdAddChar ((3 : ZMod 5) * j) = stdAddChar j ^ 3 from hp 3,
    show stdAddChar ((4 : ZMod 5) * j) = stdAddChar j ^ 4 from hp 4, z]
  ring

private theorem inverse_fraction (j : ZMod 5) :
    5 * (p j : ℂ) - 1 = (Complex.I / 10) * ((1 + z j) / (1 - z j)) := by
  have h := z_pow_five j
  have hn : 1 - z j ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at h
    norm_num at h
  rw [inverse_real, inverse_expand]
  field_simp
  linear_combination -Complex.I * h

/-- The five probabilities of the first law are distinct. -/
theorem p_injective : Function.Injective p := by
  intro j k hjk
  have hz (x : ZMod 5) : 1 - z x ≠ 0 := by
    intro he
    have h := z_pow_five x
    rw [← sub_eq_zero.mp he] at h
    norm_num at h
  have he := (inverse_fraction j).symm.trans (by rw [hjk, inverse_fraction k])
  have hf := mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero (by norm_num)) he
  have hc := (div_eq_div_iff (hz j) (hz k)).mp hf
  have hzk : z j = z k := by linear_combination hc / 2
  apply injective_stdAddChar
  exact neg_injective hzk

/-- Both pentagon laws have real algebraic masses. -/
theorem algebraic (j : ZMod 5) : IsAlgebraic ℚ (p j) ∧ IsAlgebraic ℚ (q j) := by
  have hp (k : ZMod 5) : IsAlgebraic ℚ (p k) := by
    apply (isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp
    change IsAlgebraic ℚ (p k : ℂ)
    rw [inverse_real, inverse_expand, div_eq_mul_inv]
    have hI : IsAlgebraic ℚ Complex.I := IsAlgebraic.of_pow (n := 2) (by decide) (by
      rw [Complex.I_sq]
      exact isAlgebraic_one.neg)
    have hz : IsAlgebraic ℚ (z k) := IsAlgebraic.of_pow (n := 5) (by decide) (by
      rw [z_pow_five]
      exact isAlgebraic_one.neg)
    have h5 : IsAlgebraic ℚ (5 : ℂ) := isAlgebraic_natCast 5
    have h10 : IsAlgebraic ℚ (10 : ℂ) := isAlgebraic_natCast 10
    exact h5.inv.mul (isAlgebraic_one.add ((hI.mul h10.inv).mul
      (((hz.add (hz.pow 2)).add (hz.pow 3)).add (hz.pow 4))))
  exact ⟨hp j, hp (double.symm j)⟩

/-- Each probability in the first law is strictly positive. -/
theorem p_pos (j : ZMod 5) : 0 < p j := by
  have hzn : ‖z j‖ = 1 := by simp [z, stdAddChar_apply]
  have hsum : ‖z j + z j ^ 2 + z j ^ 3 + z j ^ 4‖ ≤ 4 := by
    calc
      _ ≤ ‖z j + z j ^ 2 + z j ^ 3‖ + ‖z j ^ 4‖ := norm_add_le ..
      _ ≤ (‖z j + z j ^ 2‖ + ‖z j ^ 3‖) + ‖z j ^ 4‖ := by gcongr; exact norm_add_le ..
      _ ≤ (‖z j‖ + ‖z j ^ 2‖ + ‖z j ^ 3‖) + ‖z j ^ 4‖ := by
        gcongr
        exact norm_add_le ..
      _ = _ := by norm_num [norm_pow, hzn]
  let t := (Complex.I / 10) * (z j + z j ^ 2 + z j ^ 3 + z j ^ 4)
  have ht : |t.re| ≤ 2 / 5 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hn : ‖(10 : ℂ)‖ = 10 := by norm_cast
    rw [show ‖t‖ = ‖Complex.I / 10‖ * ‖z j + z j ^ 2 + z j ^ 3 + z j ^ 4‖ by
      exact norm_mul .., norm_div, Complex.norm_I, hn]
    linarith
  change 0 < (𝓕⁻ band j).re
  rw [inverse_expand]
  change 0 < ((5 : ℂ)⁻¹ * (1 + t)).re
  have h5 : (5 : ℂ)⁻¹ = ((1 / 5 : ℝ) : ℂ) := by norm_num
  rw [h5, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp ht).1]

/-- The first law is normalized. -/
theorem sum_p : ∑ j, p j = 1 := by
  have h := congrFun dft_p 0
  rw [dft_apply_zero, band, ite_eq_left rfl] at h
  simpa using congrArg Complex.re h

/-- The Fourier modes of the doubled law are obtained by doubling the frequency. -/
theorem dft_q (k : ZMod 5) : 𝓕 (fun j : ZMod 5 => (q j : ℂ)) k = band (double k) := by
  rw [← dft_p, dft_apply, dft_apply]
  refine Fintype.sum_equiv double.symm _ _ fun j => ?_
  simp only [q]
  congr 2
  apply congrArg Neg.neg
  change j * k = double.symm j * (2 * k)
  rw [← mul_assoc, mul_comm (double.symm j) 2]
  exact congrArg (· * k) (double.apply_symm_apply j).symm

/-- No rotation or reflection of the regular pentagon identifies the two laws. -/
theorem not_dihedral (h : ZMod 5) :
    (¬ ∀ j, q j = p (j + h)) ∧ (¬ ∀ j, q j = p (h - j)) := by
  constructor
  · intro he
    have h0 := p_injective (he 0)
    change (0 : ZMod 5) = 0 + h at h0
    have : h = 0 := by simpa using h0.symm
    subst h
    exact (by decide : (3 : ZMod 5) ≠ 1) (p_injective (he 1))
  · intro he
    have h0 := p_injective (he 0)
    change (0 : ZMod 5) = h - 0 at h0
    have : h = 0 := by simpa using h0.symm
    subst h
    exact (by decide : (3 : ZMod 5) ≠ -1) (p_injective (he 1))

private theorem band_triangle (i j : ZMod 5) :
    band (i - j) = phase i * triangle (1 : ℂ) (Complex.I / 10) (-Complex.I / 10) i.val j.val *
      (phase j)⁻¹ := by
  by_cases he : i = j
  · subst j
    simp [band, triangle, phase_ne_zero]
  have hv : i.val ≠ j.val := fun h => he (ZMod.val_injective _ h)
  have hn : i - j ≠ 0 := sub_ne_zero.mpr he
  apply mul_right_cancel₀ (phase_ne_zero j)
  rw [mul_assoc _ (phase j)⁻¹, inv_mul_cancel₀ (phase_ne_zero j), mul_one]
  simp only [band, ite_eq_right hn, triangle, ite_eq_right hv]
  rw [phase, mul_assoc, ← pow_add]
  split_ifs with hij
  · have h : (i - j).val + j.val = i.val := by
      rw [ZMod.val_sub hij.le, Nat.sub_add_cancel hij.le]
    rw [h, phase, mul_comm]
  · have h : (i - j).val + j.val = i.val + 5 :=
      (by decide : ∀ a b : ZMod 5, a.val < b.val → (a - b).val + b.val = a.val + 5)
        i j (lt_of_le_of_ne (Nat.le_of_not_gt hij) hv)
    rw [h, phase, pow_add]
    norm_num
    ring

/-- The two spectra agree for every common real diagonal of mode masses, including zero entries. -/
theorem charpoly_eq (d : ZMod 5 → ℝ) :
    (weightedFourierGram p d).charpoly = (weightedFourierGram q d).charpoly := by
  have hp : fourierGram p = weight phase (fun i => (phase i)⁻¹)
      ((triangle 1 (Complex.I / 10) (-Complex.I / 10)).submatrix ZMod.val ZMod.val) := by
    ext i j
    simp only [fourierGram, dft_p, weight, submatrix_apply]
    exact band_triangle i j
  have hq : fourierGram q = weight (phase ∘ double) (fun i => (phase (double i))⁻¹)
      ((triangle 1 (Complex.I / 10) (-Complex.I / 10)).submatrix
        (ZMod.val ∘ double) (ZMod.val ∘ double)) := by
    ext i j
    simp only [fourierGram, dft_q, weight, submatrix_apply, Function.comp_apply]
    have h : double (i - j) = double i - double j := by
      change (2 : ZMod 5) * (i - j) = 2 * i - 2 * j
      exact mul_sub 2 i j
    rw [h]
    exact band_triangle _ _
  rw [weightedFourierGram, weightedFourierGram, hp, hq]
  exact weighted_charpoly_eq _ _ _ _ _ (ZMod.val_injective _) ((ZMod.val_injective _).comp
    double.injective) _ _ _ _ phase_ne_zero (fun i => phase_ne_zero (double i))

/-- When modes zero and one are populated, their phase-sensitive matrix entry
separates the two laws. -/
theorem entry_ne (d : ZMod 5 → ℝ) (h0 : 0 < d 0) (h1 : 0 < d 1) :
    weightedFourierGram p d 1 0 ≠ weightedFourierGram q d 1 0 := by
  intro h
  have hn (k : ZMod 5) (hk : 0 < d k) : (Real.sqrt (d k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hk).ne'
  simp only [weightedFourierGram, weight, fourierGram, sub_zero, dft_p, dft_q] at h
  have he := mul_left_cancel₀ (hn 1 h1) (mul_right_cancel₀ (hn 0 h0) h)
  have h1' : (1 : ZMod 5) ≠ 0 := by decide
  have h2' : (2 : ZMod 5) ≠ 0 := by decide
  change band 1 = band 2 at he
  simp only [band, ite_eq_right h1', ite_eq_right h2', show (1 : ZMod 5).val = 1 by decide,
    show (2 : ZMod 5).val = 2 by decide] at he
  apply Complex.I_ne_zero
  linear_combination -5 * he

/-- Positive normalized pentagon laws with different dihedral orbits and the same
weighted Fourier Gram characteristic polynomial for every choice of mode masses. -/
theorem five :
    (∀ j, 0 < p j ∧ 0 < q j) ∧ (∀ j, IsAlgebraic ℚ (p j) ∧ IsAlgebraic ℚ (q j)) ∧
    (∑ j, p j = 1) ∧ (∑ j, q j = 1) ∧
    (∀ h, (¬ ∀ j, q j = p (j + h)) ∧ (¬ ∀ j, q j = p (h - j))) ∧
    ∀ d, (weightedFourierGram p d).charpoly = (weightedFourierGram q d).charpoly := by
  refine ⟨fun j => ⟨p_pos j, p_pos _⟩, algebraic, sum_p, ?_, not_dihedral, charpoly_eq⟩
  change ∑ j, p (double.symm j) = 1
  rw [double.symm.sum_comp, sum_p]

end TDCSG.Physics.BlindSpectrum
