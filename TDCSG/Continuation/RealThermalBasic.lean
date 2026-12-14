/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RationalRow
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.House

/-!
# Real traces of character values

A small algebraic integer vanishes if the same strict bound holds under every
field embedding. On roots of unity, even discontinuous embeddings commute with
complex conjugation.
-/

@[expose] public section

open ComplexConjugate IntermediateField NumberField

namespace TDCSG.Continuation.RealThermal

open DigitNorm

noncomputable section

private theorem extend_aux (K E F : Type) [Field K] [Field E] [Field F] [Algebra K E]
    [Algebra K F] [IsAlgClosed E] [IsAlgClosed F] {ι : Type} {x : ι → E} {y : ι → F}
    (hx : IsTranscendenceBasis K x) (hy : IsTranscendenceBasis K y) :
    ∃ σ : E →+* F, ∀ k, σ (algebraMap K E k) = algebraMap K F k := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hx
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hy
  let e := hx.1.aevalEquiv.symm.toRingEquiv.trans hy.1.aevalEquiv.toRingEquiv
  refine ⟨(IsAlgClosure.equivOfEquiv E F e).toRingHom, fun k ↦ ?_⟩
  have he : e (algebraMap K _ k) = algebraMap K _ k := by
    exact (hx.1.aevalEquiv.symm.trans hy.1.aevalEquiv).commutes _
  exact (IsAlgClosure.equivOfEquiv_algebraMap E F e (algebraMap K _ k)).trans
    (congrArg (algebraMap _ F) he)

private theorem extend (K : Type) [Field K] [NumberField K] (ι φ : K →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ k : K, σ (ι k) = φ k := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have aux (f : K →+* ℂ) : let := f.toAlgebra
      IsTranscendenceBasis K (Subtype.val : s → ℂ) := by
    let := f.toAlgebra
    let : IsScalarTower ℚ K ℂ :=
      .of_algebraMap_eq fun q ↦ (f.toRatAlgHom.commutes q).symm
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ K).mp hs
  exact @extend_aux K ℂ ℂ _ _ _ ι.toAlgebra φ.toAlgebra _ _ _ _ _
    (aux _) (aux _)

/-- A nonzero algebraic integer has a conjugate of modulus at least one. -/
theorem small {z : ℂ} (hi : IsIntegral ℤ z) (h : ∀ σ : ℂ →+* ℂ, ‖σ z‖ < 1) :
    z = 0 := by
  let K := ℚ⟮z⟯
  let : NumberField K := { to_finiteDimensional := adjoin.finiteDimensional hi.tower_top }
  let x : K := AdjoinSimple.gen ℚ z
  have hx : IsIntegral ℤ x :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hi
  by_contra hn
  have hn' : (⟨x, hx⟩ : 𝓞 K) ≠ 0 := by
    intro he
    have hz : x = 0 := RingOfIntegers.ext_iff.mp he
    exact hn (show K.val x = 0 by rw [hz, map_zero])
  obtain ⟨φ, hφ⟩ := exists_conjugate_one_le_norm hn'
  obtain ⟨σ, hσ⟩ := extend K K.val.toRingHom φ
  exact (h σ).not_ge (by change 1 ≤ ‖σ (K.val.toRingHom x)‖; rw [hσ]; exact hφ)

/-- A totally real algebraic integer in the interval of radius four thirds is a
signed bit. Apply the norm argument to its square minus one. -/
theorem trit {z : ℂ} (hi : IsIntegral ℤ z)
    (hr : ∀ σ : ℂ →+* ℂ, conj (σ z) = σ z)
    (hn : ∀ σ : ℂ →+* ℂ, ‖σ z‖ ≤ 4 / 3) : z = 0 ∨ z = 1 ∨ z = -1 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  have he : z ^ 2 - 1 = 0 := by
    apply small ((hi.pow 2).sub isIntegral_one)
    intro σ
    have hp := norm_pos_iff.mpr (show σ z ≠ 0 by simpa using hz)
    have hb := hn σ
    rw [map_sub, map_pow, map_one, sq, show σ z * σ z = (‖σ z‖ : ℂ) ^ 2 by
      simpa only [hr σ] using Complex.conj_mul' (σ z)]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using sub_eq_zero.mp he)

/-- Twice the real part, as an algebraic integer when the input is integral. -/
def tr (x : ℂ) : ℂ := x + conj x

variable {x y : ℂ}

/-- Complex conjugation is inversion on digits, including zero. -/
theorem conj_inv (hx : Digit x) : conj x = x⁻¹ := by
  by_cases hz : x = 0
  · simp [hz]
  exact (Complex.inv_eq_conj (hx.norm_eq_one hz)).symm

/-- Any field embedding sends a digit to a digit. -/
theorem digit_map (σ : ℂ →+* ℂ) (hx : Digit x) : Digit (σ x) := by
  rcases hx with rfl | ⟨n, hn, he⟩
  · exact .inl (map_zero σ)
  exact .inr ⟨n, hn, by rw [← map_pow, he, map_one]⟩

/-- The real trace of a digit is an algebraic integer. -/
theorem tr_integral (hx : Digit x) : IsIntegral ℤ (tr x) := by
  rw [tr, conj_inv hx]
  exact hx.isIntegral.add hx.inv.isIntegral

/-- Field embeddings commute with the trace on digits. -/
theorem tr_map (σ : ℂ →+* ℂ) (hx : Digit x) : σ (tr x) = tr (σ x) := by
  rw [tr, tr, map_add, conj_inv hx, conj_inv (digit_map σ hx), map_inv₀]

/-- The real trace of a digit lies in the interval of radius two. -/
theorem tr_norm (hx : Digit x) : ‖tr x‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [Complex.norm_conj]; linarith [hx.norm_le_one])

@[simp] theorem tr_conj (x : ℂ) : conj (tr x) = tr x := by simp [tr, add_comm]

@[simp] theorem tr_one : tr 1 = 2 := by simp [tr]; ring

@[simp] theorem tr_zero : tr 0 = 0 := by simp [tr]

/-- The square trace identity for nonzero digits. -/
theorem tr_sq (hx : Digit x) (h : x ≠ 0) : tr (x ^ 2) = tr x ^ 2 - 2 := by
  have he : x * conj x = 1 := by rw [conj_inv hx, mul_inv_cancel₀ h]
  rw [tr, tr, map_pow]
  linear_combination -2 * he

/-- Real signs pass through the trace. -/
theorem tr_sign (hx : x ^ 2 = 1) (y : ℂ) : tr (x * y) = x * tr y := by
  have he : x = 1 ∨ x = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hx)
  rcases he with rfl | rfl <;> simp [tr]
  ring

end

end TDCSG.Continuation.RealThermal
