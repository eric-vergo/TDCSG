/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.RationalRow
import Mathlib.FieldTheory.Extension

/-!
# Integral numerators of real half-weight readings

The doubled real part of a character value is an algebraic integer, and its conjugates
are real in `[-2, 2]`. The zero last digit cancels the factor of two in the denominator.
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.ReadingNorm

open ComplexConjugate DigitNorm RationalRow ThermalCover

variable {N : ℕ} [NeZero N] {K : IntermediateField ℚ ℂ}

/-- Twice the real part of a digit is an algebraic integer. -/
theorem isIntegral_double_re {z : ℂ} (hz : Digit z) :
    IsIntegral ℤ ((2 * z.re : ℝ) : ℂ) := by
  rw [← Complex.add_conj]
  exact hz.isIntegral.add (hz.isIntegral.map (starRingEnd ℂ).toIntAlgHom)

private theorem digit_conjugate {z : ℂ} {x : K} (hx : (x : ℂ) = (z.re : ℂ))
    (hz : Digit z) (σ : K →ₐ[ℚ] ℂ) : ∃ w : ℂ, Digit w ∧ σ x = (w.re : ℂ) := by
  rcases hz with rfl | ⟨n, hn, hp⟩
  · have hx₀ : x = 0 := K.val.injective (by simpa using hx)
    exact ⟨0, Digit.zero, by simp [hx₀]⟩
  let lift : IntermediateField.Lifts ℚ ℂ ℂ := ⟨K, σ⟩
  have hz : IsIntegral K z := (show Digit z from Or.inr ⟨n, hn, hp⟩).isIntegral.tower_top
  obtain ⟨L, ⟨hKL, hσ⟩, hL⟩ := lift.exists_lift_of_splits' hz (IsAlgClosed.splits _)
  let y : L.carrier := ⟨z, hL⟩
  let w := L.emb y
  have hy : y ^ n = 1 := Subtype.ext hp
  have hw : w ^ n = 1 := by rw [← map_pow, hy, map_one]
  have htrace : ∀ {v : ℂ}, v ^ n = 1 → (2 : ℂ) * ↑v.re = v + v⁻¹ := by
    intro v hv
    rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hv hn.ne'), Complex.add_conj]
    push_cast
    rfl
  have he : (2 : L.carrier) * IntermediateField.inclusion hKL x = y + y⁻¹ := by
    apply L.carrier.val.injective
    rw [map_mul, map_ofNat, map_add, map_inv₀]
    change 2 * (x : ℂ) = z + z⁻¹
    rw [hx, htrace hp]
  have hm := congrArg L.emb he
  simp only [map_mul, map_ofNat, map_add, map_inv₀, hσ] at hm
  change 2 * σ x = w + w⁻¹ at hm
  rw [← htrace hw] at hm
  exact ⟨w, Or.inr ⟨n, hn, hw⟩, mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hm⟩

private def dyadicPrefix {A : Type*} [Ring A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | n + 1 => 2 * dyadicPrefix f n + f n

private theorem map_prefix {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (f : ℕ → A)
    (n : ℕ) : φ (dyadicPrefix f n) = dyadicPrefix (fun i ↦ φ (f i)) n := by
  induction n with
  | zero => simp [dyadicPrefix]
  | succ n ih => rw [dyadicPrefix, dyadicPrefix, map_add, map_mul, map_ofNat, ih]

private theorem prefix_block (f : ℕ → ℂ) (n : ℕ) :
    dyadicPrefix f n = (2 : ℂ) ^ n * ((1 / 2) * block f (1 / 2) n) := by
  induction n with
  | zero => simp [dyadicPrefix, block]
  | succ n ih =>
    rw [dyadicPrefix, ih, block_succ, pow_succ, div_pow, one_pow]
    field_simp

private theorem prefix_integral (f : ℕ → K) (hf : ∀ i, IsIntegral ℤ (2 * f i)) (n : ℕ) :
    IsIntegral ℤ (2 * dyadicPrefix f n) := by
  induction n with
  | zero => simpa [dyadicPrefix] using (isIntegral_zero : IsIntegral ℤ (0 : K))
  | succ n ih =>
    rw [dyadicPrefix, mul_add]
    exact ((isIntegral_natCast (R := ℤ) (B := K) 2).mul ih).add (hf n)

private theorem prefix_bounds (f : ℕ → ℂ) (h₀ : f 0 = 1)
    (hf : ∀ i, (f i).im = 0 ∧ |(f i).re| ≤ 1) (n : ℕ) :
    (dyadicPrefix f (n + 1)).im = 0 ∧ 1 ≤ (dyadicPrefix f (n + 1)).re ∧
      (dyadicPrefix f (n + 1)).re ≤ (2 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num [dyadicPrefix, h₀]
  | succ n ih =>
    obtain ⟨hi, hl, hu⟩ := ih
    obtain ⟨hi', hh⟩ := hf (n + 1)
    obtain ⟨hl', hu'⟩ := abs_le.mp hh
    rw [dyadicPrefix, pow_succ]
    norm_num [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, hi, hi']
    exact ⟨by linarith, by linarith⟩

private theorem scaled_prefix (χ : DirichletCharacter ℂ N) :
    dyadicPrefix (fun i : ℕ ↦ ((χ (i + 1 : ℕ)).re : ℂ)) N =
      ((2 ^ N - 1 : ℕ) : ℂ) * ((kernel χ (1 / 2)).re : ℂ) := by
  let f : ℕ → ℂ := fun i ↦ χ (i + 1 : ℕ)
  have h := period_kernel (z := 1 / 2) χ (dvd_refl N) (by norm_num)
  change (1 / 2) * block f (1 / 2) N = _ at h
  have hs : dyadicPrefix f N = ((2 ^ N - 1 : ℕ) : ℂ) * kernel χ (1 / 2) := by
    rw [prefix_block, h, ← mul_assoc, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast
    congr 1
    rw [div_pow, one_pow]
    field_simp
  have hp (n : ℕ) :
      (dyadicPrefix (fun i ↦ ((f i).re : ℂ)) n).re = (dyadicPrefix f n).re ∧
      (dyadicPrefix (fun i ↦ ((f i).re : ℂ)) n).im = 0 := by
    induction n with
    | zero => simp [dyadicPrefix]
    | succ n ih =>
      simp [dyadicPrefix, Complex.mul_re, Complex.mul_im, ih.1, ih.2]
  apply Complex.ext
  · rw [(hp N).1, hs]
    simp only [Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, Complex.ofReal_re]
  · rw [(hp N).2, Complex.mul_im]
    simp only [Complex.natCast_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero]

/-- The period denominator clears the real reading. Every embedding sends the numerator into
`[0, 2 ^ N - 1]`, with zero imaginary part. -/
theorem period_numerator (χ : DirichletCharacter ℂ N)
    (hχ : ∀ x : ZMod N, ((χ x).re : ℂ) ∈ K) :
    ∃ u : K, (u : ℂ) = ((2 ^ N - 1 : ℕ) : ℂ) * ((kernel χ (1 / 2)).re : ℂ) ∧
      IsIntegral ℤ u ∧ ∀ σ : K →ₐ[ℚ] ℂ,
        (σ u).im = 0 ∧ 0 ≤ (σ u).re ∧ (σ u).re ≤ (2 ^ N - 1 : ℕ) := by
  let f : ℕ → K := fun i ↦ ⟨_, hχ (i + 1 : ℕ)⟩
  have h₀ : f 0 = 1 := by apply Subtype.ext; simp [f]
  refine ⟨dyadicPrefix f N, (map_prefix K.val.toRingHom f N).trans (scaled_prefix χ), ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    cases n with
    | zero => simpa [dyadicPrefix, h₀] using (isIntegral_one : IsIntegral ℤ (1 : K))
    | succ n =>
      have he : f (n + 1) = 0 := by
        apply Subtype.ext
        change ((χ (↑(n + 1 + 1 : ℕ) : ZMod (n + 1 + 1))).re : ℂ) = 0
        rw [ZMod.natCast_self, χ.map_zero' (by omega)]
        simp
      rw [dyadicPrefix, he, add_zero]
      apply prefix_integral
      intro i
      apply (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp
      change IsIntegral ℤ (K.val (2 * f i))
      rw [map_mul, map_ofNat]
      change IsIntegral ℤ ((2 : ℂ) * ((χ (i + 1 : ℕ)).re : ℂ))
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        isIntegral_double_re (Digit.mulChar χ (i + 1 : ℕ))
  · intro σ
    have heq := map_prefix σ.toRingHom f N
    change σ (dyadicPrefix f N) = dyadicPrefix (fun i ↦ σ (f i)) N at heq
    rw [heq]
    have hf (i : ℕ) : (σ (f i)).im = 0 ∧ |(σ (f i)).re| ≤ 1 := by
      obtain ⟨w, hw, he⟩ := digit_conjugate (x := f i) rfl (Digit.mulChar χ (i + 1 : ℕ)) σ
      rw [he, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, (Complex.abs_re_le_norm _).trans hw.norm_le_one⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    obtain ⟨hi, hl, hu⟩ := prefix_bounds (fun i ↦ σ (f i)) (by simp [h₀]) hf n
    refine ⟨hi, by linarith, ?_⟩
    simpa only [Nat.cast_sub (Nat.one_le_pow (n + 1) 2 (by decide)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] using hu

end TDCSG.Continuation.RealThermal.Half.ReadingNorm
