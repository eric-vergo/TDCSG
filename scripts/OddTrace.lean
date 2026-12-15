/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation
import Mathlib.NumberTheory.MulChar.Lemmas

open ComplexConjugate TDCSG.Continuation TDCSG.Continuation.ThermalCover
open TDCSG.Continuation.RealThermal TDCSG.Continuation.RealThermal.Half.OddTrace

noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M]

private def reading (χ : DirichletCharacter ℂ N) := (kernel χ (1 / 2)).re

private theorem inverse_tie {χ : DirichletCharacter ℂ N} (hχ : Odd (orderOf χ)) :
    reading χ = reading χ⁻¹ := by
  apply (odd_order_iff hχ (by rwa [orderOf_inv] : Odd (orderOf χ⁻¹))).mpr
  right
  intro i
  rw [MulChar.inv_apply_eq_inv', ← conj_inv (DigitNorm.Digit.mulChar χ _),
    starRingEnd_self_apply]

private theorem square_differs {χ : DirichletCharacter ℂ N} (hχ : Odd (orderOf χ))
    (h : 3 < orderOf χ) : reading χ ≠ reading (χ ^ 2) := by
  have hs : Odd (orderOf (χ ^ 2)) := by
    apply hχ.of_dvd_nat
    exact orderOf_dvd_of_pow_eq_one (by
      rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
  intro he
  rcases (odd_order_iff hχ hs).mp he with he | he
  · have he' : χ = χ ^ 2 := MulChar.ext fun u ↦ by
      simpa only [ZMod.natCast_zmod_val] using he (u : ZMod N).val
    have h₁ : χ = 1 := mul_left_cancel (by rw [mul_one, ← sq, ← he'] : χ * χ = χ * 1)
    simp [h₁] at h
  have he' : χ = (χ ^ 2)⁻¹ := by
    apply MulChar.ext
    intro u
    rw [MulChar.inv_apply_eq_inv', ← conj_inv (DigitNorm.Digit.mulChar _ _)]
    simpa only [ZMod.natCast_zmod_val] using he (u : ZMod N).val
  have h₃ : χ ^ 3 = 1 := by
    rw [pow_succ, ← mul_inv_cancel (χ ^ 2)]
    exact congrArg (χ ^ 2 * ·) he'
  exact h.not_ge (Nat.le_of_dvd (by decide : 0 < 3) (orderOf_dvd_of_pow_eq_one h₃))

/-- Every listed order has a genuine conjugate tie and a distinct squared character. -/
private theorem controls (p m : ℕ) [NeZero p] (hp : p.Prime) (hm : Odd m) (hd : m ∣ p - 1)
    (hh : 3 < m) :
    ∃ χ : DirichletCharacter ℂ p, orderOf χ = m ∧ χ ≠ χ⁻¹ ∧
      reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (n := m)
    (by rwa [ZMod.card]) (Complex.isPrimitiveRoot_exp _ hm.pos.ne')
  have ho : Odd (orderOf χ) := hχ.symm ▸ hm
  refine ⟨χ, hχ, ?_, inverse_tie ho, square_differs ho (by rwa [hχ])⟩
  intro he
  have h₂ : χ ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (χ * ·) he).trans (mul_inv_cancel _)
  have := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one h₂)
  omega

example : ∃ χ : DirichletCharacter ℂ 11, orderOf χ = 5 ∧ χ ≠ χ⁻¹ ∧
    reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) :=
  controls 11 5 (by decide) (by decide) (by decide) (by decide)

example : ∃ χ : DirichletCharacter ℂ 29, orderOf χ = 7 ∧ χ ≠ χ⁻¹ ∧
    reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) :=
  controls 29 7 (by decide) (by decide) (by decide) (by decide)

example : ∃ χ : DirichletCharacter ℂ 19, orderOf χ = 9 ∧ χ ≠ χ⁻¹ ∧
    reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) :=
  controls 19 9 (by decide) (by decide) (by decide) (by decide)

example : ∃ χ : DirichletCharacter ℂ 31, orderOf χ = 15 ∧ χ ≠ χ⁻¹ ∧
    reading χ = reading χ⁻¹ ∧ reading χ ≠ reading (χ ^ 2) :=
  controls 31 15 (by decide) (by decide) (by decide) (by decide)

private theorem cross_level :
    ∃ (χ : DirichletCharacter ℂ 11) (ψ : DirichletCharacter ℂ 29),
      orderOf χ = 5 ∧ orderOf ψ = 7 ∧ reading χ ≠ reading ψ := by
  obtain ⟨χ, hχ, _⟩ := controls 11 5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ψ, hψ, _⟩ := controls 29 7 (by decide) (by decide) (by decide) (by decide)
  refine ⟨χ, ψ, hχ, hψ, fun he ↦ ?_⟩
  have h₁ : Odd (orderOf χ) := by rw [hχ]; decide
  have h₂ : Odd (orderOf ψ) := by rw [hψ]; decide
  have hz : χ (11 : ℕ) = 0 := by
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _), χ.map_zero' (by decide)]
  have hu : IsUnit (↑(11 : ℕ) : ZMod 29) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  rcases (odd_order_iff h₁ h₂).mp he with ha | ha
  · exact (hu.map ψ).ne_zero ((ha 11).symm.trans hz)
  exact ((hu.map ψ).map (conj : ℂ →+* ℂ)).ne_zero ((ha 11).symm.trans hz)

/-- At two different levels a genuine tie comes from identical rows. -/
private theorem raised_tie {χ : DirichletCharacter ℂ N} (hχ : Odd (orderOf χ)) :
    reading χ = reading (χ.changeLevel (dvd_mul_right N N)) := by
  let ψ := χ.changeLevel (dvd_mul_right N N)
  have he (i : ℕ) : χ i = ψ i := by
    by_cases hi : i.Coprime N
    · have ht := χ.changeLevel_eq_cast_of_dvd (dvd_mul_right N N)
        (ZMod.unitOfCoprime i (hi.mul_right hi))
      simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast, dvd_mul_right] using ht.symm
    rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime i _).mp hi), ψ.map_nonunit ?_]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
    exact fun h ↦ hi h.1
  have hu := allowed_of_dvd (χ := χ) hχ.pos (dvd_refl _)
  have hv : Allowed (orderOf χ) ψ := fun i ↦ by rw [← he]; exact hu i
  exact (Half.OddTrace.kernel_eq_iff hχ hu hv).mpr (.inl he)

example : ∃ χ : DirichletCharacter ℂ 11, orderOf χ = 5 ∧
    reading χ = reading (χ.changeLevel (dvd_mul_right 11 11)) := by
  obtain ⟨χ, hχ, _⟩ := controls 11 5 (by decide) (by decide) (by decide) (by decide)
  exact ⟨χ, hχ, raised_tie (by rw [hχ]; decide)⟩

example (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : ∀ i : ℕ, χ i = 0 ∨ χ i ^ 7 = 1) (hψ : ∀ i : ℕ, ψ i = 0 ∨ ψ i ^ 7 = 1) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) :=
  Half.OddTrace.series_eq_iff (m := 7) (by decide) hχ hψ

#print axioms Test.prod
#print axioms test_pair
#print axioms exists_test
#print axioms obs_eq
#print axioms Half.OddTrace.kernel_eq_iff
#print axioms Half.OddTrace.series_eq_iff
#print axioms odd_order_iff
#print axioms controls
#print axioms cross_level
#print axioms raised_tie
