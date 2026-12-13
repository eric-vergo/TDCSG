/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.QuarticCosets
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Separation of cyclotomic integers

A bound on every conjugate of a nonzero cyclotomic integer gives a lower bound on its
modulus. We retain the two factors coming from the given complex embedding and its
conjugate in the field norm. Switch displacements have a conjugate bound linear in
the number of steps.
-/

@[expose] public section

open Complex Finset NumberField
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

/-- A cyclotomic integer with absolute value at most `H` in each complex embedding. -/
def CyclotomicSize (n : ℕ) (H : ℝ) (z : ℂ) : Prop :=
  ∃ u : cyclotomicField n, (u : ℂ) = z ∧ IsIntegral ℤ u ∧
    ∀ φ : cyclotomicField n →+* ℂ, ‖φ u‖ ≤ H

namespace CyclotomicSize

variable {n : ℕ} {H H' : ℝ} {z w : ℂ}

/-- A larger bound also works. -/
theorem mono (h : CyclotomicSize n H z) (hle : H ≤ H') : CyclotomicSize n H' z := by
  obtain ⟨u, hu, hi, hb⟩ := h
  exact ⟨u, hu, hi, fun φ ↦ (hb φ).trans hle⟩

/-- The bound applies in particular to the given complex embedding. -/
theorem norm_le (h : CyclotomicSize n H z) : ‖z‖ ≤ H := by
  obtain ⟨u, rfl, _, hb⟩ := h
  exact hb (cyclotomicField n).val.toRingHom

/-- A conjugate bound is nonnegative. -/
theorem nonneg (h : CyclotomicSize n H z) : 0 ≤ H :=
  (norm_nonneg _).trans h.norm_le

/-- Zero has bound zero. -/
theorem zero (n : ℕ) : CyclotomicSize n 0 0 :=
  ⟨0, rfl, isIntegral_zero, by simp⟩

/-- One has bound one. -/
theorem one (n : ℕ) : CyclotomicSize n 1 1 :=
  ⟨1, rfl, isIntegral_one, by simp⟩

/-- Negation preserves a conjugate bound. -/
theorem neg (h : CyclotomicSize n H z) : CyclotomicSize n H (-z) := by
  obtain ⟨u, rfl, hi, hb⟩ := h
  exact ⟨-u, rfl, hi.neg, fun φ ↦ by simpa only [map_neg, norm_neg] using hb φ⟩

/-- Conjugate bounds add under addition. -/
theorem add (h : CyclotomicSize n H z) (h' : CyclotomicSize n H' w) :
    CyclotomicSize n (H + H') (z + w) := by
  obtain ⟨u, rfl, hi, hb⟩ := h
  obtain ⟨v, rfl, hi', hb'⟩ := h'
  refine ⟨u + v, rfl, hi.add hi', fun φ ↦ ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hb φ) (hb' φ))

/-- Conjugate bounds add under subtraction. -/
theorem sub (h : CyclotomicSize n H z) (h' : CyclotomicSize n H' w) :
    CyclotomicSize n (H + H') (z - w) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

/-- Conjugate bounds multiply under multiplication. -/
theorem mul (h : CyclotomicSize n H z) (h' : CyclotomicSize n H' w) :
    CyclotomicSize n (H * H') (z * w) := by
  have hH := h.nonneg
  obtain ⟨u, rfl, hi, hb⟩ := h
  obtain ⟨v, rfl, hi', hb'⟩ := h'
  refine ⟨u * v, rfl, hi.mul hi', fun φ ↦ ?_⟩
  rw [map_mul, norm_mul]
  exact mul_le_mul (hb φ) (hb' φ) (norm_nonneg _) hH

/-- Conjugation permutes the embeddings and preserves their common bound. -/
theorem «conj» (h : CyclotomicSize n H z) : CyclotomicSize n H (conj z) := by
  obtain ⟨u, rfl, hi, hb⟩ := h
  let f : cyclotomicField n →ₐ[ℚ] cyclotomicField n :=
    ((conjAe.restrictScalars ℚ).toAlgHom.comp (cyclotomicField n).val).codRestrict
      (cyclotomicField n).toSubalgebra (fun x ↦ conj_mem_cyclotomicField x.2)
  exact ⟨f u, rfl, hi.map (f.restrictScalars ℤ), fun φ ↦ hb (φ.comp f.toRingHom)⟩

private theorem one_le_prod_embeddings {K : Type} [Field K] [NumberField K] {u : K}
    (hi : IsIntegral ℤ u) (hu : u ≠ 0) :
    1 ≤ ∏ φ : K →ₐ[ℚ] ℂ, ‖φ u‖ := by
  let x : 𝓞 K := ⟨u, hi⟩
  have hx : x ≠ 0 := fun h ↦ hu (RingOfIntegers.ext_iff.mp h)
  change 1 ≤ ∏ φ : K →ₐ[ℚ] ℂ, ‖φ (x : K)‖
  rw [← Complex.norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int,
    map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

private theorem val_ne_conj_val (hn : 3 ≤ n) :
    (cyclotomicField n).val ≠
      (conjAe.restrictScalars ℚ).toAlgHom.comp (cyclotomicField n).val := by
  intro heq
  have hn₀ : n ≠ 0 := by omega
  let q := Letter.factor n .a
  have hq : q ∈ cyclotomicField n := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have he : q = conj q := DFunLike.congr_fun heq ⟨q, hq⟩
  rw [← Complex.inv_eq_conj (Letter.norm_factor n .a)] at he
  have hsq : q ^ 2 = 1 := by
    have hq₀ : q ≠ 0 := Complex.exp_ne_zero _
    rw [sq]
    exact (congrArg (q * ·) he).trans (mul_inv_cancel₀ hq₀)
  have hdiv := (isPrimitiveRoot_factor hn₀).dvd_of_pow_eq_one 2 hsq
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

/-- Two conjugate factors in the absolute norm have modulus `‖z‖`. Bounding the remaining
factors and taking square roots gives a separation estimate for nonzero integers. -/
theorem one_le_mul_pow (hn : 3 ≤ n) (hz : z ≠ 0) (h : CyclotomicSize n H z) :
    1 ≤ ‖z‖ * H ^ (n.totient / 2 - 1) := by
  classical
  have hn₀ : n ≠ 0 := by omega
  have hiq : IsIntegral ℚ (Letter.factor n .a) := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn₀)
    rw [(isPrimitiveRoot_factor hn₀).pow_eq_one]
    exact isIntegral_one
  let : NumberField (cyclotomicField n) :=
    { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hiq }
  let σ := (cyclotomicField n).val
  let τ := (conjAe.restrictScalars ℚ).toAlgHom.comp σ
  let S := (univ.erase σ).erase τ
  have hσ : σ ∈ univ := mem_univ _
  have hτ : τ ∈ univ.erase σ := mem_erase.mpr ⟨(val_ne_conj_val hn).symm, mem_univ _⟩
  have hcard : S.card = (n.totient / 2 - 1) * 2 := by
    dsimp only [S]
    rw [card_erase_of_mem hτ, card_erase_of_mem hσ, card_univ]
    have hd : Fintype.card (cyclotomicField n →ₐ[ℚ] ℂ) = n.totient := by
      rw [← finrank_cyclotomicField_of_ne_zero hn₀]
      simp
    obtain ⟨m, hm⟩ := Nat.totient_even hn
    omega
  have hH := h.nonneg
  obtain ⟨u, rfl, hi, hb⟩ := h
  have hu : u ≠ 0 := fun he ↦ hz (by rw [he]; rfl)
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [one_pow, mul_pow, ← pow_mul, ← hcard, sq]
  refine (one_le_prod_embeddings hi hu).trans ?_
  rw [← mul_prod_erase _ (fun φ : cyclotomicField n →ₐ[ℚ] ℂ ↦ ‖φ u‖) hσ,
    ← mul_prod_erase _ _ hτ, ← mul_assoc]
  have hτu : ‖τ u‖ = ‖(u : ℂ)‖ := Complex.norm_conj _
  rw [hτu]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun φ _ ↦ hb φ.toRingHom)

/-- Powers of the rotation factor have absolute value one at every embedding. -/
theorem factor_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    CyclotomicSize n 1 (Letter.factor n .a ^ k) := by
  let u : cyclotomicField n :=
    ⟨Letter.factor n .a, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hu : u ^ n = 1 := Subtype.ext (isPrimitiveRoot_factor hn).pow_eq_one
  have hk : (u ^ k) ^ n = 1 := by rw [pow_right_comm, hu, one_pow]
  refine ⟨u ^ k, rfl, ?_, fun φ ↦ ?_⟩
  · apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    rw [hk]
    exact isIntegral_one
  · have he : (φ (u ^ k)) ^ n = 1 := by rw [← map_pow, hk, map_one]
    exact (norm_eq_one_of_pow_eq_one he hn).le

end CyclotomicSize

/-- One switch is the difference of two centres times a root of unity. -/
theorem cyclotomicSize_switch_step {n : ℕ} (hn : n ≠ 0) {z c d : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (h : ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * z = c - d) :
    CyclotomicSize n 2 z := by
  have hcenter (x : ℂ) (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      CyclotomicSize n 1 x := by
    rcases hx with rfl | rfl
    · exact (CyclotomicSize.one n).neg
    · exact CyclotomicSize.one n
  obtain ⟨k, hk⟩ := h
  let q := Letter.factor n .a ^ k
  change q * z = c - d at hk
  have hnorm : ‖q‖ = 1 := by simp only [q, norm_pow, Letter.norm_factor, one_pow]
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hsize := (CyclotomicSize.factor_pow hn k).conj.mul ((hcenter c hc).sub (hcenter d hd))
  change CyclotomicSize n (1 * (1 + 1)) (conj q * (c - d)) at hsize
  rw [← hk, ← Complex.inv_eq_conj hnorm, inv_mul_cancel_left₀ hq] at hsize
  norm_num at hsize
  exact hsize

/-- All displacements in a block of `L` switches have conjugates bounded by `2 * L`. -/
theorem cyclotomicSize_sub_of_switch {n : ℕ} {a c : ℕ → ℂ} (hn : n ≠ 0)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    {s L i j : ℕ} (hi : s ≤ i) (hi' : i ≤ s + L) (hj : s ≤ j) (hj' : j ≤ s + L) :
    CyclotomicSize n (2 * L) (a i - a j) := by
  have hblock (x y : ℕ) (hxy : x ≤ y) :
      CyclotomicSize n (2 * ((y - x : ℕ) : ℝ)) (a y - a x) := by
    induction y, hxy using Nat.le_induction with
    | base => simpa using CyclotomicSize.zero n
    | succ y hxy ih =>
      have h := (cyclotomicSize_switch_step hn (hcenter (y + 1)) (hcenter y) (hstep y)).add ih
      rw [sub_add_sub_cancel] at h
      rw [Nat.succ_sub hxy, Nat.cast_succ, mul_add, mul_one, add_comm]
      exact h
  rcases le_total j i with hji | hij
  · exact (hblock j i hji).mono (by gcongr; omega)
  · rw [← neg_sub]
    exact (hblock i j hij).neg.mono (by gcongr; omega)

end TDCSG.CriticalRadius

end
