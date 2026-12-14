/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChordObserverBasic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Recognizing regular polygons by their distance moments

Newton's identities give the low elementary symmetric functions from the moments. For unit
sites, complementation gives the high ones; the resulting binomial has simple roots.
-/

@[expose] public section

namespace TDCSG.Walls.ChordObserver

open Finset Polynomial
open scoped BigOperators ComplexConjugate

noncomputable section

variable {N : ℕ} {X : Fin N → ℂ}

private def symmetricSum (X : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, X i

private theorem symmetricSum_eq_zero {m k : ℕ}
    (h : ∀ j, 0 < j → j ≤ m → ∑ i, X i ^ j = 0) (hk : 0 < k) (hkm : k ≤ m) :
    symmetricSum X k = 0 := by
  classical
  have he := congrArg (MvPolynomial.aeval X : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ)
    (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at he
  have heval (l : ℕ) : MvPolynomial.aeval X (MvPolynomial.esymm (Fin N) ℂ l) =
      symmetricSum X l := by simp [MvPolynomial.esymm, symmetricSum]
  simp_rw [heval] at he
  have hz : ∑ a ∈ antidiagonal k with a.1 < k,
      (-1 : ℂ) ^ a.1 * symmetricSum X a.1 *
        MvPolynomial.aeval X (MvPolynomial.psum (Fin N) ℂ a.2) = 0 := by
    refine sum_eq_zero fun a ha ↦ ?_
    have ha' := mem_filter.mp ha
    have hadd := mem_antidiagonal.mp ha'.1
    rw [show MvPolynomial.aeval X (MvPolynomial.psum (Fin N) ℂ a.2) = 0 by
      simpa [MvPolynomial.psum] using h a.2 (by omega) (by omega), mul_zero]
  rw [hz, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

private theorem symmetricSum_compl (hX : ∀ i, ‖X i‖ = 1) {k l : ℕ} (hkl : k + l = N) :
    symmetricSum X l = (∏ i, X i) * conj (symmetricSum X k) := by
  classical
  unfold symmetricSum
  rw [map_sum, mul_sum]
  refine (sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_).symm
  · intro s hs
    have hk := (mem_powersetCard.mp hs).2
    simp [card_compl, hk, show N - k = l by omega]
  · intro s _ t _ h
    simpa using congrArg (fun s : Finset (Fin N) ↦ sᶜ) h
  · intro s hs
    have hl := (mem_powersetCard.mp hs).2
    exact ⟨sᶜ, by simp [card_compl, hl, show N - l = k by omega], compl_compl s⟩
  · intro s _
    let A := ∏ i ∈ s, X i
    let B := ∏ i ∈ sᶜ, X i
    have hu : A * conj A = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [A, norm_prod, hX]
    rw [← prod_mul_prod_compl s X]
    change (A * B) * conj A = B
    rw [mul_right_comm, hu, one_mul]

private theorem monic_binomial_of_moments [NeZero N] (hX : ∀ i, ‖X i‖ = 1)
    (h : ∀ j, 0 < j → j ≤ N / 2 → ∑ i, X i ^ j = 0) :
    ∃ b : ℂ, (∏ i, (Polynomial.X - C (X i))) = Polynomial.X ^ N - C b := by
  classical
  have hz (k : ℕ) (hk : 0 < k) (hkN : k < N) : symmetricSum X k = 0 := by
    by_cases hsmall : k ≤ N / 2
    · exact symmetricSum_eq_zero h hk hsmall
    have hl : symmetricSum X (N - k) = 0 :=
      symmetricSum_eq_zero h (by omega) (by omega)
    rw [symmetricSum_compl hX (show N - k + k = N by omega), hl, map_zero, mul_zero]
  let f (j : ℕ) : ℂ[X] :=
    (-1) ^ j * (C (symmetricSum X j) * Polynomial.X ^ (N - j))
  have hv : (∏ i, (Polynomial.X - C (X i))) = ∑ j ∈ range (N + 1), f j := by
    have hv := (univ.val.map X).prod_X_sub_X_eq_sum_esymm
    rw [Multiset.map_map] at hv
    simpa only [Finset.prod, Function.comp_def, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, Finset.esymm_map_val, symmetricSum, f] using hv
  refine ⟨-((-1) ^ N * symmetricSum X N), ?_⟩
  rw [hv, sum_range_succ]
  have hn : N - 1 + 1 = N := by have := NeZero.pos N; omega
  conv_lhs => enter [1]; rw [← hn, sum_range_succ']
  have hsum : ∑ j ∈ range (N - 1), f (j + 1) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    simp only [f, hz (j + 1) (by omega) (by omega), map_zero, zero_mul, mul_zero]
  rw [hsum, zero_add]
  simp [f, symmetricSum, pow_zero, map_mul, map_pow, sub_eq_add_neg]

/-- Unit sites whose first half of the complex moments vanish form a regular polygon. -/
theorem regular_of_unit_of_moments [NeZero N] (hX : ∀ i, ‖X i‖ = 1)
    (h : ∀ j, 0 < j → j ≤ N / 2 → siteMoment X j = 0) : Regular X := by
  classical
  obtain ⟨b, hb⟩ := monic_binomial_of_moments hX fun j hj hm ↦ by
    simpa [siteMoment, Fintype.expect_eq_sum_div_card, NeZero.ne N] using h j hj hm
  have hpow (i : Fin N) : X i ^ N = b := by
    have hc : eval (X i) (∏ j, (Polynomial.X - C (X j))) = 0 := by
      simp only [eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero (mem_univ i) (sub_self _)
    rw [hb] at hc
    exact sub_eq_zero.mp (by simpa using hc)
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hne (i : Fin N) : X i ≠ 0 := by intro he; simpa [he] using hX i
  have hb0 : b ≠ 0 := hpow i₀ ▸ pow_ne_zero _ (hne i₀)
  have hinj : Function.Injective X := by
    have hsep := separable_X_pow_sub_C b (Nat.cast_ne_zero.mpr (NeZero.ne N)) hb0
    rw [← hb] at hsep
    exact fun _ _ he ↦ hsep.inj_of_prod_X_sub_C (mem_univ _) (mem_univ _) he
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (N : ℂ))
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hex (i : Fin N) : ∃ j : Fin N, X i = X i₀ * ζ ^ j.val := by
    have he : (X i / X i₀) ^ N = 1 := by simp [div_pow, hpow, hb0]
    obtain ⟨j, hj, hζj⟩ := hζ.eq_pow_of_pow_eq_one he
    exact ⟨⟨j, hj⟩, by rw [hζj, mul_comm, div_mul_cancel₀ _ (hne i₀)]⟩
  choose e he using hex
  have heinj : Function.Injective e := fun i j hij ↦ hinj (by rw [he i, he j, hij])
  exact ⟨X i₀, ζ, Equiv.ofBijective e ⟨heinj, Finite.surjective_of_injective heinj⟩,
    hX i₀, hζ, he⟩

/-- Regular polygons have unit radii in the centered unit chart. -/
theorem Regular.norm_eq_one (h : Regular X) (i : Fin N) : ‖X i‖ = 1 := by
  obtain ⟨c, ζ, e, hc, hζ, he⟩ := h
  have hz := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (Fin.pos i).ne'
  simp [he i, hc, norm_pow, hz]

/-- Nonmultiples of the polygon's order have zero complex moment. -/
theorem Regular.siteMoment_eq_zero (h : Regular X) {k : ℕ} (hk : ¬ N ∣ k) :
    siteMoment X k = 0 := by
  obtain ⟨c, ζ, e, -, hζ, he⟩ := h
  have hz : ζ ^ k ≠ 1 := fun hz ↦ hk (hζ.dvd_of_pow_eq_one _ hz)
  unfold siteMoment
  rw [Fintype.expect_equiv e (fun i ↦ X i ^ k) (fun i ↦ (c * ζ ^ i.val) ^ k)
    (fun i ↦ congrArg (· ^ k) (he i))]
  simp_rw [mul_pow, ← pow_mul, Nat.mul_comm _ k, pow_mul]
  rw [← mul_expect, Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range]
  suffices hsum : ∑ j ∈ range N, (ζ ^ k) ^ j = 0 by simp [hsum]
  apply (mul_eq_zero.mp (_ : (∑ j ∈ range N, (ζ ^ k) ^ j) * (ζ ^ k - 1) = 0)).resolve_right
    (sub_ne_zero.mpr hz)
  rw [geom_sum_mul, ← pow_mul, mul_comm k, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

/-- A regular polygon of order at least two is centered and RMS-one. -/
theorem Regular.normalized [NeZero N] (h : Regular X) (hN : 1 < N) : Normalized X := by
  constructor
  · have hd : ¬ N ∣ 1 := fun hd ↦ (Nat.not_le_of_gt hN) (Nat.le_of_dvd (by decide) hd)
    simpa [siteMoment] using h.siteMoment_eq_zero hd
  · simp [Complex.normSq_eq_norm_sq, h.norm_eq_one]

/-- A vanishing second mode forces every radius to be one. -/
theorem norm_eq_one_of_chordAverage_two [NeZero N] (hX : Normalized X)
    (h : chordAverage X 2 = 0) (i : Fin N) : ‖X i‖ = 1 := by
  rw [chordAverage_two hX] at h
  have hn : (𝔼 i, (Complex.normSq (X i) - 1) ^ 2) ≥ 0 := by
    simp only [Fintype.expect_eq_sum_div_card]
    positivity
  have hv : radiusVariance X = 0 :=
    (add_eq_zero_iff_of_nonneg hn (Complex.normSq_nonneg _)).mp h |>.1
  have hs : ∑ j, (Complex.normSq (X j) - 1) ^ 2 = 0 := by
    simpa [radiusVariance, Fintype.expect_eq_sum_div_card, NeZero.ne N] using hv
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (Complex.normSq (X j) - 1))).mp
    hs i (mem_univ i)
  rw [pow_eq_zero_iff (by decide), sub_eq_zero, Complex.normSq_eq_norm_sq] at hi
  nlinarith [norm_nonneg (X i)]

/-- The second mode detects a regular pentagon, even if repetitions are allowed as input. -/
theorem pentagon_iff_chordAverage_two {X : Fin 5 → ℂ} (hX : Normalized X) :
    Regular X ↔ chordAverage X 2 = 0 := by
  constructor
  · intro h
    rw [chordAverage_of_unit h.norm_eq_one, h.siteMoment_eq_zero (by decide), Complex.normSq_zero]
  · intro h
    have hu := norm_eq_one_of_chordAverage_two hX h
    apply regular_of_unit_of_moments hu
    intro j hj hj₂
    have he : j = 1 ∨ j = 2 := by omega
    rcases he with rfl | rfl
    · simpa [siteMoment] using hX.1
    · simpa [chordAverage_of_unit hu] using h

/-- The second and third modes detect a regular heptagon. -/
theorem heptagon_iff_chordAverage_two_three {X : Fin 7 → ℂ} (hX : Normalized X) :
    Regular X ↔ chordAverage X 2 = 0 ∧ chordAverage X 3 = 0 := by
  constructor
  · intro h
    exact ⟨by simp [chordAverage_of_unit h.norm_eq_one, h.siteMoment_eq_zero (k := 2) (by decide)],
      by simp [chordAverage_of_unit h.norm_eq_one, h.siteMoment_eq_zero (k := 3) (by decide)]⟩
  · rintro ⟨h₂, h₃⟩
    have hu := norm_eq_one_of_chordAverage_two hX h₂
    apply regular_of_unit_of_moments hu
    intro j hj hj₃
    have he : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases he with rfl | rfl | rfl
    · simpa [siteMoment] using hX.1
    · simpa [chordAverage_of_unit hu] using h₂
    · simpa [chordAverage_of_unit hu] using h₃

end

end TDCSG.Walls.ChordObserver
