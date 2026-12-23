/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Comparing three observations of a cyclic law

Run `lake env lean scripts/continuation/SpinMeasurement.lean` after `lake build TDCSG`.

The signed interpolation uses positive-exponent modes. The pentagon Gram matrix
uses the opposite sign. The calibrated interval test converts counterclockwise
labels to clockwise turn counts before it reads a probability.
-/

namespace SpinMeasurement

open TDCSG TDCSG.Continuation.SpinGerm TDCSG.Walls.MarkedMean
open scoped Real

/-- The real array used by the marked test is the entire site law away from integral
times. At integral times the entire law has a separate signed sample formula. -/
theorem site_weight {N : ℕ} [NeZero N] (j : ZMod N) (ε t : ℝ) (h : Real.sin (π * t) ≠ 0) :
    site ε t j = (weight ε t j : ℂ) := by
  have hs : Complex.sin (π * (t : ℂ)) ≠ 0 := by exact_mod_cast h
  have ht := site_cotangent ε hs j
  rw [weight]
  push_cast
  rw [eq_div_iff (NeZero.ne (N : ℂ)), mul_comm, ht]
  ring_nf

/-- At half time the calibrated probability is exactly the interpolated weight
at the inverse multiplier. -/
example {N k : ℕ} [NeZero N] {R : ℝ} (P : Placement N R k) (hk : 0 < k)
    (hN : 2 * k ≤ N) (a : (ZMod N)ˣ) :
    (reading P half a : ℂ) = site (1 / (2 * N)) (1 / 2) (↑a⁻¹ : ZMod N) := by
  rw [reading_eq P hk hN, half]
  have hs : Real.sin (π * (1 / 2)) ≠ 0 := by
    rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero
  simpa using (site_weight (↑a⁻¹ : ZMod N) (1 / (2 * N)) (1 / 2) hs).symm

open TDCSG.Physics.BlindSpectrum Complex ZMod
open scoped ZMod

/-- The tangent law has gain one tenth and signed interpolation time minus five halves.
Reversing the frequency in the Fourier transform is essential. -/
theorem site_p (j : ZMod 5) : site (1 / 10) (-5 / 2) j = (p j : ℂ) := by
  have hπ : exp (π * I * (-5 / 2)) = -I := by
    rw [show (π : ℂ) * I * (-5 / 2) = -(π / 2 * I) + -(π * I) + -(π * I) by ring,
      exp_add, exp_add, exp_neg, exp_neg, exp_pi_mul_I, exp_pi_div_two_mul_I]
    simp
  have hφ : phase 5 (-5 / 2) = -1 := by
    rw [phase, ← exp_pi_mul_I]
    congr 1
    push_cast
    ring
  suffices site (1 / 10) (-5 / 2) = fun k : ZMod 5 ↦ (p k : ℂ) from congrFun this j
  apply dft.injective
  rw [dft_p]
  funext k
  have hf := fourier (1 / 10) (-5 / 2) (-k)
  rw [dft_apply]
  simp only [smul_eq_mul, ← mul_neg]
  rw [hf]
  by_cases hk : k = 0
  · simp [hk, mode, band]
  rw [mode_eq _ _ (neg_ne_zero.mpr hk), hφ, hπ]
  have h : (-k).val + k.val = 5 :=
    (by decide : ∀ l : ZMod 5, l ≠ 0 → (-l).val + l.val = 5) k hk
  have hn : (-1 : ℂ) ^ (-k).val = -(-1 : ℂ) ^ k.val := by
    apply mul_right_cancel₀ (pow_ne_zero k.val (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
    rw [← pow_add, h, neg_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [band, ite_eq_right hk, hn]
  push_cast
  ring

/-- At every overlapping radius a single test isolates label one, by membership through
radius two and by nonmembership above it. With width one the second test repeats the first.
The two arrays give unequal probabilities and equal spectra for every mode weight. -/
theorem marked_separation {R : ℝ} (hR : 1 < R) :
    ∃ P : Placement 5 R 1,
      (∀ x, (if R ≤ 2 then P.site x ∈ rightDisk R else P.site x ∉ rightDisk R) ↔ x = 0) ∧
      reading P p 1 ≠ reading P q 1 ∧
      ∀ d, (weightedFourierGram p d).charpoly = (weightedFourierGram q d).charpoly := by
  have hp : Nonempty (Placement 5 R 1) := by
    by_cases h : R = 2
    · subst R
      exact two_placement (by decide) (by decide) (by decide)
    exact singleton_placement (by decide) hR h
  obtain ⟨P⟩ := hp
  refine ⟨P, fun x ↦ ?_, ?_, charpoly_eq⟩
  · simpa only [flag, Nat.lt_one_iff, ZMod.val_eq_zero] using P.accepts x
  rw [reading_eq P (by decide) (by decide), reading_eq P (by decide) (by decide)]
  change p 1 ≠ p 3
  exact p_injective.ne (by decide)

#print axioms site_weight
#print axioms site_p
#print axioms marked_separation

end SpinMeasurement
