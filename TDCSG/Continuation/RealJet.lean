/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealJetStrip

/-!
# Finite real jets of one periodic Dirichlet entry

Use `above_one`, `positive` and `at_one` for arbitrary rows. Known residues and last
coefficients allow `fixed_mean` and `fixed_last`. A single switch makes any collision
simple, as in the example at level six.
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial Set
open scoped Topology

namespace TDCSG.Continuation.RealJet

open StrideMellin

variable {N : ℕ} [NeZero N] {a b : ZMod N → ℂ} {σ : ℝ}

/-- A positive multiple of a single linear factor in the generating variable suffices
to separate a real collision by its first derivative. Centered differences are allowed
throughout the strip. -/
theorem simple (hs : 0 < σ) (hn : σ ≠ 1)
    (hh : 1 < σ ∨ (numerator (a - b)).eval 1 = 0)
    (he : series a (σ : ℂ) = series b (σ : ℂ)) {c : ℝ}
    (hsw : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ w : ℝ, 0 < w ∧
      (numerator (a - b)).eval (x : ℂ) = w • ((c : ℂ) - x)) :
    deriv (series a) (σ : ℂ) ≠ deriv (series b) (σ : ℂ) := by
  intro hd
  let p := numerator (a - b)
  have hn' := ofReal_ne_one.mpr hn
  have hj := difference_jet (a := a) (b := b) (d := 2) hn' (by
    intro j hj
    interval_cases j
    · simpa using he
    · simpa using hd)
  obtain ⟨u, hu, hb, hm⟩ : ∃ u, u < σ ∧ Bounds (ray N p) u ∧
      mellin (ray N p) =ᶠ[𝓝 (σ : ℂ)] Gamma * series (a - b) := by
    rcases hh with h | h
    · refine ⟨1, h, bounds _ _, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
        (show 1 < (σ : ℂ).re from h)] with z hz
      exact ray_mellin _ hz
    · refine ⟨0, hs, bounds_centered N h, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_re).eventually_mem
        (show 0 < (σ : ℂ).re from hs)] with z hz
      exact centered_mellin h hz
  have hq : (C (c : ℂ) - X).natDegree < 2 :=
    (natDegree_sub_le _ _).trans_lt (by simp)
  have hz := hb.unique hu hq (fun t ht ↦ by
    have ht' := Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr ht)
    obtain ⟨w, hw, hw'⟩ := hsw _ ⟨Real.exp_pos _, ht'⟩
    refine ⟨weight N t * w, mul_pos (div_pos (Real.exp_pos _) (denominator_pos _ ht)) hw, ?_⟩
    unfold p
    rw [ray, hw', eval_sub, eval_C, eval_X, mul_smul])
    (jet_mul (gamma_analytic _ hs) (series_analytic _ hn') hm hj)
  exact X_sub_C_ne_zero (c : ℂ) (neg_eq_zero.mp (by rw [neg_sub, hz]))

/-- Entry at ratio five, deleting three on the principal line and two and three on
the sign line. -/
def firstSix (i : ZMod 6) : ℂ :=
  if i.val = 5 then 1 else if i.val = 2 ∨ i.val = 4 then 1 / 2 else 0

/-- Entry at the same ratio, deleting two on the principal line and three on the sign
line. This extension admits a negative entry. -/
def secondSix (i : ZMod 6) : ℂ :=
  if i.val = 5 then 1 else if i.val = 2 ∨ i.val = 3 then 1 / 2
  else if i.val = 4 then -(1 / 2) else 0

/-- The unique interior sign change occurs at one half. -/
theorem six_difference (x : ℂ) :
    (numerator (secondSix - firstSix)).eval x = x ^ 2 * (1 / 2 - x) := by
  simp only [numerator, eval_add, eval_zero, Finset.sum_range_succ, Finset.sum_range_zero,
    eval_mul, eval_C, eval_pow, eval_X, Pi.sub_apply]
  change 0 + (0 - 0) * x ^ 0 + (1 / 2 - 1 / 2) * x ^ 1 + (1 / 2 - 0) * x ^ 2 +
    (-(1 / 2) - 1 / 2) * x ^ 3 + (1 - 1) * x ^ 4 + (0 - 0) * x ^ 5 = _
  ring

/-- The exact binary collision at one calibrated entry. -/
theorem six_binary :
    firstSix ≠ secondSix ∧ ThermalCover.kernel firstSix (1 / 2) = 4 / 21 ∧
      ThermalCover.kernel secondSix (1 / 2) = 4 / 21 := by
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hd : (1 - (1 / 2 : ℂ) ^ 6) ≠ 0 := by norm_num
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have h₃ : (0 : ℂ) = 1 / 2 := congrFun h 3
    norm_num at h₃
  · apply mul_left_cancel₀ hd
    rw [← RationalRow.period_kernel _ (dvd_refl 6) hz]
    simp only [RationalRow.block, Finset.sum_range_succ, Finset.sum_range_zero]
    change (1 / 2 : ℂ) * (0 + 0 * _ + (1 / 2) * _ + 0 * _ + (1 / 2) * _ + 1 * _ +
      0 * _) = _
    norm_num
  · apply mul_left_cancel₀ hd
    rw [← RationalRow.period_kernel _ (dvd_refl 6) hz]
    simp only [RationalRow.block, Finset.sum_range_succ, Finset.sum_range_zero]
    change (1 / 2 : ℂ) * (0 + 0 * _ + (1 / 2) * _ + (1 / 2) * _ + (-(1 / 2)) * _ +
      1 * _ + 0 * _) = _
    norm_num

/-- Every real Dirichlet collision above one for these entries is simple. -/
theorem six_simple (hs : 1 < σ) (he : series secondSix (σ : ℂ) = series firstSix (σ : ℂ)) :
    deriv (series secondSix) (σ : ℂ) ≠ deriv (series firstSix) (σ : ℂ) := by
  refine simple (zero_lt_one.trans hs) hs.ne' (.inl hs) he (c := 1 / 2) fun x hx ↦
    ⟨x ^ 2, pow_pos hx.1 _, ?_⟩
  rw [six_difference, real_smul, ofReal_pow, ofReal_div, ofReal_one, ofReal_ofNat]

end TDCSG.Continuation.RealJet
