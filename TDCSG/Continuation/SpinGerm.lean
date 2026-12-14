/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.SpinGermKernel
public import TDCSG.Continuation.ThermalCover

/-!
# Marked samples, imaginary time and arithmetic continuation

The same finite observation yields a power series in imaginary time and the exact
obstruction to continuation of every translated Dirichlet series.
-/

@[expose] public section

open Filter Topology Finset ZMod Complex
open scoped Real ComplexConjugate

namespace TDCSG.Continuation.SpinGerm

open ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {ε : ℝ}

open PeriodicSeries

variable {a : ZMod N → ℂ} {χ : DirichletCharacter ℂ N} {u : ℝ}

/-- Coefficients of the thermal kernel extracted from the marked reading. -/
def dual (a : ZMod N → ℂ) (k : ZMod N) : ℂ := residue a (-k)

/-- The loop residues of the dual table recover the detector weights, including the scale. -/
theorem dual_residue (a : ZMod N → ℂ) (j : ZMod N) :
    residue (dual a) j = a j / N := by
  unfold dual
  rw [residue, invDFT_apply', dft_comp_neg]
  simp [residue, div_eq_inv_mul]

/-- Gauss factors at opposite signs multiply to the inverse modulus. -/
theorem character_residue (hχ : χ.IsPrimitive) (j : ZMod N) :
    residue χ (-1) * residue (χ⁻¹ : DirichletCharacter ℂ N) j = χ j / N := by
  have h : dual χ = residue χ (-1) • (χ⁻¹ : DirichletCharacter ℂ N).toFun :=
    funext (reversed_residue hχ)
  rw [← dual_residue χ j, h]
  unfold residue
  rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- One measured integer sample gives the residue of the corresponding translation. -/
theorem sample_residue (ha : residue a 0 = 0) (hε : ε ≠ 0) (n : ℤ) :
    residue (dual a) (-n) = readout a ε n / (ε * (-1 : ℂ) ^ n * N) := by
  rw [dual_residue, readout_int ha]
  have hc : (ε : ℂ) * (-1 : ℂ) ^ n ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hε) (zpow_ne_zero _ (by norm_num))
  rw [mul_div_mul_left _ _ hc]

/-- The thermal and Dirichlet residue limits read the same marked sample. -/
theorem sample_limits (ha : residue a 0 = 0) (hε : ε ≠ 0) (n : ℤ) :
    Tendsto (fun v ↦ v * kernel (dual a) (stdAddChar (-(n : ZMod N)) * exp (-v)))
      (𝓝[≠] 0) (𝓝 (readout a ε n / (ε * (-1 : ℂ) ^ n * N))) ∧
    Tendsto (fun s ↦ (s - 1) * extension N (fun m ↦ twist (dual a) (-n) m) s)
      (𝓝[≠] 1) (𝓝 (readout a ε n / (ε * (-1 : ℂ) ^ n * N))) := by
  rw [← sample_residue ha hε]
  exact (loop_residues (dual a) (-n) (x := 1 / 2) (by norm_num) (by norm_num)).2

/-- An integer sample at zero amplitude would give no test. At nonzero amplitude its
vanishing decides whether this translated series can continue through one. -/
theorem sample_path (ha : residue a 0 = 0) (hε : ε ≠ 0) (n : ℤ)
    {x y : ℂ} (γ : Path x y) (hx : 1 < x.re) :
    (series 0 (fun m ↦ twist (dual a) (-n) m) : Germ (𝓝 x) ℂ) ∈ AnalyticPath.domain γ ↔
      readout a ε n = 0 ∨ ∀ v, γ v ≠ 1 := by
  have hp : Function.Periodic (fun m : ℕ ↦ twist (dual a) (-n) m) N := fun m ↦ by simp
  have hd : (ε : ℂ) * (-1 : ℂ) ^ n * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hε) (zpow_ne_zero _ (by norm_num))) (NeZero.ne _)
  rw [mem_domain_iff (NeZero.pos N) hp hx, mean_twist, sample_residue ha hε,
    div_eq_zero_iff, or_iff_left hd]

/-- Entire continuation of the ordinary Dirichlet series, unique already from its initial
half-plane. Apply to either the detector or the dual table when its mean vanishes. -/
theorem continuation_unique (ha : residue a 0 = 0) :
    ∃! F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ ↦ a (↑(n + 1 : ℕ)) / ((n : ℂ) + 1) ^ s) (F s) := by
  have hp : Function.Periodic (fun n : ℕ ↦ a n) N := fun n ↦ by simp
  have hm : mean N (fun n ↦ a n) = 0 := by
    rw [← mean_twist] at ha
    simpa [twist] using ha
  have he : AnalyticOnNhd ℂ (extension N (fun n ↦ a n)) Set.univ :=
    fun _ _ ↦ analyticAt_extension (NeZero.pos N) hp (.inl hm)
  refine ⟨_, ⟨he, fun _ ↦ hasSum_extension (NeZero.pos N) hp⟩, ?_⟩
  rintro F ⟨hf, hs⟩
  refine hf.eq_of_eventuallyEq he (z₀ := 2) ?_
  have h : 1 < (2 : ℂ).re := by norm_num
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem h] with z hz
  exact (hs z hz).unique (hasSum_extension (NeZero.pos N) hp hz)

/-- Specialization of complex time to a positive decay parameter. -/
theorem phase_imaginary (N : ℕ) (u : ℝ) :
    phase N (-I * u) = exp (-2 * π * u / N) := by
  rw [phase]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- Imaginary time on the lower ray reaches the open disk. -/
theorem phase_lt_one (N : ℕ) [NeZero N] (hu : 0 < u) :
    ‖phase N (-I * u)‖ < 1 := by
  rw [phase_imaginary, norm_exp, Real.exp_lt_one_iff, ← ofReal_natCast, div_ofReal_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, neg_re, re_ofNat, mul_zero,
    sub_zero]
  apply div_neg_of_neg_of_pos _ (Nat.cast_pos.mpr (NeZero.pos N))
  rw [neg_mul, neg_mul]
  exact neg_neg_of_pos (by positivity)

/-- The exponential factor in the spin formula cancels exactly against the hyperbolic sine. -/
theorem imaginary_factor (N : ℕ) [NeZero N] (u : ℝ) :
    exp (π * I * (-I * u)) * (1 - phase N (-I * u) ^ N) = 2 * sinh (π * u) := by
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have he : π * I * (-I * u) = (π : ℂ) * u := by
    rw [← mul_assoc, mul_assoc (π : ℂ), mul_neg, I_mul_I, neg_neg, mul_one]
  rw [he, phase_imaginary, ← exp_nat_mul, mul_div_cancel₀ _ hn, mul_sub, mul_one,
    ← exp_add, show (π : ℂ) * u + -2 * π * u = -(π * u) by ring, sinh]
  ring

/-- The measurement divided by the specified scale is the inverse-character kernel. -/
theorem imaginary_kernel (hN : 1 < N) (hχ : χ.IsPrimitive) (hε : ε ≠ 0) (hu : 0 < u) :
    readout χ ε (-I * u) / (2 * ε * sinh (π * u) * residue χ (-1)) =
      kernel (χ⁻¹ : DirichletCharacter ℂ N) (exp (-2 * π * u / N)) := by
  have hx := phase_lt_one N hu
  have hh : 1 - phase N (-I * u) ^ N ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have ht := pow_lt_one₀ (norm_nonneg _) hx (NeZero.ne N)
    rw [← norm_pow, ← h, norm_one] at ht
    exact lt_irrefl _ ht
  have he : (2 : ℂ) * ε * sinh (π * u) = ε * exp (π * I * (-I * u)) *
      (1 - phase N (-I * u) ^ N) := by
    rw [mul_assoc (ε : ℂ), imaginary_factor]
    ring
  rw [← phase_imaginary, character_kernel hN hχ ε hx, he]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (ofReal_ne_zero.mpr hε) (exp_ne_zero _)) hh) (scale_ne_zero hχ))

/-- The same inverse table supplies this convergent power series and the unique entire
Dirichlet continuation. No functional equation enters either construction. -/
theorem imaginary_series (hN : 1 < N) (hχ : χ.IsPrimitive) (hε : ε ≠ 0) (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ χ⁻¹ (↑(n + 1 : ℕ)) * exp (-2 * π * u / N) ^ (n + 1))
      (readout χ ε (-I * u) / (2 * ε * sinh (π * u) * residue χ (-1))) ∧
    ∃! F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ ↦ χ⁻¹ (↑(n + 1 : ℕ)) / ((n : ℂ) + 1) ^ s) (F s) := by
  rw [imaginary_kernel hN hχ hε hu, ← phase_imaginary]
  exact ⟨hasSum_kernel _ (phase_lt_one N hu), continuation_unique (centered hN hχ.inv)⟩

end

end TDCSG.Continuation.SpinGerm
