/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverSeries

/-!
# Site probabilities from interpolation of the signed cyclic shift

The positive-exponent Fourier modes of the array are prescribed. On nonconstant modes
the chosen frequencies lie strictly between minus pi and pi.
-/

@[expose] public section

open Filter Topology Finset ZMod Complex
open scoped Real ComplexConjugate

namespace TDCSG.Continuation.SpinGerm

open ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {ε : ℝ}

/-- Positive-exponent Fourier data with the constant background restored. -/
def mode (ε : ℝ) (t : ℂ) (k : ZMod N) : ℂ :=
  if k = 0 then 1 else ε * exp (π * I * t * (1 - 2 * k.val / N))

/-- Complex extension of the site law, with the negative sign in Fourier synthesis. -/
def site (ε : ℝ) (t : ℂ) (j : ZMod N) : ℂ := dft (mode ε t) j / N

/-- A marked reading, linear in the site values and in the chosen weights. -/
def readout (a : ZMod N → ℂ) (ε : ℝ) (t : ℂ) : ℂ := ∑ j, a j * site ε t j

/-- The time coordinate used for the thermal kernel. -/
def phase (N : ℕ) (t : ℂ) : ℂ := exp (-2 * π * I * t / N)

/-- The site law recovers every prescribed mode. -/
theorem fourier (ε : ℝ) (t : ℂ) (k : ZMod N) :
    ∑ j, stdAddChar (j * k) * site ε t j = mode ε t k := by
  have h := congrFun (dft.symm_apply_apply (mode ε t)) k
  rw [invDFT_apply] at h
  simp only [site, ← mul_div_assoc, ← sum_div]
  rw [div_eq_inv_mul]
  simpa only [smul_eq_mul] using h

/-- Normalization even at complex time. -/
theorem mass (N : ℕ) [NeZero N] (ε : ℝ) (t : ℂ) : ∑ j : ZMod N, site ε t j = 1 := by
  simpa [mode] using fourier ε t (0 : ZMod N)

/-- Conjugate pairing includes the self-paired mode of an even cycle. -/
theorem mode_neg (ε t : ℝ) (k : ZMod N) : mode ε t (-k) = conj (mode ε t k) := by
  by_cases h : k = 0
  · simp [h, mode]
  let : NeZero k := ⟨h⟩
  simp only [mode, neg_eq_zero, ite_eq_right h, map_mul, ← exp_conj, map_sub, map_div₀,
    map_one, map_ofNat, conj_ofReal, conj_I, map_natCast, val_neg_of_ne_zero,
    Nat.cast_sub k.val_lt.le]
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  congr 2
  field_simp
  ring

/-- The site weights are real along the real axis. -/
theorem site_real (ε t : ℝ) (j : ZMod N) : (site ε t j).im = 0 := by
  rw [← conj_eq_iff_im, site, dft_apply, map_div₀, map_natCast, map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro k
  rw [Equiv.neg_apply, smul_eq_mul, smul_eq_mul, map_mul, mode_neg, neg_mul,
    ← Complex.inv_eq_conj (norm_phase (-(k * j))), AddChar.map_neg_eq_inv]
  simp

/-- Each site is entire in time. -/
theorem site_entire (ε : ℝ) (j : ZMod N) : AnalyticOnNhd ℂ (fun t ↦ site ε t j) Set.univ := by
  intro t _
  unfold site
  simp only [dft_apply, smul_eq_mul]
  refine (univ.analyticAt_fun_sum fun k _ ↦ analyticAt_const.mul ?_).div
    analyticAt_const (NeZero.ne (N : ℂ))
  by_cases h : k = 0
  · simp [mode, h, analyticAt_const]
  simp only [mode, ite_eq_right h]
  exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp

/-- Every fixed linear reading of the array is entire. -/
theorem readout_entire (a : ZMod N → ℂ) (ε : ℝ) :
    AnalyticOnNhd ℂ (readout a ε) Set.univ :=
  fun t _ ↦ univ.analyticAt_fun_sum fun j _ ↦ analyticAt_const.mul (site_entire ε j t trivial)

omit [NeZero N] in
/-- The nonconstant modes are powers of one time coordinate, in their chosen order. -/
theorem mode_eq (ε : ℝ) (t : ℂ) {k : ZMod N} (hk : k ≠ 0) :
    mode ε t k = ε * exp (π * I * t) * phase N t ^ k.val := by
  rw [mode, ite_eq_right hk, phase, ← exp_nat_mul, mul_assoc (ε : ℂ), ← exp_add]
  congr 2
  ring

/-- At integer turns the phase is the clockwise character. -/
theorem phase_int (N : ℕ) [NeZero N] (n : ℤ) :
    phase N n = stdAddChar (-(n : ZMod N)) := by
  rw [phase, ← Int.cast_neg, stdAddChar_apply, toCircle_intCast, Int.cast_neg]
  congr 1
  ring

/-- The signed shift samples, including the background and every negative turn. -/
theorem site_int (ε : ℝ) (n : ℤ) (j : ZMod N) :
    site ε n j = (N : ℂ)⁻¹ + ε * (-1 : ℂ) ^ n *
      ((if j = -(n : ZMod N) then 1 else 0) - (N : ℂ)⁻¹) := by
  let c := (ε : ℂ) * (-1 : ℂ) ^ n
  have h (k : ZMod N) : stdAddChar (-(k * j)) * mode ε n k =
      (if k = 0 then 1 - c else 0) + c * stdAddChar ((-(n : ZMod N) - j) * k) := by
    by_cases hk : k = 0
    · simp [hk, mode]
    rw [ite_eq_right hk, zero_add, mode_eq ε _ hk, phase_int, phase_pow, natCast_zmod_val,
      mul_comm ((π : ℂ) * I), exp_int_mul, exp_pi_mul_I, sub_mul, sub_eq_add_neg,
      AddChar.map_add_eq_mul, mul_comm j, mul_comm k (-(n : ZMod N))]
    unfold c
    ring
  have hs : ∑ k, stdAddChar ((-(n : ZMod N) - j) * k) =
      if j = -(n : ZMod N) then (N : ℂ) else 0 := by
    split_ifs with hj
    · simp [hj]
    exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm hj)))
  simp only [site, dft_apply, smul_eq_mul, h, sum_add_distrib, ← mul_sum, hs]
  simp only [sum_ite_eq', mem_univ, ite_true, c]
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  split <;> field_simp <;> ring

/-- Uniform error from the background in the unnormalized array. -/
theorem norm_deviation (ε t : ℝ) (j : ZMod N) :
    ‖dft (mode ε t) j - 1‖ ≤ (N - 1 : ℝ) * |ε| := by
  let f (k : ZMod N) := stdAddChar (-(k * j)) * mode ε t k
  have he : dft (mode ε t) j - 1 = ∑ k ∈ univ.erase 0, f k := by
    rw [sum_erase_eq_sub (mem_univ _)]
    simp [f, dft_apply, mode]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have h (k : ZMod N) (hk : k ∈ univ.erase (0 : ZMod N)) : ‖f k‖ = |ε| := by
    unfold f
    rw [norm_mul, norm_phase, one_mul, mode_eq ε _ (mem_erase.mp hk).1]
    simp [norm_exp, phase]
  rw [sum_congr rfl h, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one]

/-- A positive probability at each site for all real times, with the sharp threshold. -/
theorem positive_iff (N : ℕ) [NeZero N] (ε : ℝ) :
    (∀ (t : ℝ) (j : ZMod N), 0 < (site ε t j).re) ↔ (N - 1 : ℝ) * |ε| < 1 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  constructor
  · intro h
    have hs (n : ℤ) := site_int ε n (-(n : ZMod N))
    simp only [ite_true] at hs
    rcases le_total 0 ε with hp | hp
    · have ht := h 1 (-1)
      have he := hs 1
      norm_num at he ht
      rw [he] at ht
      rw [abs_of_nonneg hp]
      have ht' : (0 : ℝ) < (N : ℝ)⁻¹ + ε * (-1) * (1 - (N : ℝ)⁻¹) := by
        simpa using ht
      field_simp at ht'
      linarith
    · have ht := h 0 0
      have he := hs 0
      norm_num at he ht
      rw [he] at ht
      rw [abs_of_nonpos hp]
      have ht' : (0 : ℝ) < (N : ℝ)⁻¹ + ε * (1 - (N : ℝ)⁻¹) := by
        simpa using ht
      field_simp at ht'
      linarith
  · intro h t j
    have ht := (abs_re_le_norm _).trans_lt ((norm_deviation ε t j).trans_lt h)
    rw [sub_re, one_re] at ht
    rw [site, ← Complex.ofReal_natCast, div_ofReal_re]
    exact div_pos (by linarith [(abs_lt.mp ht).1]) hn

end

end TDCSG.Continuation.SpinGerm
