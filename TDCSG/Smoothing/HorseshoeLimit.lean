/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Horseshoe
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The narrow-width limit of the positive-entropy word

At a fixed point the first block moves the point by `o(h)`, even at its
own rim. This controls the change of exponent in the second block, including
when the original point lies on the second rim.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe

noncomputable section

variable {s d : ℝ}

private theorem phase_unit (hs : |s| = 1) : phase s = 1 := by
  apply phase_eq_one_iff.mpr
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

private theorem phase_two (hs : |s| = 1) : phase (s * 2) = 1 := by
  rw [mul_two, phase_add, phase_unit hs, one_mul]

private theorem residual_pos (s : ℝ) (hd : 0 < d) :
    Tendsto (fun h : ℝ ↦ (phase (s * (2 / (1 + Real.exp (d / h)))) - 1) / (h : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ ↦ d / h) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hd
  have hu : Tendsto (fun h : ℝ ↦ Real.exp (d / h) * h) (𝓝[>] 0) atTop := by
    refine (((Real.tendsto_exp_div_pow_atTop 1).comp ht).atTop_mul_const hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    simp only [Function.comp_apply, pow_one]
    field_simp
  have hv : Tendsto (fun h : ℝ ↦ 2 / (1 + Real.exp (d / h)) / h) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simp only [div_div, add_mul, one_mul]
    exact tendsto_const_nhds.div_atTop (hi.add_atTop hu)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hf := ((hv.const_mul s).const_mul (2 * π)).norm
  simp only [mul_zero, norm_zero] at hf
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hf
  filter_upwards with h
  simp only [← mul_div_assoc, phase, Circle.coe_exp]
  rw [norm_div, Complex.norm_real, norm_div, mul_comm _ Complex.I]
  exact div_le_div_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)

private theorem residual (hs : |s| = 1) (d : ℝ) :
    Tendsto (fun h : ℝ ↦ (phase (s * (2 / (1 + Real.exp (d / h)))) - 1) / (h : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · refine (residual_pos (-s) (neg_pos.mpr hd)).congr ?_
    intro h
    have he : s * (2 / (1 + Real.exp (d / h))) =
        s * 2 + -s * (2 / (1 + Real.exp (-d / h))) := by
      rw [neg_div, Real.exp_neg]
      have := Real.exp_pos (d / h)
      field_simp
      ring
    rw [he, phase_add, phase_two hs, one_mul]
  · simp [show (2 : ℝ) / (1 + 1) = 1 by norm_num, phase_unit hs]
  · exact residual_pos s hd

private theorem phase_limit (hs : |s| = 1) (d : ℝ) {e : ℝ → ℝ}
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ ↦ phase (s * (2 / (1 + Real.exp (d / h + e h)))))
      (𝓝[>] 0) (𝓝 1) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have ht : Tendsto (fun h : ℝ ↦ d / h) (𝓝[>] 0) atBot := by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hd
    have hv := Real.tendsto_exp_atBot.comp (ht.atBot_add he)
    have hw := (tendsto_const_nhds (x := (2 : ℝ))).div
      (hv.const_add 1) (by norm_num)
    simpa [Function.comp_def, phase_two hs] using
      (continuous_phase.tendsto _).comp (hw.const_mul s)
  · have hw := (tendsto_const_nhds (x := (2 : ℝ))).div
      (he.rexp.const_add 1) (by positivity)
    simpa [Function.comp_def, show (2 : ℝ) / (1 + 1) = 1 by norm_num, phase_unit hs] using
      (continuous_phase.tendsto _).comp (hw.const_mul s)
  · have ht : Tendsto (fun h : ℝ ↦ d / h) (𝓝[>] 0) atTop := by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop hd
    have hv := Real.tendsto_exp_atTop.comp (ht.atTop_add he)
    have hw := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hv)
    simpa [Function.comp_def] using (continuous_phase.tendsto _).comp (hw.const_mul s)

/-- At every fixed seed, including either rim, the first block moves it by `o(h)`. -/
theorem block_residual (hs : |s| = 1) (z : ℂ) :
    Tendsto (fun h : ℝ ↦ (twist 0 (fun r ↦ s * turns h r) z - z) / (h : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (residual hs (‖z‖ ^ 2 - 1)).mul_const z
  rw [zero_mul] at ht
  refine ht.congr fun h ↦ ?_
  simp only [twist, turns, zero_add, sub_zero]
  ring

private theorem exponent_shift (hs : |s| = 1) (z : ℂ) :
    Tendsto (fun h : ℝ ↦ (‖step s (turns h) z‖ ^ 2 - ‖1 - z‖ ^ 2) / h)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := ((Complex.continuous_re.tendsto _).comp (block_residual hs z)).const_mul (-2)
  simp only [Complex.zero_re, mul_zero] at ht
  refine ht.congr fun h ↦ ?_
  let w := twist 0 (fun r ↦ s * turns h r) z
  have he : ‖w‖ = ‖z‖ := by simp [w, twist]
  change -2 * ((w - z) / (h : ℂ)).re = (‖1 - w‖ ^ 2 - ‖1 - z‖ ^ 2) / h
  rw [Complex.div_ofReal_re, Complex.sub_re, ← mul_div_assoc]
  congr 1
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) he
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] at hsq ⊢
  linarith

/-- Narrowing the logistic transition gives the identity pointwise on the whole plane. -/
theorem tendsto_word {n : ℕ} (hn : n ≠ 0) (hs : |s| = 1) (z : ℂ) :
    Tendsto (fun h ↦ word s n h z) (𝓝[>] 0) (𝓝 z) := by
  have ht : Tendsto (fun h ↦ step s (turns h) z) (𝓝[>] 0) (𝓝 (1 - z)) := by
    have hp := phase_limit hs (‖z‖ ^ 2 - 1) (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [step, twist, turns] using (hp.mul_const z).const_sub 1
  have hu := phase_limit hs (‖1 - z‖ ^ 2 - 1) (exponent_shift hs z)
  have hv := (hu.mul ht).const_sub 1
  rw [one_mul, sub_sub_cancel] at hv
  refine hv.congr fun h ↦ ?_
  rw [word_eq_cycle hn, cycle, Function.comp_apply]
  have he : (‖1 - z‖ ^ 2 - 1) / h + (‖step s (turns h) z‖ ^ 2 - ‖1 - z‖ ^ 2) / h =
      (‖step s (turns h) z‖ ^ 2 - 1) / h := by ring
  rw [he]
  simp only [step, twist, turns, zero_add, sub_zero]

private theorem layer {h r : ℝ} {i : Bool} (hh : 0 < h) (hi : turns h r ∈ band i) :
    |r ^ 2 - 1| ≤ Real.log 7 * h := by
  have ht : 1 / 4 ≤ turns h r ∧ turns h r ≤ 7 / 4 := by
    cases i <;> norm_num [band, lower] at hi <;> constructor <;> linarith
  rw [turns, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at ht
  have hu : Real.exp ((r ^ 2 - 1) / h) ≤ 7 := by linarith
  have hl : Real.exp (-((r ^ 2 - 1) / h)) ≤ 7 := by
    rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [← div_le_iff₀ hh, ← abs_of_pos hh, ← abs_div, abs_le]
  exact ⟨neg_le.mp ((Real.le_log_iff_exp_le (by norm_num)).mpr hl),
    (Real.le_log_iff_exp_le (by norm_num)).mpr hu⟩

/-- Both squared radii of every surviving seed lie in the shrinking rim layer. -/
theorem localized {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ survivor s (turns h)) :
    |‖z‖ ^ 2 - 1| ≤ Real.log 7 * h ∧ |‖z - 1‖ ^ 2 - 1| ≤ Real.log 7 * h := by
  obtain ⟨⟨_, hi⟩, ht⟩ := mem_survivor.mp hz
  obtain ⟨_, hj⟩ := ht 0
  exact ⟨layer hh hj.2.2.1, layer hh hi⟩

/-- Pointwise convergence fails to be uniform even on the fixed real interval `[1,b]`.
For each width, the first block makes a half turn at some radius of this interval. -/
theorem large_displacement {n : ℕ} {h : ℝ} (hn : n ≠ 0) (hs : |s| = 1)
    (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    ∃ t ∈ Icc (1 : ℝ) b, 2 ≤ ‖word s n h t - t‖ := by
  have hf := spans_turns hh hsmall
  have h₁ : turns h 1 = 1 := by norm_num [turns]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (show 1 ≤ b by norm_num [b])
    hf.continuous.continuousOn
    (show 1 / 2 ∈ Icc (turns h b) (turns h 1) from
      ⟨hf.outer.trans (by norm_num), by rw [h₁]; norm_num⟩)
  have hp : phase (s * (1 / 2)) = -1 := by
    have he' : phase (1 / 2) = -1 := by
      rw [phase, Circle.coe_exp, show 2 * π * (1 / 2) = π by ring]
      exact Complex.exp_pi_mul_I
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl
    · rw [one_mul, he']
    · rw [neg_mul, one_mul, show -(1 / 2 : ℝ) = -1 + 1 / 2 by ring, phase_add,
        phase_eq_one_iff.mpr ⟨-1, by simp⟩, he', one_mul]
  refine ⟨t, ht, ?_⟩
  have ht' : 1 ≤ t := ht.1
  have hstep : step s (turns h) t = 1 + t := by
    simp only [step, twist, zero_add, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ t by linarith), he, hp, neg_one_mul, sub_neg_eq_add]
  have hw : ‖word s n h t - 1‖ = 1 + t := by
    rw [word_eq_cycle hn, cycle, Function.comp_apply, hstep]
    have hr : ‖1 + (t : ℂ)‖ = 1 + t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    simpa [step, twist] using hr
  have ht₁ : ‖(t : ℂ) - 1‖ = t - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hd := norm_sub_norm_le (word s n h t - 1) ((t : ℂ) - 1)
  rw [hw, ht₁, sub_sub_sub_cancel_right] at hd
  linarith

end

end TDCSG.Smoothing.Horseshoe
