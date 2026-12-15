/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Independence of angular translates of a sigmoid

An exclusive complex zero detects a coefficient in a real local identity.
The identity theorem applies to the entire functions obtained by multiplying
through by all denominators.
-/

@[expose] public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.Smoothing.SigmoidPoles

noncomputable section

variable {ι : Type*} {A B : ℝ}

/-- Complex denominator for the angular sigmoid. Angles are in radians. -/
def denom (A B θ : ℝ) (w : ℂ) : ℂ := 1 + exp (A - B * cos (w + θ))

/-- Real reciprocal of the angular denominator. -/
def weight (A B θ t : ℝ) : ℝ := 1 / (1 + Real.exp (A - B * Real.cos (t + θ)))

private theorem re_cos_of_zero (hB : B ≠ 0) {θ : ℝ} {w : ℂ} (hw : denom A B θ w = 0) :
    (cos (w + θ)).re = A / B := by
  have he : exp (A - B * cos (w + θ)) = -1 := eq_neg_of_add_eq_zero_right hw
  have hr := congrArg norm he
  rw [norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at hr
  simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at hr
  exact (eq_div_iff hB).mpr (by linarith)

/-- The imaginary part of the cosine at successive zeros forces
the real part of the sine to escape every bounded interval. -/
private theorem large_sine (A : ℝ) (hB : B ≠ 0) :
    ∃ u : ℕ → ℂ, (∀ n, 1 + exp (A - B * cos (u n)) = 0) ∧
      Tendsto (fun n ↦ (sin (u n)).re ^ 2) atTop atTop := by
  let v (n : ℕ) := ((n : ℝ) * 2 + 1) * π
  choose u hu using fun n ↦ cos_surjective (((A : ℂ) - v n * I) / B)
  refine ⟨u, fun n ↦ ?_, ?_⟩
  · rw [hu, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hB), sub_sub_cancel,
      show (v n : ℂ) * I = n * (2 * π * I) + π * I by unfold v; push_cast; ring,
      exp_add_pi_mul_I, exp_nat_mul_two_pi_mul_I, add_neg_cancel]
  have hv : Tendsto v atTop atTop := by
    apply Tendsto.atTop_mul_const Real.pi_pos
    exact tendsto_atTop_mono (fun n : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have hs := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hv).atTop_div_const
    (sq_pos_of_ne_zero hB)
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hs.eventually (eventually_ge_atTop (b + (A / B) ^ 2))] with n hn
  change b + (A / B) ^ 2 ≤ v n ^ 2 / B ^ 2 at hn
  have h := congrArg re (sin_sq_add_cos_sq (u n))
  simp only [sq, add_re, mul_re, one_re, hu, div_ofReal_re, div_ofReal_im, sub_re,
    sub_im, I_re, I_im, mul_zero, zero_mul, mul_I_im, ofReal_re, ofReal_im,
    sub_zero, zero_sub, neg_div, neg_mul_neg] at h
  rw [← div_pow] at hn
  nlinarith [sq_nonneg (sin (u n)).im]

private theorem avoid (hB : B ≠ 0) {θ φ : ℝ}
    (hne : exp (φ * I) ≠ exp (θ * I)) (hopp : A ≠ 0 ∨ exp (φ * I) ≠ -exp (θ * I))
    {u : ℕ → ℂ} (hu : ∀ n, 1 + exp (A - B * cos (u n)) = 0)
    (hlim : Tendsto (fun n ↦ (sin (u n)).re ^ 2) atTop atTop) :
    ∀ᶠ n in atTop, denom A B φ (u n - θ) ≠ 0 := by
  let δ := φ - θ
  have he : exp (φ * I) = exp (θ * I) *
      ((Real.cos δ : ℂ) + Real.sin δ * I) := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_add]
    congr 1
    unfold δ
    push_cast
    ring
  filter_upwards [hlim.eventually (eventually_gt_atTop
    (((A / B * Real.cos δ - A / B) / Real.sin δ) ^ 2))] with n hn
  intro hz
  have h := re_cos_of_zero hB hz
  have hr : (cos (u n)).re = A / B := by
    simpa using re_cos_of_zero hB (θ := 0) (w := u n) (A := A) (by simpa [denom] using hu n)
  rw [show u n - θ + φ = u n + (δ : ℂ) by simp [δ]; ring, cos_add, sub_re, mul_re, mul_re,
    cos_ofReal_re, cos_ofReal_im, sin_ofReal_re, sin_ofReal_im, hr] at h
  by_cases hs : Real.sin δ = 0
  · rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
    · exact hne (by simpa [hs, hc] using he)
    · have ha := hopp.resolve_right (by push Not; simpa [hs, hc] using he)
      rw [hc, hs] at h
      exact div_ne_zero ha hB (by linarith)
  have hx : (sin (u n)).re = (A / B * Real.cos δ - A / B) / Real.sin δ :=
    (eq_div_iff hs).mpr (by linarith)
  exact hn.ne' (congrArg (· ^ 2) hx)

/-- A translate has a zero missed by every other translate, provided
no phase coincides and the centered case has no opposite to this phase. -/
theorem exists_exclusive_zero (θ : ι → ℝ) (hB : B ≠ 0) (s : Finset ι) (i : ι)
    (hd : ∀ j ∈ s, j ≠ i → exp (θ j * I) ≠ exp (θ i * I))
    (ho : ∀ j ∈ s, j ≠ i → A ≠ 0 ∨ exp (θ j * I) ≠ -exp (θ i * I)) :
    ∃ w, denom A B (θ i) w = 0 ∧ ∀ j ∈ s, j ≠ i → denom A B (θ j) w ≠ 0 := by
  classical
  obtain ⟨u, hu, hlim⟩ := large_sine A hB
  have ha : ∀ᶠ n in atTop, ∀ j ∈ s.erase i, denom A B (θ j) (u n - θ i) ≠ 0 := by
    refine (eventually_all_finset _).2 fun j hj ↦ ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    exact avoid hB (hd j hmem hne) (ho j hmem hne) hu hlim
  obtain ⟨n, hn⟩ := ha.exists
  exact ⟨u n - θ i, by simpa [denom] using hu n,
    fun j hj hne ↦ hn j (Finset.mem_erase.mpr ⟨hne, hj⟩)⟩

private theorem entire (A B θ : ℝ) : AnalyticOnNhd ℂ (denom A B θ) univ := by
  intro w _
  unfold denom
  exact analyticAt_const.add ((analyticAt_const.sub (analyticAt_const.mul
    (analyticAt_cos.comp (analyticAt_id.add analyticAt_const)))).cexp)

private theorem continue_from_real {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hG : AnalyticOnNhd ℂ G univ) {x : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 x, F t = G t) (w : ℂ) :
    F w = G w := by
  have ht : Tendsto ofReal (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he ↦ hy (ofReal_injective he)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG isPreconnected_univ (mem_univ (x : ℂ))
    (ht.frequently ((h.filter_mono nhdsWithin_le_nhds).frequently)) (mem_univ w)

private theorem cleared [DecidableEq ι] (θ a : ι → ℝ) (s : Finset ι) {c x : ℝ}
    (h : ∀ᶠ t in 𝓝 x, ∑ i ∈ s, a i * weight A B (θ i) t = c) (w : ℂ) :
    ∑ i ∈ s, (a i : ℂ) * ∏ j ∈ s.erase i, denom A B (θ j) w =
      c * ∏ j ∈ s, denom A B (θ j) w := by
  have hp (S : Finset ι) : AnalyticOnNhd ℂ (fun z ↦ ∏ i ∈ S, denom A B (θ i) z) univ :=
    S.analyticOnNhd_fun_prod fun i _ ↦ entire _ _ _
  refine continue_from_real
    (s.analyticOnNhd_fun_sum fun i _ ↦ analyticOnNhd_const.mul (hp (s.erase i)))
    (analyticOnNhd_const.mul (hp s)) (x := x) ?_ w
  filter_upwards [h] with t ht
  rw [← ht, ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hd : (weight A B (θ i) t : ℂ) * denom A B (θ i) t = 1 := by
    have he : weight A B (θ i) t * (1 + Real.exp (A - B * Real.cos (t + θ i))) = 1 :=
      div_mul_cancel₀ _ (by positivity)
    simpa only [denom, ofReal_mul, ofReal_add, ofReal_sub, ofReal_cos, ofReal_exp,
      ofReal_one] using congrArg ofReal he
  rw [ofReal_mul, ← Finset.mul_prod_erase s (fun j ↦ denom A B (θ j) t) hi,
    ← mul_assoc, mul_assoc (a i : ℂ), hd, mul_one]

/-- In a local constant relation, a coefficient vanishes if its translate
is distinct and, when centered, unpaired. Other translates may coincide. -/
theorem coeff_eq_zero (θ a : ι → ℝ) (s : Finset ι) (hB : B ≠ 0) {c x : ℝ}
    (h : ∀ᶠ t in 𝓝 x, ∑ i ∈ s, a i * weight A B (θ i) t = c) {i : ι} (hi : i ∈ s)
    (hd : ∀ j ∈ s, j ≠ i → exp (θ j * I) ≠ exp (θ i * I))
    (ho : ∀ j ∈ s, j ≠ i → A ≠ 0 ∨ exp (θ j * I) ≠ -exp (θ i * I)) :
    a i = 0 := by
  classical
  obtain ⟨w, hw, hw'⟩ := exists_exclusive_zero θ hB s i hd ho
  have he := cleared θ a s h w
  rw [Finset.prod_eq_zero hi hw, mul_zero, Finset.sum_eq_single_of_mem i hi] at he
  · exact ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hw' j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1))
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, hi⟩) hw, mul_zero]

/-- Translated sigmoid weights are linearly independent modulo constants
on every real neighborhood under the stated phase test. -/
theorem independent [Fintype ι] (θ a : ι → ℝ) (hB : B ≠ 0)
    (hd : Function.Injective fun i ↦ exp (θ i * I))
    (ho : A ≠ 0 ∨ ∀ i j, exp (θ j * I) ≠ -exp (θ i * I)) {c x : ℝ}
    (h : ∀ᶠ t in 𝓝 x, ∑ i, a i * weight A B (θ i) t = c) :
    a = 0 := by
  funext i
  exact coeff_eq_zero θ a _ hB h (Finset.mem_univ i) (fun _ _ hj ↦ hd.ne hj)
    (fun j _ _ ↦ ho.imp_right fun h' ↦ h' i j)

/-- Opposite phases have complementary weights in the centered family. -/
theorem weight_add_opposite (B θ t : ℝ) :
    weight 0 B θ t + weight 0 B (θ + π) t = 1 := by
  simp only [weight, ← add_assoc, Real.cos_add_pi, mul_neg, zero_sub, neg_neg, Real.exp_neg]
  have hp := Real.exp_pos (B * Real.cos (t + θ))
  field_simp
  ring

end

end TDCSG.Smoothing.SigmoidPoles
