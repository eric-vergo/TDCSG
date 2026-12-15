/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Coefficient extraction and the small-value distribution

A distribution estimate concerns limiting proportions on expanding intervals.
The finite estimate is a separate hypothesis, stated for each point of the interval.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace TDCSG.Continuation.TrigDistribution

/-- Character of angular frequency `x`. -/
def wave (x t : ℝ) : ℂ := Complex.exp ((t * x : ℝ) * Complex.I)

/-- A finite exponential sum. -/
def poly {m : ℕ} (a : Fin m → ℂ) (w : Fin m → ℝ) (t : ℝ) : ℂ :=
  ∑ i, a i * wave (w i) t

/-- Normalized symmetric integral. -/
def mean (f : ℝ → ℂ) (L : ℝ) : ℂ := (∫ t in Icc (-L) L, f t) / (2 * L : ℝ)

/-- Proportion of the interval on which the norm is strictly below `u`. -/
def frac (f : ℝ → ℂ) (u L : ℝ) : ℝ :=
  volume.real {t ∈ Icc (-L) L | ‖f t‖ < u} / (2 * L)

/-- The distribution bound, in power form and applied to each coefficient. -/
def Distribution (A : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (a : Fin (n + 1) → ℂ) (w : Fin (n + 1) → ℝ),
    Function.Injective w → (∀ i, a i ≠ 0) → ∀ u > (0 : ℝ), ∃ d ∈ Icc (0 : ℝ) 1,
    Tendsto (frac (poly a w) u) atTop (𝓝 d) ∧ ∀ i, d ^ n * ‖a i‖ ≤ A ^ n * u

/-- Finite interval sublevel estimate for sums with at most `n + 1` terms. -/
def Estimate (A : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (a : Fin (n + 1) → ℂ) (w : Fin (n + 1) → ℝ),
    Function.Injective w → ∀ u > (0 : ℝ), ∀ L > (0 : ℝ), ∀ t ∈ Icc (-L) L,
    frac (poly a w) u L ^ n * ‖poly a w t‖ ≤ A ^ n * u

variable {m : ℕ} {a : Fin m → ℂ} {w : Fin m → ℝ} {x y t L : ℝ}

@[fun_prop]
theorem continuous_wave (x : ℝ) : Continuous (wave x) := by
  unfold wave
  fun_prop

@[fun_prop]
theorem continuous_poly (a : Fin m → ℂ) (w : Fin m → ℝ) : Continuous (poly a w) := by
  unfold poly
  fun_prop

@[simp]
theorem norm_wave (x t : ℝ) : ‖wave x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp]
theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

theorem wave_add (x y t : ℝ) : wave (x + y) t = wave x t * wave y t := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_add_time (x t s : ℝ) : wave x (t + s) = wave x t * wave x s := by
  simp only [wave, add_mul, Complex.ofReal_add, Complex.exp_add]

theorem volume_window (hL : 0 < L) : volume.real (Icc (-L) L) = 2 * L := by
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

theorem frac_mem (f : ℝ → ℂ) (u : ℝ) (hL : 0 < L) : frac f u L ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg measureReal_nonneg (by positivity), (div_le_one (by positivity)).2 ?_⟩
  rw [← volume_window hL]
  exact measureReal_mono (fun _ h ↦ h.1) measure_Icc_lt_top.ne

/-- The two-term example has full sublevel measure on every positive window. -/
theorem frac_pair (hL : 0 < L) : frac (poly ![1/4, 1] ![0, 1]) (3/2) L = 1 := by
  have h (t : ℝ) : ‖poly ![1/4, 1] ![0, 1] t‖ < 3/2 := by
    simp only [poly, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      wave_zero, mul_one, one_mul]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    norm_num [norm_div]
  unfold frac
  simp only [h, and_true, ofPred_mem_eq, volume_window hL, div_self (by positivity : 2 * L ≠ 0)]

/-- The constant one half already fails with two frequencies. -/
theorem not_distribution_half : ¬ Distribution (1/2) := by
  intro h
  obtain ⟨d, _, hd, hb⟩ := h 1 (by decide) ![1/4, 1] ![0, 1]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *)
    (by intro i; fin_cases i <;> norm_num) (3/2) (by norm_num)
  have h' : d = 1 := tendsto_nhds_unique hd (tendsto_const_nhds.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hL ↦ (frac_pair hL).symm))
  specialize hb 1
  norm_num [h'] at hb

theorem mean_const (c : ℂ) (hL : 0 < L) : mean (fun _ ↦ c) L = c := by
  rw [mean, setIntegral_const, volume_window hL, Complex.real_smul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity : 2 * L ≠ 0))

private theorem integral_wave_bound (hx : x ≠ 0) (hL : 0 < L) :
    ‖∫ t in Icc (-L) L, wave x t‖ ≤ 2 / ‖(x : ℂ) * Complex.I‖ := by
  have he (t : ℝ) : wave x t = Complex.exp (x * Complex.I * t) := by
    rw [wave, Complex.ofReal_mul]
    ring_nf
  have hne : (x : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  simp_rw [he]
  rw [integral_exp_mul_complex hne, norm_div, ← he, ← he]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by simp; norm_num)) (norm_nonneg _)

/-- Nonzero frequencies have zero mean. -/
theorem tendsto_mean_wave (hx : x ≠ 0) : Tendsto (mean (wave x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun L : ℝ ↦ (2 / ‖(x : ℂ) * Complex.I‖) / (2 * L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [mean, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L)]
  exact div_le_div_of_nonneg_right (integral_wave_bound hx hL) (by positivity)

theorem mean_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (L : ℝ) :
    mean (fun t ↦ ∑ i ∈ s, f i t) L = ∑ i ∈ s, mean (f i) L := by
  simp only [mean, integral_finsetSum s (fun i hi ↦ (hf i hi).integrableOn_Icc),
    Finset.sum_div]

theorem mean_const_mul (c : ℂ) (f : ℝ → ℂ) (L : ℝ) :
    mean (fun t ↦ c * f t) L = c * mean f L := by
  rw [mean, mean, integral_const_mul, mul_div_assoc]

/-- Demodulation and averaging recover any selected coefficient. -/
theorem coefficient (a : Fin m → ℂ) (hw : Function.Injective w) (i : Fin m) :
    Tendsto (mean fun t ↦ poly a w t * wave (-w i) t) atTop (𝓝 (a i)) := by
  have h (j : Fin m) : Tendsto (mean fun t ↦ a j * wave (w j + -w i) t) atTop
      (𝓝 (if j = i then a i else 0)) := by
    by_cases hj : j = i
    · subst j
      simp only [add_neg_cancel, wave_zero, mul_one, ite_true]
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono
        fun _ hL ↦ (mean_const _ hL).symm)
    · have hn : w j + -w i ≠ 0 := sub_ne_zero.mpr (hw.ne hj)
      simp only [ite_eq_right hj]
      simpa only [← mean_const_mul, mul_zero] using (tendsto_mean_wave hn).const_mul (a j)
  have he : mean (fun t ↦ poly a w t * wave (-w i) t) =
      fun L ↦ ∑ j, mean (fun t ↦ a j * wave (w j + -w i) t) L := by
    funext L
    rw [← mean_sum _ (f := fun j t ↦ a j * wave (w j + -w i) t) (by intros; fun_prop)]
    simp only [poly, Finset.sum_mul, wave_add, mul_assoc]
  rw [he]
  simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ h j)

theorem norm_mean_le {f : ℝ → ℂ} {c : ℝ} (hL : 0 < L)
    (h : ∀ t ∈ Icc (-L) L, ‖f t‖ ≤ c) : ‖mean f L‖ ≤ c := by
  rw [mean, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * L),
    div_le_iff₀ (by positivity), ← volume_window hL]
  exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top h

/-- A finite estimate at all points controls the demodulated mean on the same window. -/
theorem weighted_mean_le {f : ℝ → ℂ} {b c : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc (-L) L, b * ‖f t‖ ≤ c) (x : ℝ) :
    b * ‖mean (fun t ↦ f t * wave x t) L‖ ≤ c := by
  have he (z : ℂ) : ‖(b : ℂ) * z‖ = b * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
  rw [← he, ← mean_const_mul]
  apply norm_mean_le hL
  intro t ht
  rw [he, norm_mul, norm_wave, mul_one]
  exact h t ht

/-- The finite sublevel estimate implies the same bound for the upper density, even
when some coefficients vanish. -/
theorem Estimate.limsup_le {A : ℝ} (h : Estimate A) {n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℝ} (hw : Function.Injective w)
    {u : ℝ} (hu : 0 < u) (i : Fin (n + 1)) :
    limsup (frac (poly a w) u) atTop ^ n * ‖a i‖ ≤ A ^ n * u := by
  let F := frac (poly a w) u
  have h₁ : IsBoundedUnder (· ≤ ·) atTop F :=
    ⟨1, (eventually_gt_atTop (0 : ℝ)).mono fun _ hL ↦ (frac_mem _ _ hL).2⟩
  have h₀ : IsBoundedUnder (· ≥ ·) atTop F :=
    ⟨0, (eventually_gt_atTop (0 : ℝ)).mono fun _ hL ↦ (frac_mem _ _ hL).1⟩
  obtain ⟨ψ, hψ, htop⟩ := (MapClusterPt.limsup h₀.isCoboundedUnder_le h₁).exists_seq_tendsto
  refine le_of_tendsto ((hψ.pow n).mul ((coefficient a hw i).comp htop).norm) ?_
  filter_upwards [htop.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  exact weighted_mean_le hk (pow_nonneg (frac_mem _ _ hk).1 _)
    (h n hn a w hw u hu (ψ k) hk) _

end TDCSG.Continuation.TrigDistribution
