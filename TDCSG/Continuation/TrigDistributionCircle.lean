/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TrigDistributionMean
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Transfer from whole circles to arbitrary real frequencies

Take differences of a convergent subsequence of the fractional parts of the
frequency vectors. On the resulting sequence of large intervals, rescale to
one circle and compare with an integer-frequency sum. Convergence of the
original sublevel fractions makes this sequence sufficient.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace TDCSG.Continuation.TrigDistribution

open Polynomial

/-- Small-value estimate for a complex polynomial with at least two terms on a full circle. -/
def CircleEstimate (A : ℝ) : Prop :=
  ∀ p : ℂ[X], 2 ≤ p.support.card → ∀ u > (0 : ℝ), ∀ j : ℕ,
    let d := volume.real {t ∈ Ioc 0 (2 * Real.pi) | ‖p.eval (circleMap 0 1 t)‖ < u} /
      (2 * Real.pi)
    d ^ (p.support.card - 1) * ‖p.coeff j‖ ≤ A ^ (p.support.card - 1) * u

variable {n : ℕ}

/-- Simultaneous near-returns, with eventual separation of all the rounded frequencies. -/
theorem integer_approximation {w : Fin n → ℝ} (hw : Function.Injective w) :
    ∃ (q : ℕ → ℝ) (k : ℕ → Fin n → ℤ), Tendsto q atTop atTop ∧
      (∀ i, Tendsto (fun j ↦ (k j i : ℝ) - q j * w i) atTop (𝓝 0)) ∧
      ∀ᶠ j in atTop, Function.Injective (k j) := by
  let f (j : ℕ) (i : Fin n) := Int.fract (j * w i)
  have hf (j : ℕ) : f j ∈ Icc (fun _ ↦ 0) (fun _ ↦ 1) :=
    ⟨fun i ↦ Int.fract_nonneg _, fun i ↦ (Int.fract_lt_one _).le⟩
  obtain ⟨z, _, φ, hφ, h⟩ := isCompact_Icc.tendsto_subseq hf
  let ψ (j : ℕ) := φ j + j
  let q (j : ℕ) := (φ (ψ j) : ℝ) - φ j
  let k (j : ℕ) (i : Fin n) := ⌊φ (ψ j) * w i⌋ - ⌊φ j * w i⌋
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun j ↦ Nat.le_add_left j _) tendsto_id
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_natCast_atTop_atTop
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show j + φ j ≤ φ (ψ j) by rw [add_comm]; exact hφ.id_le (ψ j))
  have he (i : Fin n) : Tendsto (fun j ↦ (k j i : ℝ) - q j * w i) atTop (𝓝 0) := by
    have hi := tendsto_pi_nhds.mp h i
    have ht := hi.sub (hi.comp hψ)
    rw [sub_self] at ht
    refine ht.congr fun j ↦ ?_
    simp only [Function.comp_apply, f, Int.fract, k, q, Int.cast_sub]
    ring
  refine ⟨q, k, hq, he, ?_⟩
  have ht (i : Fin n) : Tendsto (fun j ↦ (k j i : ℝ) / q j) atTop (𝓝 (w i)) := by
    have h' := ((he i).div_atTop hq).add_const (w i)
    rw [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with j hj
    rw [sub_div, mul_div_cancel_left₀ _ hj.ne', sub_add_cancel]
  have hi : ∀ᶠ j in atTop, ∀ a b, a ≠ b → k j a ≠ k j b := by
    simp only [eventually_all]
    intro a b hab
    filter_upwards [((ht a).sub (ht b)).eventually_ne (sub_ne_zero.mpr (hw.ne hab))]
      with j hj hk
    exact hj (by rw [hk, sub_self])
  exact hi.mono fun j hj a b h' ↦ by_contradiction fun hab ↦ hj a b hab h'

/-- Removing a common integer frequency realizes the sum by an ordinary polynomial
without changing either the modulus or the number of terms. -/
theorem CircleEstimate.integer {A : ℝ} (h : CircleEstimate A)
    (hn : 0 < n) {a : Fin (n + 1) → ℂ} {k : Fin (n + 1) → ℤ} (hk : Function.Injective k)
    (ha : ∀ i, a i ≠ 0) {u : ℝ} (hu : 0 < u) (i : Fin (n + 1)) :
    (volume.real {t ∈ Ioc 0 (2 * Real.pi) |
      ‖poly a (fun j ↦ k j) t‖ < u} / (2 * Real.pi)) ^ n * ‖a i‖ ≤ A ^ n * u := by
  obtain ⟨b, hb⟩ := (finite_range k).bddBelow
  let m (j : Fin (n + 1)) := (k j - b).toNat
  have hm (j) : (m j : ℤ) = k j - b :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hb (mem_range_self j)))
  have hi : Function.Injective m := by
    intro j l he
    exact hk (sub_left_inj.mp (by rw [← hm, ← hm, he] : k j - b = k l - b))
  let p : ℂ[X] := ∑ j, C (a j) * X ^ m j
  have hc (j) : p.coeff (m j) = a j := by
    simp [p, hi.eq_iff]
  have hs : p.support = Finset.univ.image m := by
    ext l
    rw [mem_support_iff, Finset.mem_image]
    constructor
    · contrapose!
      intro hl
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hl j hj).symm
    · rintro ⟨j, _, rfl⟩
      rw [hc]
      exact ha j
  have hv (t : ℝ) : ‖p.eval (circleMap 0 1 t)‖ = ‖poly a (fun j ↦ k j) t‖ := by
    have he : p.eval (circleMap 0 1 t) = poly a (fun j ↦ k j) t * wave (-b) t := by
      simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, poly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← wave_add, circleMap_zero_pow, one_pow, circleMap_zero, Complex.ofReal_one,
        one_mul, wave]
      have he' : (m j : ℝ) = (k j : ℝ) + -(b : ℝ) := by
        rw [← sub_eq_add_neg]
        exact_mod_cast hm j
      rw [he', mul_comm _ t]
    rw [he, norm_mul, norm_wave, mul_one]
  have hp : 2 ≤ p.support.card := by
    rw [hs, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    omega
  simpa only [hv, hc, hs, Finset.card_image_of_injective _ hi, Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel] using h p hp u hu (m i)

private theorem rescale (f : ℝ → ℂ) (u : ℝ) {q : ℝ} (hq : 0 < q) :
    frac f u (Real.pi * q) =
      volume.real {t ∈ Ioc 0 (2 * Real.pi) | ‖f (q * t + -(Real.pi * q))‖ < u} /
        (2 * Real.pi) := by
  let L := Real.pi * q
  let E := Ioc (-L) L ∩ {t | ‖f t‖ < u}
  have hE : volume.real E = volume.real {t ∈ Icc (-L) L | ‖f t‖ < u} :=
    measureReal_congr (Ioc_ae_eq_Icc.inter EventuallyEqSet.rfl)
  have hs : {t ∈ Ioc 0 (2 * Real.pi) | ‖f (q * t + -L)‖ < u} =
      (fun t ↦ q * t) ⁻¹' ((fun t ↦ t + -L) ⁻¹' E) := by
    ext t
    simp only [mem_ofPred_eq, E, mem_preimage, mem_inter_iff, mem_Ioc]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨hl, hr⟩
      constructor <;> unfold L <;> nlinarith
    · rintro ⟨hl, hr⟩
      unfold L at hl hr
      exact ⟨pos_of_mul_pos_right (by linarith : 0 < q * t) hq.le,
        le_of_mul_le_mul_left (by linarith : q * t ≤ q * (2 * Real.pi)) hq⟩
  change volume.real {t ∈ Icc (-L) L | ‖f t‖ < u} / (2 * L) =
    volume.real {t ∈ Ioc 0 (2 * Real.pi) | ‖f (q * t + -L)‖ < u} / (2 * Real.pi)
  rw [← hE, hs, measureReal_def, measureReal_def, Real.volume_preimage_mul_left hq.ne',
    measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hq)]
  unfold L
  field_simp

private theorem wave_error (x y t : ℝ) :
    ‖wave x t - wave y t‖ ≤ |t| * |x - y| := by
  have h : wave x t - wave y t = (wave (x - y) t - 1) * wave y t := by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_wave, mul_one, wave, mul_comm _ Complex.I,
    ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private def error (a : Fin n → ℂ) (w : Fin n → ℝ) (q : ℝ) (k : Fin n → ℤ) :=
  ∑ i, ‖a i‖ * (2 * Real.pi * |(k i : ℝ) - q * w i|)

private theorem CircleEstimate.window {A : ℝ} (h : CircleEstimate A)
    (hn : 0 < n) {a : Fin (n + 1) → ℂ} (w : Fin (n + 1) → ℝ) (ha : ∀ i, a i ≠ 0)
    {q : ℝ} (hq : 0 < q) {k : Fin (n + 1) → ℤ} (hk : Function.Injective k)
    {u : ℝ} (hu : 0 < u) (i : Fin (n + 1)) :
    frac (poly a w) u (Real.pi * q) ^ n * ‖a i‖ ≤ A ^ n * (u + error a w q k) := by
  let b (j) := a j * wave (w j) (-(Real.pi * q))
  have hb (j) : ‖b j‖ = ‖a j‖ := by simp [b]
  have hb' (j) : b j ≠ 0 := mul_ne_zero (ha j) (Complex.exp_ne_zero _)
  have he : 0 ≤ error a w q k := by unfold error; positivity
  have hi := h.integer hn hk hb' (add_pos_of_pos_of_nonneg hu he) i
  rw [hb] at hi
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (frac_mem _ _ (by positivity : 0 < Real.pi * q)).1 ?_ n) (norm_nonneg _)) hi
  rw [rescale _ _ hq]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_ (measure_ne_top_of_subset
    (fun _ ht ↦ ht.1) measure_Ioc_lt_top.ne)) (by positivity)
  rintro t ⟨ht, hlt⟩
  refine ⟨ht, ?_⟩
  have heq : poly a w (q * t + -(Real.pi * q)) = poly b (fun j ↦ q * w j) t := by
    unfold poly
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wave_add_time, show wave (w j) (q * t) = wave (q * w j) t by
      unfold wave
      ring_nf]
    unfold b
    ring
  rw [heq] at hlt
  rw [add_comm u]
  refine lt_of_le_of_lt (norm_le_norm_sub_add _ (poly b (fun j ↦ q * w j) t))
    (add_lt_add_of_le_of_lt ?_ hlt)
  rw [poly, poly, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, norm_mul, hb]
  refine mul_le_mul_of_nonneg_left ((wave_error _ _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos ht.1]; exact ht.2) (abs_nonneg _)

/-- A full-period estimate for complex polynomials yields the real-frequency
distribution bound with the same absolute constant. -/
theorem CircleEstimate.distribution {A : ℝ} (h : CircleEstimate A) : Distribution A := by
  intro n hn a w hw ha u hu
  obtain ⟨d, hd, ht⟩ := exists_density hn ha hw hu
  obtain ⟨q, k, hq, he, hk⟩ := integer_approximation hw
  have hδ : Tendsto (fun j ↦ error a w (q j) (k j)) atTop (𝓝 0) := by
    have hs (i : Fin (n + 1)) : Tendsto
        (fun j ↦ ‖a i‖ * (2 * Real.pi * |(k j i : ℝ) - q j * w i|)) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using
        (((he i).abs.const_mul (2 * Real.pi)).const_mul ‖a i‖)
    simpa only [error, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hs i)
  have hL := ht.comp (hq.const_mul_atTop Real.pi_pos)
  refine ⟨d, hd, ht, fun i ↦ ?_⟩
  have ht' := (hδ.const_add u).const_mul (A ^ n)
  rw [add_zero] at ht'
  refine le_of_tendsto_of_tendsto ((hL.pow n).mul_const ‖a i‖) ht' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0), hk] with j hj hk'
  exact h.window hn w ha hj hk' hu i

end TDCSG.Continuation.TrigDistribution
