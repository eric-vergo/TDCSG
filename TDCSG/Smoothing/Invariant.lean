/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.InvariantApprox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Common invariant measures of radial twists

For the hypotheses of forward orbit density, a locally finite Borel measure on the
normalized plane is preserved by both twists if and only if it is a nonnegative finite
multiple of area. In particular, there is no common invariant probability measure.
-/

@[expose] public section

open Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal

namespace TDCSG.Smoothing

variable {μ : Measure ℂ} {f g : ℝ → ℝ}

private theorem measurePreserving_add_of_rotations
    (h₀ : ∀ u : Circle, MeasurePreserving (rotation 0 u) μ μ)
    (h₁ : ∀ u : Circle, MeasurePreserving (rotation 1 u) μ μ) (w : ℂ) :
    MeasurePreserving (fun z ↦ w + z) μ μ := by
  have hconj {a b : ℂ} (ha : MeasurePreserving (fun z ↦ a + z) μ μ)
      (hab : ‖b‖ = ‖a‖) : MeasurePreserving (fun z ↦ b + z) μ μ := by
    obtain ⟨u, hu⟩ := exists_rotation_eq_of_norm_sub_eq (c := 0) (by simpa using hab)
    have hrot (z : ℂ) : rotation 0 u (a + rotation 0 u⁻¹ z) = b + z := by
      rw [show b = rotation 0 u a from hu.symm]
      simp [rotation, mul_add]
    rw [← show rotation 0 u ∘ (fun z ↦ a + z) ∘ rotation 0 u⁻¹ = _ from funext hrot]
    exact (h₀ u).comp (ha.comp (h₀ u⁻¹))
  have htwo : MeasurePreserving (fun z : ℂ ↦ 2 + z) μ μ := by
    have he (z : ℂ) : rotation 1 (-1) (rotation 0 (-1) z) = (2 : ℂ) + z := by
      simp only [rotation, Circle.coe_neg, Circle.coe_one, sub_zero, zero_add, neg_one_mul]
      ring
    rw [← show rotation 1 (-1) ∘ rotation 0 (-1) = _ from funext he]
    exact (h₁ (-1)).comp (h₀ (-1))
  have hsmall (x : ℝ) (hx : |x| ≤ 4) :
      MeasurePreserving (fun z : ℂ ↦ (x : ℂ) + z) μ μ := by
    have hnr : 0 ≤ 4 - (x / 2) ^ 2 := by
      obtain ⟨hl, hu⟩ := abs_le.mp hx
      nlinarith [mul_nonneg (show 0 ≤ 4 - x by linarith) (show 0 ≤ 4 + x by linarith)]
    let a : ℂ := ⟨x / 2, √(4 - (x / 2) ^ 2)⟩
    have hna : ‖a‖ = ‖(2 : ℂ)‖ := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change √((x / 2) * (x / 2) + √(4 - (x / 2) ^ 2) * √(4 - (x / 2) ^ 2)) = ‖(2 : ℂ)‖
      rw [Real.mul_self_sqrt hnr, ← sq]
      ring_nf
      norm_num
      convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1; norm_num
    have hnb : ‖star a‖ = ‖(2 : ℂ)‖ := (norm_star _).trans hna
    have hs : a + star a = (x : ℂ) := by
      apply Complex.ext <;> simp [a]
    rw [← show (fun z ↦ a + z) ∘ (fun z ↦ star a + z) = (fun z ↦ (x : ℂ) + z) from
      funext fun z ↦ by rw [Function.comp_apply, ← add_assoc, hs]]
    exact (hconj htwo hna).comp (hconj htwo hnb)
  have hall (x : ℝ) : MeasurePreserving (fun z : ℂ ↦ (x : ℂ) + z) μ μ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|x| + 1)
    have hn' : 0 < (n : ℝ) := by linarith [abs_nonneg x]
    have hxn : |x / n| ≤ 4 := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      linarith
    have he (z : ℂ) : (fun z : ℂ ↦ ((x / n : ℝ) : ℂ) + z)^[n] z = (x : ℂ) + z := by
      rw [add_left_iterate, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        mul_comm (n : ℝ), div_mul_cancel₀ _ hn'.ne']
    rw [← funext he]
    exact (hsmall (x / n) hxn).iterate n
  apply hconj (hall ‖w‖)
  simp

private theorem measurePreserving_volume_rotation_zero (u : Circle) :
    MeasurePreserving (rotation 0 u) volume volume := by
  let a₀ := Units.mk0 (u : ℂ) (norm_ne_zero_iff.mp (by simp))
  let L : ℂ ≃L[ℝ] ℂ := (a₀.mulLeftLinearEquiv ℝ ℂ).toContinuousLinearEquiv
  have he (z : ℂ) : L z = rotation 0 u z := by simp [L, a₀, rotation]
  have hnorm (z : ℂ) : ‖L z‖ = ‖z‖ := by simp [he, rotation]
  let ν := (volume : Measure ℂ).map L
  let : IsAddHaarMeasure ν := L.isAddHaarMeasure_map _
  let a := addHaarScalarFactor ν (volume : Measure ℂ)
  have hν : ν = a • (volume : Measure ℂ) := isAddLeftInvariant_eq_smul ν volume
  let B := closedBall (0 : ℂ) 1
  have hpre : L ⁻¹' B = B := by
    ext z
    simp [B, mem_closedBall, dist_eq_norm, hnorm]
  have heq : ν B = volume B := by
    rw [Measure.map_apply L.continuous.measurable isClosed_closedBall.measurableSet, hpre]
  have hmul : (a : ℝ≥0∞) * volume B = 1 * volume B := by
    simpa [hν] using heq
  have hB₀ : volume B ≠ 0 := (measure_closedBall_pos volume (0 : ℂ) zero_lt_one).ne'
  have hBtop : volume B ≠ ∞ := (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
  have ha : (a : ℝ≥0∞) = 1 := by
    have h := congrArg (· * (volume B)⁻¹) hmul
    simpa only [mul_assoc, ENNReal.mul_inv_cancel hB₀ hBtop, mul_one] using h
  have hmap : ν = volume := by
    rw [hν]
    change (a : ℝ≥0∞) • (volume : Measure ℂ) = volume
    rw [ha, one_smul]
  have hL : MeasurePreserving L volume volume := ⟨L.continuous.measurable, hmap⟩
  rw [← funext he]
  exact hL

/-- Constant rotations about any center preserve planar area. -/
theorem measurePreserving_volume_rotation (c : ℂ) (u : Circle) :
    MeasurePreserving (rotation c u) volume volume := by
  have he (z : ℂ) : c + rotation 0 u (-c + z) = rotation c u z := by
    simp [rotation, sub_eq_add_neg, add_comm]
  rw [← show (fun z ↦ c + z) ∘ rotation 0 u ∘ (fun z ↦ -c + z) = _ from funext he]
  exact (measurePreserving_add_left volume c).comp
    ((measurePreserving_volume_rotation_zero u).comp (measurePreserving_add_left volume (-c)))

/-- Planar area is invariant under every Borel measurable radial twist. -/
theorem measurePreserving_volume_twist (c : ℂ) (hf : Measurable f) :
    MeasurePreserving (twist c f) volume volume :=
  measurePreserving_twist_of_rotations hf (measurePreserving_volume_rotation c)

/-- Two radial twists with the forward orbit density hypotheses have exactly the finite
nonnegative multiples of planar area as common locally finite Borel invariant measures. -/
theorem measurePreserving_twists_iff [IsLocallyFiniteMeasure μ]
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) :
    (MeasurePreserving (twist 0 f) μ μ ∧ MeasurePreserving (twist 1 g) μ μ) ↔
      ∃ a : ℝ≥0, μ = a • volume := by
  constructor
  · rintro ⟨hμf, hμg⟩
    let : NullSingletonClass μ :=
      nullSingletonClass_of_measurePreserving_twists hcf hcg hif hig hf hg hμf hμg
    have h₀ := measurePreserving_rotation_of_ae_irrational hcf.measurable hμf
      (ae_irrational_turn (fun R ↦
        measure_sphere_eq_zero_of_measurePreserving_twist zero_ne_one R hig hμg) hif)
    have h₁ := measurePreserving_rotation_of_ae_irrational hcg.measurable hμg
      (ae_irrational_turn (fun R ↦
        measure_sphere_eq_zero_of_measurePreserving_twist one_ne_zero R hif hμf) hig)
    let : IsAddLeftInvariant μ := ⟨fun w ↦ (measurePreserving_add_of_rotations h₀ h₁ w).map_eq⟩
    exact ⟨_, isAddLeftInvariant_eq_smul μ volume⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(measurePreserving_volume_twist 0 hcf.measurable).smul_measure a,
      (measurePreserving_volume_twist 1 hcg.measurable).smul_measure a⟩

/-- The common invariant measure of a pair of such radial twists is zero if it has finite mass. -/
theorem eq_zero_of_measurePreserving_twists [IsFiniteMeasure μ]
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g)
    (hμf : MeasurePreserving (twist 0 f) μ μ) (hμg : MeasurePreserving (twist 1 g) μ μ) :
    μ = 0 := by
  obtain ⟨a, ha⟩ := (measurePreserving_twists_iff hcf hcg hif hig hf hg).mp ⟨hμf, hμg⟩
  have hinf : volume (univ : Set ℂ) = ∞ :=
    measure_univ_of_isAddLeftInvariant (volume : Measure ℂ)
  have he : a = 0 := by
    by_contra hn
    have ht : μ univ = ∞ := by
      rw [ha, coe_nnreal_smul_apply, hinf]
      exact ENNReal.mul_top (by exact_mod_cast hn)
    exact measure_ne_top μ univ ht
  simp [ha, he]

/-- No probability measure is preserved by both twists under the forward orbit density
hypotheses. -/
theorem not_measurePreserving_twists_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (hf : SmallTurns f) (hg : SmallTurns g) :
    ¬ (MeasurePreserving (twist 0 f) μ μ ∧ MeasurePreserving (twist 1 g) μ μ) := by
  rintro ⟨hμf, hμg⟩
  have h := congrArg (fun ν : Measure ℂ ↦ ν univ)
    (eq_zero_of_measurePreserving_twists hcf hcg hif hig hf hg hμf hμg)
  simp at h

end TDCSG.Smoothing
