/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.Basic
public import TDCSG.Walls.PlaneFoldAddress
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TDCSG.Family.FiveFrameReturn

/-!
# Encoding the plane in two disk sites

Use the same deflated Penrose vertex for the mean of two sites and place the
scaled physical residual in their difference. Both sites lie in the lens at
sufficient depth, and one word per signed edge moves both sites together.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Supercritical
open scoped goldenRatio

namespace TDCSG.Five.Label

open Cyc

local notation "E" => embed pointE
local notation "R" => criticalRadius 5

/-- Two sites with the deflated address as their mean and the scaled residual as their
half-difference. -/
noncomputable def planePair (n : ℕ) (σ : ℝ) (p u : ℂ) : ℂ × ℂ :=
  (starCloud n p + σ • u, starCloud n p - σ • u)

/-- The mean of the two sites. -/
noncomputable def planePairMean (z : ℂ × ℂ) : ℂ := (2 : ℝ)⁻¹ • (z.1 + z.2)

/-- Recover the residual from the signed difference of the two sites. -/
noncomputable def planePairResidual (σ : ℝ) (z : ℂ × ℂ) : ℂ := (2 * σ)⁻¹ • (z.1 - z.2)

@[simp] theorem planePairMean_planePair (n : ℕ) (σ : ℝ) (p u : ℂ) :
    planePairMean (planePair n σ p u) = starCloud n p := by
  simp only [planePairMean, planePair]
  rw [show starCloud n p + σ • u + (starCloud n p - σ • u) = (2 : ℝ) • starCloud n p by
    rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

@[simp] theorem planePairResidual_planePair (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (p u : ℂ) :
    planePairResidual σ (planePair n σ p u) = u := by
  simp only [planePairResidual, planePair]
  rw [show starCloud n p + σ • u - (starCloud n p - σ • u) = (2 * σ) • u by
    rw [mul_smul, two_smul]; abel, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem continuous_planePair (n : ℕ) (σ : ℝ) (p : ℂ) : Continuous (planePair n σ p) := by
  unfold planePair
  fun_prop

/-- With errors at most `ε` in each site, the recovered residual has error at most `ε / σ`. -/
theorem norm_planePairResidual_sub_le {σ ε : ℝ} (hσ : 0 < σ) {z w : ℂ × ℂ}
    (h₁ : ‖z.1 - w.1‖ ≤ ε) (h₂ : ‖z.2 - w.2‖ ≤ ε) :
    ‖planePairResidual σ z - planePairResidual σ w‖ ≤ ε / σ := by
  have h : 0 < (2 * σ)⁻¹ := by positivity
  rw [planePairResidual, planePairResidual, ← smul_sub, norm_smul, Real.norm_of_nonneg h.le,
    show z.1 - z.2 - (w.1 - w.2) = (z.1 - w.1) - (z.2 - w.2) by abel]
  calc
    _ ≤ (2 * σ)⁻¹ * (ε + ε) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h.le
    _ = ε / σ := by field_simp; ring

private theorem norm_planePair_offset_le {σ : ℝ} (hσ : 0 ≤ σ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖σ • u‖ ≤ σ := by
  rw [norm_smul, Real.norm_of_nonneg hσ]
  exact mul_le_of_le_one_right hσ hu

/-- A bound on the deflation scale and residual puts each site in the overlap of the two
closed disks. -/
theorem planePair_mem_lens {n k : ℕ} {σ r : ℝ} (hσ : 0 ≤ σ)
    (hscale : 3 * ‖chordScale n‖ + σ ≤ r - R) {p u : ℂ}
    (hp : p ∈ penroseSide k) (hu : ‖u‖ ≤ 1) :
    planePair n σ p u ∈ overlap r ×ˢ overlap r := by
  have hseed : dist (starCloud n p) (-E) ≤ 3 * ‖chordScale n‖ := by
    rw [dist_eq_norm, starCloud, add_sub_cancel_left, norm_mul, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (starInternal_mem hp).2 (norm_nonneg _)
  have hleft := mem_closedBall.mp Family.five_neg_pointE_mem_left
  have hright : dist (-E) rightCenter ≤ R := by
    rw [dist_eq_norm, rightCenter, ← neg_add', norm_neg, criticalRadius_five,
      ← norm_embed_pointE_add_one_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnear {z : ℂ} (hz : dist z (starCloud n p) ≤ σ) : z ∈ overlap r := by
    have he : dist z (-E) ≤ σ + 3 * ‖chordScale n‖ := (dist_triangle ..).trans (add_le_add hz hseed)
    exact ⟨mem_closedBall.mpr (by linarith [dist_triangle z (-E) leftCenter]),
      mem_closedBall.mpr (by linarith [dist_triangle z (-E) rightCenter])⟩
  refine ⟨hnear ?_, hnear ?_⟩
  · change dist (starCloud n p + σ • u) (starCloud n p) ≤ σ
    simpa only [dist_eq_norm, add_sub_cancel_left] using norm_planePair_offset_le hσ hu
  · change dist (starCloud n p - σ • u) (starCloud n p) ≤ σ
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact norm_planePair_offset_le hσ hu

/-- Pair encoding of a plane point using its nearest Penrose address and its physical residual. -/
noncomputable def planePairFold (k n : ℕ) (σ : ℝ) (x : ℂ) : ℂ × ℂ :=
  planePair n σ (planeAddress k x) (planeResidual k x)

/-- Taking the mean and decoding the residual gives the address and displacement of a point. -/
theorem planePairFold_injective (k n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    Function.Injective (planePairFold k n σ) := by
  intro x y he
  have hm : starCloud n (planeAddress k x) = starCloud n (planeAddress k y) := by
    simpa only [planePairFold, planePairMean_planePair] using congrArg planePairMean he
  have hr : planeResidual k x = planeResidual k y := by
    simpa only [planePairFold, planePairResidual_planePair _ hσ] using
      congrArg (planePairResidual σ) he
  have ha := starCloud_injOn n k (planeAddress_mem k x) (planeAddress_mem k y) hm
  simpa only [planeAddress_add_planeResidual] using congrArg₂ (· + ·) ha hr

/-- The plane encoding is Borel and has a Borel inverse on its image. -/
theorem measurableEmbedding_planePairFold (k n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    MeasurableEmbedding (planePairFold k n σ) := by
  have := (countable_penroseSide k).to_subtype
  have ha : Measurable (fun x ↦ starCloud n (planeAddress k x)) :=
    (measurable_of_countable fun p : penroseSide k ↦ starCloud n p).comp
      (Measurable.subtype_mk (h := planeAddress_mem k) (measurable_planeAddress k))
  have hu : Measurable (fun x ↦ σ • planeResidual k x) := (measurable_planeResidual k).const_smul σ
  exact ((ha.add hu).prodMk (ha.sub hu)).measurableEmbedding (planePairFold_injective k n hσ)

/-- The same geometric bound places every encoded plane point in the product of the two lenses. -/
theorem planePairFold_mem_lens (k : ℕ) {n : ℕ} {σ r : ℝ} (hσ : 0 ≤ σ)
    (hscale : 3 * ‖chordScale n‖ + σ ≤ r - R) (x : ℂ) :
    planePairFold k n σ x ∈ overlap r ×ˢ overlap r :=
  planePair_mem_lens hσ hscale (planeAddress_mem k x)
    ((norm_planeResidual_le k x).trans (by linarith [Real.goldenRatio_lt_two]))

/-- One word for a signed edge direction transports both sites of every pair at once,
preserving its physical residual. -/
theorem StarCloudWords.planePair_edge {n : ℕ} {s ρ σ : ℝ} (h : StarCloudWords s ρ n)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (d : ℂ) (hd : ∃ i, d = dir i ∨ d = -dir i) :
    ∃ w, ∀ (k : ℕ) (p : ℂ), p ∈ penroseSide k → ∀ u : ℂ, ‖u‖ ≤ 1 → ∀ r ≥ s,
      WordValid 5 r w (planePair n σ p u).1 (planePair n σ p u).1 ∧
      WordValid 5 r w (planePair n σ p u).2 (planePair n σ p u).2 ∧
      Prod.map (applyWord 5 r w) (applyWord 5 r w) (planePair n σ p u) =
        planePair n σ (p + d) u := by
  obtain ⟨w, hw⟩ := h.edge d hd
  refine ⟨w, fun k p hp u hu r hr ↦ ?_⟩
  have hb := (norm_planePair_offset_le hσ hu).trans hσρ
  obtain ⟨h₁, e₁⟩ := hw k p hp (σ • u) hb r hr
  obtain ⟨h₂, e₂⟩ := hw k p hp (-(σ • u)) (by simpa using hb) r hr
  exact ⟨h₁, by simpa only [planePair, sub_eq_add_neg] using h₂,
    Prod.ext e₁ (by simpa only [planePair, Prod.map_apply, sub_eq_add_neg] using e₂)⟩

/-- On every sufficiently small translate of a Penrose side, one word per signed edge
direction transports both sites of the actual plane encoding. -/
theorem StarCloudWords.planePairFold_edge {n k : ℕ} {s σ : ℝ} (h : StarCloudWords s σ n)
    (hσ : 0 ≤ σ) : ∃ δ > (0 : ℝ), ∀ d : ℂ, (∃ i, d = dir i ∨ d = -dir i) →
    ∃ w, ∀ (p : ℂ), p ∈ penroseSide k → p + d ∈ penroseSide k → ∀ u : ℂ, ‖u‖ < δ → ∀ r ≥ s,
      WordValid 5 r w (planePairFold k n σ (p + u)).1 (planePairFold k n σ (p + u)).1 ∧
      WordValid 5 r w (planePairFold k n σ (p + u)).2 (planePairFold k n σ (p + u)).2 ∧
      Prod.map (applyWord 5 r w) (applyWord 5 r w) (planePairFold k n σ (p + u)) =
        planePairFold k n σ (p + d + u) := by
  obtain ⟨δ, hδ, hnear⟩ := exists_planeAddress_radius k
  refine ⟨min δ 1, lt_min hδ (by norm_num), fun d hd ↦ ?_⟩
  obtain ⟨w, hw⟩ := h.planePair_edge hσ le_rfl d hd
  refine ⟨w, fun p hp hq u hu r hr ↦ ?_⟩
  have huδ := hu.trans_le (min_le_left δ 1)
  obtain ⟨hpA, hpR⟩ := hnear p hp u huδ
  obtain ⟨hqA, hqR⟩ := hnear (p + d) hq u huδ
  simpa only [planePairFold, hpA, hpR, hqA, hqR] using
    hw k p hp u (hu.le.trans (min_le_right δ 1)) r hr

/-- Above the critical radius, a common pair scale and a common smaller test radius work at
all sufficiently deep deflations. -/
theorem eventually_planePair {r : ℝ} (hr : R < r) :
    ∃ s < r, ∃ σ > 0, ∀ᶠ n : ℕ in atTop,
      StarCloudWords s σ n ∧ 3 * ‖chordScale n‖ + σ ≤ r - R := by
  obtain ⟨s, hs, ρ, hρ, hw⟩ := eventually_starCloudWords hr
  let σ := min ρ ((r - R) / 2)
  have hσ : 0 < σ := lt_min hρ (by linarith)
  have hb : 0 * (3 : ℝ) < (r - R) / 2 := by linarith
  have hdepth := (tendsto_chordScale.norm.mul_const (3 : ℝ)).eventually_lt_const
    (by simpa only [norm_zero] using hb)
  refine ⟨s, hs, σ, hσ, ?_⟩
  filter_upwards [hw, hdepth] with n hn hsmall
  refine ⟨?_, by linarith [min_le_right ρ ((r - R) / 2)]⟩
  intro d hd hlen
  obtain ⟨w, he, hv⟩ := hn d hd hlen
  exact ⟨w, he, fun a ha u hu ↦ hv a ha u (hu.trans (min_le_left _ _))⟩

/-- Radius `11 / 5` allows the sixteenth deflation and residual scale `1 / 100`. -/
theorem planePair_eleven_fifths : ∃ s < (11 : ℝ) / 5,
    StarCloudWords s (1 / 100) 16 ∧ 3 * ‖chordScale 16‖ + 1 / 100 ≤ 11 / 5 - R := by
  obtain ⟨s, hs, hw⟩ := starCloudWords_eleven_fifths.2.2
  have hτ : φ - 1 ≤ 5 / 8 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hR : R < 54 / 25 := by
    rw [criticalRadius_five]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hE : ‖E‖ ≤ 2 := by
    rw [show E = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
    have hb := norm_sub_le zeta (zeta ^ 2)
    rw [norm_pow, norm_zeta, one_pow] at hb
    norm_num at hb ⊢
    exact hb
  have hb : ‖chordScale 16‖ ≤ (5 / 8 : ℝ) ^ 16 * (2 * 2) := by
    rw [chordScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (sub_nonneg.mpr Real.one_lt_goldenRatio.le), norm_mul, Complex.norm_ofNat]
    gcongr
    exact sub_nonneg.mpr Real.one_lt_goldenRatio.le
  refine ⟨s, hs, hw, ?_⟩
  norm_num at hb
  linarith

end TDCSG.Five.Label

end
