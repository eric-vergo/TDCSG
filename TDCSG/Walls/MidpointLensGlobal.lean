/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MidpointLens
public import TDCSG.Continuation.RadiusPatch
import all TDCSG.Walls.MidpointLensAffine
import all TDCSG.Walls.StarCodeLens
import all TDCSG.Physics.SingleSeedPenrose

/-!
# Full affine lenses at the first fivefold radius

A small change in the translation part leaves the image of a mismatched lens
inside the target disk. The altered motion has small mismatch and the final
translation fits in the target disk. Exact alignment is the whole-ball case.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family
open TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)
local notation "E" => Cyc.embed pointE

private theorem approx_cyclotomic_translation (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ O, ‖2 * E * d - z‖ < ε := by
  have hne : 2 * E ≠ 0 := mul_ne_zero two_ne_zero embed_pointE_ne_zero
  have hn : 0 < ‖2 * E‖ := norm_pos_iff.mpr hne
  obtain ⟨_, ⟨a, -, rfl⟩, ha⟩ :=
    dense_weight_zero_proj.exists_dist_lt (z / (2 * E)) (div_pos hε hn)
  rw [dist_comm, dist_eq_norm] at ha
  refine ⟨proj a, ?_, ?_⟩
  · rw [proj_apply]
    exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (Five.dir_mem_adjoin i)
  · have h := mul_lt_mul_of_pos_left ha hn
    rwa [← norm_mul, mul_sub, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hn.ne'] at h

private theorem shorten_lens_mismatch {a : ℂ} (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d ∈ O, 0 < ‖a - 2 * E * d‖ ∧ ‖a - 2 * E * d‖ < 1 / 5 ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ‖z - a‖ ≤ ρ → ‖z - 2 * E * d‖ ≤ ρ := by
  have hn := norm_pos_iff.mpr ha
  let θ := min (1 / 2) (1 / (10 * ‖a‖))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθh : θ ≤ 1 / 2 := min_le_left ..
  let b := a - θ • a
  have hab : a - b = θ • a := by dsimp [b]; abel
  have hnorm : ‖a - b‖ = θ * ‖a‖ := by rw [hab, norm_smul, Real.norm_of_nonneg hθ.le]
  have hbpos : 0 < ‖a - b‖ := by rw [hnorm]; positivity
  have hbsmall : ‖a - b‖ < 1 / 5 := by
    have h := (le_div_iff₀ (show 0 < 10 * ‖a‖ by positivity)).mp (min_le_right .. :
      θ ≤ 1 / (10 * ‖a‖))
    rw [hnorm]
    linarith
  obtain ⟨γ, hγ, hmargin⟩ := exists_midpoint_margin (x := 0) (y := a) ha.symm hρ
  have hball (z : ℂ) (hz : ‖z‖ ≤ ρ) (hza : ‖z - a‖ ≤ ρ) :
      ‖z - b‖ + 2 * θ * γ ≤ ρ := by
    have hmid : ‖z - a / 2‖ + γ ≤ ρ := by
      simpa only [dist_zero_right, dist_eq_norm, zero_add] using
        hmargin z (by simpa using hz) (by rwa [dist_eq_norm])
    have he : z - b = (1 - 2 * θ) • (z - a) + (2 * θ) • (z - a / 2) := by
      simp only [b, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_one]
      ring
    have h₁ : 0 ≤ 1 - 2 * θ := by linarith
    have h₂ : 0 ≤ 2 * θ := by positivity
    rw [he]
    have h := norm_add_le ((1 - 2 * θ) • (z - a)) ((2 * θ) • (z - a / 2))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂] at h
    nlinarith [mul_le_mul_of_nonneg_left hza h₁, mul_le_mul_of_nonneg_left hmid h₂]
  let ε := min ‖a - b‖ (min (1 / 5 - ‖a - b‖) (2 * θ * γ))
  have hε : 0 < ε := lt_min hbpos (lt_min (sub_pos.mpr hbsmall) (by positivity))
  obtain ⟨d, hd, hbd⟩ := approx_cyclotomic_translation b hε
  have hdb : ‖b - 2 * E * d‖ < ε := by rwa [norm_sub_rev]
  refine ⟨d, hd, norm_pos_iff.mpr ?_, ?_, fun z hz hza ↦ ?_⟩
  · intro he
    rw [← sub_eq_zero.mp he] at hdb
    rw [norm_sub_rev] at hdb
    exact (lt_irrefl _) (hdb.trans_le (min_le_left ..))
  · have h := norm_sub_le_norm_sub_add_norm_sub a b (2 * E * d)
    linarith [hdb.trans_le ((min_le_right ..).trans (min_le_left ..))]
  · have h := norm_sub_le_norm_sub_add_norm_sub z b (2 * E * d)
    linarith [hball z hz hza, hdb.trans_le ((min_le_right ..).trans (min_le_right ..))]

/-- A represented affine motion between the two lenses of critical nominal seeds
has a uniform word at radius `R + ρ` exactly when the nominal centres are
mismatched or the motion is already active at the source at `R`. -/
theorem word_on_criticalLens_iff {ρ : ℝ} {x y : ℂ} {g : ℂ → ℂ}
    (hg : ∃ w, globalWord 5 w = g) (hx : T x = R) (hy : T y = R) (hρ : 0 < ρ) :
    (∃ w, globalWord 5 w = g ∧ ∀ z, dist z x ≤ ρ → dist (g z) y ≤ ρ →
      WordValid 5 (R + ρ) w z z) ↔ g x ≠ y ∨ Active 5 R g x := by
  obtain ⟨w, rfl⟩ := hg
  have hi := isometry_globalWord w
  constructor
  · rintro ⟨v, hv, hword⟩
    by_cases he : globalWord 5 w x = y
    · right
      refine ⟨v, hv, ?_⟩
      have h := (wordValid_ball_iff (r := R + ρ) hρ).mp (fun z hz ↦
        hword z (mem_ball.mp hz).le (by rw [← he, hi.dist_eq]; exact (mem_ball.mp hz).le))
      simpa only [add_sub_cancel_right] using h
    · exact .inl he
  · rintro (hne | ⟨v, hv, hword⟩)
    · let a := globalWord 5 w x - y
      obtain ⟨d, hd, hpos, hsmall, hfit⟩ := shorten_lens_mismatch (sub_ne_zero.mpr hne) hρ
      let b := 2 * E * d
      obtain ⟨v, hv, hvvalid⟩ := exists_word_on_criticalTranslationLens hy hρ hd
      have hinv (z : ℂ) : globalWord 5 (v.reverse.map inverseLetter) z = z - b := by
        have h := globalWord_reverse_inverse 5 v (z - b)
        rwa [hv, sub_add_cancel] at h
      let f (z : ℂ) := globalWord 5 w z - b
      have hf : ∃ u, globalWord 5 u = f := ⟨w ++ v.reverse.map inverseLetter, funext fun z ↦ by
        rw [globalWord_append, hinv]⟩
      have hfd : dist (f x) y = ‖a - b‖ := by
        rw [dist_eq_norm, show f x - y = a - b by dsimp [f, a]; abel]
      obtain ⟨u, hu, huvalid⟩ := exists_word_on_midpointLens hf
        (dist_pos.mp (hfd.symm ▸ hpos)) hx hy (hfd.symm ▸ hsmall) hρ
      have he (z : ℂ) : f z + b = globalWord 5 w z := sub_add_cancel ..
      refine ⟨u ++ v, funext fun z ↦ by rw [globalWord_append, hu, hv, he], fun z hzx hzy ↦ ?_⟩
      have hfz : dist (f z) y ≤ ρ := by
        rw [dist_eq_norm, show f z - y = (globalWord 5 w z - y) - b by dsimp [f]; abel]
        refine hfit _ (by rwa [← dist_eq_norm]) ?_
        rw [show globalWord 5 w z - y - a = globalWord 5 w z - globalWord 5 w x by
          dsimp [a]; abel, ← dist_eq_norm, hi.dist_eq]
        exact hzx
      refine (wordValid_append_iff _ _ _).mpr ⟨huvalid z hzx hfz, ?_⟩
      rw [hu]
      exact hvvalid _ hfz (by rwa [he])
    · refine ⟨v, hv, fun z hzx _ ↦ ?_⟩
      have h := wordValid_add (v := z - x) hword
      rw [add_sub_cancel, ← dist_eq_norm] at h
      exact h.mono (by linarith)

end TDCSG.Walls.FiniteCut
