/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MidpointLensAffine
public import TDCSG.Walls.PenroseWindowCost
import all TDCSG.Physics.Cloud

/-!
# Attainment of the fivefold cyclotomic window price

Small nonzero translations have one word on each lens by the midpoint
construction. Golden subdivision keeps every intermediate point on the segment
in the same closed disk, and reduces arbitrary translations to small ones.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Family TDCSG.Five
open scoped goldenRatio

namespace TDCSG.Walls.FiniteCut

open TDCSG.Five.Cyc

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)
local notation "E" => embed pointE
local notation "τ" => (φ - 1 : ℝ)

private theorem exists_word_on_small_translationLens {c d : ℂ} {ρ : ℝ}
    (hc : T c = R) (hρ : 0 < ρ) (hd : d ∈ O) (hsmall : ‖2 * E * d‖ < 1 / 5) :
    ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * d) ∧
      ∀ z, dist z c ≤ ρ → dist (z + 2 * E * d) c ≤ ρ → WordValid 5 (R + ρ) w z z := by
  by_cases hzero : 2 * E * d = 0
  · exact ⟨[], fun z ↦ by simp [globalWord, hzero], fun _ _ _ ↦ trivial⟩
  obtain ⟨s, -, hwords⟩ :=
    cyclotomic_lens_zero (r := R + 1) (ρ := 0) (by linarith)
  obtain ⟨w, hw, -⟩ := hwords d hd
  obtain ⟨u, hu, hv⟩ := exists_word_on_midpointLens
    (g := fun z ↦ z + 2 * E * d) ⟨w, funext hw⟩
    (by simpa using hzero) hc hc
    (by rwa [dist_eq_norm, add_sub_cancel_left]) hρ
  exact ⟨u, congrFun hu, hv⟩

/-- Every cyclotomic translation has one word on its entire lens at the critical
seed's threshold plus the radius of the physical disk. -/
theorem exists_word_on_criticalTranslationLens {c d : ℂ} {ρ : ℝ}
    (hc : T c = R) (hρ : 0 < ρ) (hd : d ∈ O) :
    ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * d) ∧
      ∀ z, dist z c ≤ ρ → dist (z + 2 * E * d) c ≤ ρ → WordValid 5 (R + ρ) w z z := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one tau_bounds.1.le tau_bounds.2
  obtain ⟨k, hk⟩ := ((ht.mul_const ‖2 * E * d‖).eventually_lt_const
    (show 0 * ‖2 * E * d‖ < 1 / 5 by norm_num)).exists
  change τ ^ k * ‖2 * E * d‖ < 1 / 5 at hk
  induction k generalizing d with
  | zero =>
    rw [pow_zero, one_mul] at hk
    exact exists_word_on_small_translationLens hc hρ hd hk
  | succ k ih =>
    let a := (τ : ℂ) * d
    let b := d - a
    have ha : a ∈ O := mul_mem tau_mem hd
    have hb : b ∈ O := sub_mem hd ha
    have he : 2 * E * a = τ • (2 * E * d) := by rw [Complex.real_smul]; unfold a; ring
    have he' : 2 * E * b = (1 - τ) • (2 * E * d) := by
      unfold b
      rw [mul_sub, he]
      module
    have hka : τ ^ k * ‖2 * E * a‖ < 1 / 5 := by
      rwa [he, norm_smul, Real.norm_of_nonneg tau_bounds.1.le, ← mul_assoc, ← pow_succ]
    have hkb : τ ^ k * ‖2 * E * b‖ < 1 / 5 := by
      apply lt_of_le_of_lt _ hka
      rw [he, he', norm_smul, norm_smul, Real.norm_of_nonneg tau_bounds.1.le,
        Real.norm_of_nonneg (sub_nonneg.mpr tau_bounds.2.le)]
      have hτ : 1 - τ ≤ τ := by
        rw [← tau_sq, sq]
        exact mul_le_of_le_one_left tau_bounds.1.le tau_bounds.2.le
      have := tau_bounds.1
      gcongr
    obtain ⟨u, hu, hu'⟩ := ih ha hka
    obtain ⟨v, hv, hv'⟩ := ih hb hkb
    have hadd : 2 * E * a + 2 * E * b = 2 * E * d := by unfold b; ring
    refine ⟨u ++ v, fun z ↦ by rw [globalWord_append, hv, hu, add_assoc, hadd], ?_⟩
    intro z hz hz'
    have hm : dist (z + 2 * E * a) c ≤ ρ := by
      rw [he]
      have hmem := (convex_closedBall c ρ).add_smul_sub_mem (mem_closedBall.mpr hz)
        (mem_closedBall.mpr hz') ⟨tau_bounds.1.le, tau_bounds.2.le⟩
      rwa [add_sub_cancel_left, mem_closedBall] at hmem
    refine (wordValid_append_iff _ _ _).mpr ⟨hu' z hz hm, ?_⟩
    rw [hu]
    exact hv' (z + 2 * E * a) hm (by rwa [add_assoc, hadd])

/-- The cyclotomic window is realized at the exact price even if the seed's
threshold is the first radius. -/
theorem cyclotomicWindow_at_critical {c : ℂ} {B : ℝ} (hc : T c = R) (hB : 0 < B) (k : ℕ) :
    CyclotomicWindow (R + B * ‖chordScale k‖) B c (chordScale k) := by
  let ρ := B * ‖chordScale k‖
  have hρ : 0 < ρ := mul_pos hB (norm_pos_iff.mpr (chordScale_ne_zero k))
  intro d hd
  let a := (τ : ℂ) ^ k * d
  have ha : a ∈ O := mul_mem (pow_mem tau_mem k) hd
  have he : 2 * E * a = chordScale k * d := by unfold a chordScale; ring
  obtain ⟨w, hw, hv⟩ := exists_word_on_criticalTranslationLens hc hρ ha
  rw [he] at hw hv
  have fit (p : ℂ) (hp : ‖p‖ ≤ B) : dist (c + chordScale k * p) c ≤ ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _) |>.trans_eq (mul_comm ..)
  refine ⟨w, hw, fun p hp hp' ↦ hv _ (fit p hp) ?_⟩
  rw [add_assoc, ← mul_add]
  exact fit _ hp'

/-- The infimum of the fivefold cyclotomic window radii is a minimum for every
seed, at every deflation scale and every positive disk radius. -/
theorem isLeast_cyclotomicWindow_all (c : ℂ) (k : ℕ) {B : ℝ} (hB : 0 < B) :
    IsLeast {r | CyclotomicWindow r B c (chordScale k)} (T c + B * ‖chordScale k‖) := by
  have hn : (infiniteRadii 5).Nonempty :=
    ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩
  rcases ((isLeast_seedThreshold hn).2 (mem_range_self c)).eq_or_lt with hc | hc
  · refine ⟨?_, (isGLB_cyclotomicWindow c k hB).1⟩
    rw [← hc]
    exact cyclotomicWindow_at_critical hc.symm hB k
  · exact isLeast_cyclotomicWindow hc k hB

end TDCSG.Walls.FiniteCut
