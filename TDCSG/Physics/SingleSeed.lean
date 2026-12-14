/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.CloudGlobal
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Family.FrameSet
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord
import TDCSG.Family.SplitChordExamples

/-!
# The interior fivefold orbit of zero just above criticality

The identity-phase words on the critical chord carry the local cloud back to zero.
The same smaller radius works for all module displacements on a prescribed lens.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Family
open scoped goldenRatio

namespace TDCSG.Five

open Cyc

local notation "E" => embed pointE
local notation "R" => criticalRadius 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- Identity-phase endpoints from zero accumulate at the negative chord endpoint. -/
theorem neg_pointE_mem_closure_frameEndpoints_zero :
    -E ∈ closure (frameEndpoints 5 R 0 1) := by
  let u := (2 * φ - 2) • E
  have htotal : -E + (1 + (φ - 1)) • u = E := by
    unfold u
    rw [← mul_smul,
      show (1 + (φ - 1)) * (2 * φ - 2) = 2 by linear_combination 2 * Real.goldenRatio_sq,
      two_smul, neg_add_cancel_left]
  have hzero : (0 : ℂ) ∈ segment ℝ (-E) E :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have he : (0 : ℂ) ∈ frameEndpoints 5 R 0 1 := ⟨[], trivial, by simp [globalWord]⟩
  have hd := segment_subset_closure_frameEndpoints_of_split_chord
    (sub_pos.2 Real.one_lt_goldenRatio) (by simpa using Real.goldenRatio_irrational.sub_ratCast 1)
    five_chord_wordCovers.1 five_chord_wordCovers.2 (z := 0) (by rwa [htotal]) he
  rw [htotal] at hd
  exact closure_mono inter_subset_left (hd (left_mem_segment ℝ _ _))

private theorem exists_chord_translation {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℂ, ‖a - -E‖ < ε ∧ ∃ u, WordValid 5 R u 0 0 ∧
      ∀ z, globalWord 5 u z = z + a := by
  obtain ⟨a, ⟨u, hu, hg⟩, ha⟩ :=
    Metric.mem_closure_iff.mp neg_pointE_mem_closure_frameEndpoints_zero ε hε
  rw [dist_comm, dist_eq_norm] at ha
  exact ⟨a, ha, u, hu, fun z ↦ by simp [hg]⟩

private theorem inverse_translation {a : ℂ} {u : List Letter}
    (hu : ∀ z, globalWord 5 u z = z + a) (z : ℂ) :
    globalWord 5 (u.reverse.map inverseLetter) z = z - a := by
  have h := globalWord_reverse_inverse 5 u (z - a)
  rwa [hu, sub_add_cancel] at h

private theorem valid_chord_translation {a y : ℂ} {u : List Letter}
    (hu : WordValid 5 R u 0 0) (hg : ∀ z, globalWord 5 u z = z + a) :
    WordValid 5 (R + ‖y‖) u y y ∧
      WordValid 5 (R + ‖y‖) (u.reverse.map inverseLetter) (y + a) (y + a) := by
  have h := wordValid_add (v := y) hu
  rw [zero_add] at h
  exact ⟨h, by simpa only [hg] using wordValid_reverse_inverse h⟩

/-- One word per module displacement works on the entire lens about zero.
The test radius is common to all the words. -/
theorem cyclotomic_lens_zero {r ρ : ℝ} (hρ : ρ < r - R) :
    ∃ s < r, ∀ x ∈ O, ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * x) ∧
      ∀ y : ℂ, ‖y‖ ≤ ρ → ‖y + 2 * E * x‖ ≤ ρ → WordValid 5 s w y y := by
  obtain ⟨a, ha, u, hu, hg⟩ := exists_chord_translation (show 0 < r - R - ρ by linarith)
  obtain ⟨t, ht, hw⟩ := cyclotomic_lens (show ρ + ‖a - -E‖ < r - R by linarith)
  refine ⟨max (R + ρ) t, max_lt (by linarith) ht, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := hw x hx
  refine ⟨(u ++ v) ++ u.reverse.map inverseLetter, fun z ↦ ?_, fun y hy hy' ↦ ?_⟩
  · rw [globalWord_append, globalWord_append, hg, hv, inverse_translation hg]
    abel
  · have hy₀ : ‖y + (a - -E)‖ ≤ ρ + ‖a - -E‖ :=
      (norm_add_le _ _).trans (add_le_add_left hy _)
    have hy₁ : ‖y + (a - -E) + 2 * E * x‖ ≤ ρ + ‖a - -E‖ := by
      rw [add_right_comm]
      exact (norm_add_le _ _).trans (add_le_add_left hy' _)
    have h := hv' _ hy₀ hy₁
    rw [show -E + (y + (a - -E)) = y + a by abel] at h
    refine (wordValid_append_iff _ _ _).2 ⟨(wordValid_append_iff _ _ _).2 ⟨?_, ?_⟩, ?_⟩
    · exact (valid_chord_translation (y := y) hu hg).1.mono
        ((add_le_add_right hy _).trans (le_max_left ..))
    · rw [hg]
      exact h.mono (le_max_right ..)
    · rw [globalWord_append, hv, hg, add_right_comm]
      exact (valid_chord_translation hu hg).2.mono
        ((add_le_add_right hy' _).trans (le_max_left ..))

/-- Every affine word whose endpoint from zero lies in the prescribed ball has a strictly
valid representative at zero, with a uniform test radius for the entire ball. -/
theorem strict_word_of_near_zero {r ρ : ℝ} (hρ : ρ < r - R) :
    ∃ s < r, ∀ w : List Letter, ‖globalWord 5 w 0‖ ≤ ρ →
      ∃ v, WordValid 5 s v 0 0 ∧ ∀ z, globalWord 5 v z = globalWord 5 w z := by
  obtain ⟨t, ht, htr⟩ := exists_between (show R + ρ < r by linarith)
  obtain ⟨a, ha, u, hu, hg⟩ := exists_chord_translation
    (lt_min (show 0 < (t - R - ρ) / 2 by linarith) (sub_pos.mpr htr))
  obtain ⟨hat, har⟩ := lt_min_iff.mp ha
  refine ⟨max (R + ρ) (t + ‖a - -E‖), max_lt (by linarith) (by linarith), ?_⟩
  intro w hw
  let b := u.reverse.map inverseLetter ++ w ++ u
  have hb (z : ℂ) : globalWord 5 b z = globalWord 5 w (z - a) + a := by
    simp only [b, globalWord_append, inverse_translation hg, hg]
  obtain ⟨k, x, hx, hk⟩ := globalWord_form b
  obtain ⟨j, d, _, hj⟩ := globalWord_form w
  have hd (z : ℂ) : globalWord 5 w z - globalWord 5 w 0 = zeta ^ j * z := by
    rw [hj, hj]
    ring
  have hnorm : ‖globalWord 5 b (-E) - -E‖ < t - R := by
    rw [hb, show globalWord 5 w (-E - a) + a - -E =
      (globalWord 5 w (-E - a) - globalWord 5 w 0) + (globalWord 5 w 0 + (a - -E)) by abel,
      hd]
    have h₀ : ‖zeta ^ j * (-E - a)‖ = ‖a - -E‖ := by
      rw [norm_mul, norm_pow, norm_zeta, one_pow, one_mul, norm_sub_rev]
    have h₁ := norm_add_le (globalWord 5 w 0) (a - -E)
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨s, hs, v, hv, he⟩ := strict_word_of_near k hx (by rwa [← hk])
  have hv' : WordValid 5 (s + ‖a - -E‖) v a a := by
    simpa only [add_sub_cancel] using wordValid_add (v := a - -E) hv
  have hrepresent (z : ℂ) : globalWord 5 (u ++ v) z = globalWord 5 w z + a := by
    rw [globalWord_append, he, ← hk, hg, hb, add_sub_cancel_right]
  refine ⟨(u ++ v) ++ u.reverse.map inverseLetter, ?_, fun z ↦ ?_⟩
  · refine (wordValid_append_iff _ _ _).2 ⟨(wordValid_append_iff _ _ _).2 ⟨?_, ?_⟩, ?_⟩
    · exact hu.mono ((le_add_of_nonneg_right ((norm_nonneg _).trans hw)).trans (le_max_left ..))
    · rw [hg, zero_add]
      exact hv'.mono ((add_le_add_left hs.le _).trans (le_max_right ..))
    · rw [hrepresent]
      exact (valid_chord_translation hu hg).2.mono
        ((add_le_add_right hw _).trans (le_max_left ..))
  · rw [globalWord_append, hrepresent, inverse_translation hg, add_sub_cancel_right]

/-- The five affine classes bound the zero orbit at every radius. -/
theorem exists_affine_of_mem_orbit_zero {r : ℝ} {q : ℂ} (hq : q ∈ orbit 5 5 r r 0) :
    ∃ i : Fin 5, ∃ x ∈ O, q = zeta ^ (i : ℕ) - 1 + 2 * E * x := by
  rw [← image_reachableFrames_eq_orbit (by decide : 5 ≠ 0)] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  obtain ⟨w, _, hw, -⟩ := exists_word_of_reachableFrame hf
  obtain ⟨k, x, hx, he⟩ := globalWord_form w
  refine ⟨⟨k % 5, Nat.mod_lt _ (by decide)⟩, x, hx, ?_⟩
  simpa only [hw, zeta_pow_mod, zero_add, mul_one] using he 0

/-- In the open ball about zero with radius equal to the excess above criticality,
the orbit of zero consists exactly of its five affine classes. -/
theorem mem_orbit_zero_iff_cyclotomic {r : ℝ} {q : ℂ} (hq : ‖q‖ < r - R) :
    q ∈ orbit 5 5 r r 0 ↔
      ∃ i : Fin 5, ∃ x ∈ O, q = zeta ^ (i : ℕ) - 1 + 2 * E * x := by
  refine ⟨exists_affine_of_mem_orbit_zero, ?_⟩
  · rintro ⟨i, x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_globalWord_form i.val hx
    have h := hw 0
    rw [zero_add, mul_one] at h
    obtain ⟨s, hs, hv⟩ := strict_word_of_near_zero hq
    obtain ⟨v, hv, he⟩ := hv w (by rw [h])
    rw [← h, ← he, ← IntervalWalk.applyWord_eq_globalWord_of_valid (hv.mono hs.le)]
    exact applyWord_mem_orbit _ (mem_orbit_self ..)

end TDCSG.Five

end
