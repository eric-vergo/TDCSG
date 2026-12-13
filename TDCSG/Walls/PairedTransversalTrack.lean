/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PairedChordTrack
public import TDCSG.Walls.PairedTransversal
import Mathlib.MeasureTheory.Function.Floor
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Walls.FiniteErrors

/-!
# Borel phases for the opposite critical chord tracks

The initial phases separate the residuals under independent orbit comparisons
at arbitrary indices. Independent disk words cannot exchange the two tracks
of any two encoded residuals.
-/

@[expose] public section

open Complex MeasureTheory Set TDCSG.CriticalRadius TDCSG.Family
open scoped goldenRatio

namespace TDCSG.Five.Label

open Cyc Suspension

local notation "R" => criticalRadius 5
local notation "E" => embed pointE

/-- The position on a given track index is Borel in the initial phase. -/
theorem measurable_pairTrack (i : ℕ) : Measurable (fun x : ℝ ↦ pairTrack x i) := by
  have hc : Continuous (fun t : ℝ ↦ sheet 2 (3 - 2 * φ + (4 - 2 * φ) * t)) := by
    unfold sheet Chord.point
    fun_prop
  exact hc.measurable.comp (measurable_id.add_const _).fract

/-- All indexed sites of either track can be reached from its phase origin at the critical
radius. -/
theorem pairTrack_mem_base_orbit (x : ℝ) (i : ℕ) :
    pairTrack x i ∈ orbit 5 5 R R (pairTrack x 0) ∧
      -pairTrack x i ∈ orbit 5 5 R R (-pairTrack x 0) := by
  induction i with
  | zero => exact ⟨mem_orbit_self .., mem_orbit_self ..⟩
  | succ i ih =>
    obtain ⟨g, -, -, hg⟩ := pairTrack_control x i
    obtain ⟨h, -, -, hh⟩ := neg_pairTrack_control x i
    exact ⟨hg ▸ applyWord_mem_orbit g ih.1, hh ▸ applyWord_mem_orbit h ih.2⟩

private theorem exists_globalWord_of_mem_orbit {r : ℝ} {p q : ℂ} (hq : q ∈ orbit 5 5 r r p) :
    ∃ w : List Letter, globalWord 5 w p = q := by
  obtain ⟨g, hg, he⟩ := hq
  obtain ⟨w, hw⟩ := FiniteErrors.exists_wordPerm_eq (n := 5) (r := r) ⟨g, hg⟩
  obtain ⟨v, -, -, hv⟩ := exists_short_globalWord r w p
  refine ⟨v, hv.trans ?_⟩
  rw [← FiniteErrors.wordPerm_apply, hw]
  exact he

private theorem exists_globalWord_between_track_origins {r : ℝ} {a x b y : ℂ}
    (hx : x ∈ orbit 5 5 R R a) (hy : y ∈ orbit 5 5 R R b) (h : y ∈ orbit 5 5 r r x) :
    ∃ w : List Letter, globalWord 5 w a = b := by
  obtain ⟨u, hu⟩ := exists_globalWord_of_mem_orbit hx
  obtain ⟨w, hw⟩ := exists_globalWord_of_mem_orbit h
  have hb : b ∈ orbit 5 5 R R y := by rw [orbit_eq_of_mem hy]; exact mem_orbit_self ..
  obtain ⟨v, hv⟩ := exists_globalWord_of_mem_orbit hb
  exact ⟨u ++ w ++ v, by rw [globalWord_append, globalWord_append, hu, hw, hv]⟩

/-- Two Borel phases whose tracks separate residuals under independent disk orbits and forbid
exchanging the two sites under independent disk orbits. -/
structure PairedTrackTransversal (η : ℂ → ℝ × ℝ) : Prop where
  embedding : MeasurableEmbedding η
  phase_mem : ∀ x, η x ∈ Ioo 0 1 ×ˢ Ioo 0 1
  eq_of_mem_orbits : ∀ (r s : ℝ) (x y : ℂ) (i j k l : ℕ),
    pairTrack (η y).1 k ∈ orbit 5 5 r r (pairTrack (η x).1 i) →
    -pairTrack (η y).2 l ∈ orbit 5 5 s s (-pairTrack (η x).2 j) → x = y
  not_swapped_orbits : ∀ (r s : ℝ) (x y : ℂ) (i j k l : ℕ),
    -pairTrack (η y).2 l ∈ orbit 5 5 r r (pairTrack (η x).1 i) →
    pairTrack (η y).1 k ∉ orbit 5 5 s s (-pairTrack (η x).2 j)

/-- A pair of phases jointly retains the residual throughout both tracks, even under separate
disk words and when the ordering of the sites is tested. -/
theorem exists_pairedTrackTransversal : ∃ η, PairedTrackTransversal η := by
  let a := sheet 2 (3 - 2 * φ)
  let v := zeta ^ 2 * ((↑(4 - 2 * φ) : ℂ) * E)
  have hv : v ≠ 0 := mul_ne_zero (pow_ne_zero _ (isPrimitiveRoot_zeta.ne_zero (by decide)))
    (mul_ne_zero (ofReal_ne_zero.mpr (by linarith [Real.goldenRatio_lt_two])) embed_pointE_ne_zero)
  have hline {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : pairTrack t 0 = a + (t : ℂ) * v := by
    rw [pairTrack, Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]
    dsimp only [a, v, sheet, Chord.point, fiveChord]
    simp only [real_smul, show (2 : Fin 5).val = 2 from rfl]
    push_cast
    ring
  have hneg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : -pairTrack t 0 = -a - (t : ℂ) * v := by
    rw [hline ht]
    ring
  obtain ⟨η, hη, hI, hsep, hswap⟩ := exists_measurableEmbedding_pairedTransversal a v hv
  refine ⟨η, ⟨hη, hI, ?_, ?_⟩⟩
  · intro r s x y i j k l h₁ h₂
    obtain ⟨g, hg⟩ := exists_globalWord_between_track_origins
      (pairTrack_mem_base_orbit (η x).1 i).1 (pairTrack_mem_base_orbit (η y).1 k).1 h₁
    obtain ⟨h, hh⟩ := exists_globalWord_between_track_origins
      (pairTrack_mem_base_orbit (η x).2 j).2 (pairTrack_mem_base_orbit (η y).2 l).2 h₂
    rw [hline (hI x).1, hline (hI y).1] at hg
    rw [hneg (hI x).2, hneg (hI y).2] at hh
    exact (hsep x y g h hg hh).1
  · intro r s x y i j k l h₁ h₂
    obtain ⟨g, hg⟩ := exists_globalWord_between_track_origins
      (pairTrack_mem_base_orbit (η x).1 i).1 (pairTrack_mem_base_orbit (η y).2 l).2 h₁
    obtain ⟨h, hh⟩ := exists_globalWord_between_track_origins
      (pairTrack_mem_base_orbit (η x).2 j).2 (pairTrack_mem_base_orbit (η y).1 k).1 h₂
    rw [hline (hI x).1, hneg (hI y).2] at hg
    rw [hneg (hI x).2, hline (hI y).1] at hh
    exact hswap x y g h hg hh

end TDCSG.Five.Label

end
