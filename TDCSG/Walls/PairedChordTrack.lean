/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedChordWords
import TDCSG.CriticalRadius.FoldedWalk

/-!
# Independent motions by common words at the critical radius

Both motions are uniform in the initial phase and index of the other site.
Negation of the plane exchanges the two centres and hence the two controls.
-/

@[expose] public section

open Metric Set
open scoped goldenRatio

namespace TDCSG.Five.Label

open PairedChord CriticalRadius Suspension Supercritical

local notation "R" => criticalRadius 5

/-- Each track is injective from every starting phase. -/
theorem pairTrack_injective (x : ℝ) : Function.Injective (pairTrack x) := by
  intro i j e
  have h (n : ℕ) := window_chord (x := Int.fract (x + n * (φ - 1)))
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have ht := (sheet_injective (h i) (h j) e).2
  unfold window at ht
  have hpos : 0 < 4 - 2 * φ := by linarith [Real.goldenRatio_lt_two]
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp (mul_left_cancel₀ hpos.ne' (add_left_cancel ht))
  by_contra hne
  have hn : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hi : Irrational (φ - 1) := by simpa using Real.goldenRatio_irrational.sub_ratCast 1
  apply (hi.intCast_mul hn).ne_int m
  push_cast
  linear_combination hm

/-- The two tracks lie respectively in the right and left closed disks. -/
theorem pairTrack_mem (x : ℝ) (i : ℕ) :
    pairTrack x i ∈ closedUnion R ∧ -pairTrack x i ∈ closedUnion R := by
  have h : pairTrack x i ∈ closedBall (1 : ℂ) R :=
    sheet_mem 2 (window_chord ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
  refine ⟨Or.inr h, Or.inl ?_⟩
  change -pairTrack x i ∈ closedBall (-1 : ℂ) R
  rwa [mem_closedBall, dist_neg_neg, ← mem_closedBall]

/-- One word advances this track and fixes every point on the opposite track,
including every choice of its initial phase. -/
theorem pairTrack_control (x : ℝ) (i : ℕ) :
    ∃ w : List Letter, w.length ≤ 24 ∧
      (∀ y : ℝ, ∀ j : ℕ, applyWord 5 R w (-pairTrack y j) = -pairTrack y j) ∧
      applyWord 5 R w (pairTrack x i) = pairTrack x (i + 1) := by
  obtain ⟨w, hw, hf, he⟩ := advances (x := Int.fract (x + i * (φ - 1)))
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨w, hw, fun y j ↦ hf _ (Ico_subset_Icc_self (window_mem
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)), ?_⟩
  rw [Int.fract_fract_add] at he
  simpa only [pairTrack, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc, window] using he

private def exchange : Letter → Letter
  | .a => .b
  | .b => .a
  | .aInv => .bInv
  | .bInv => .aInv

private theorem exchange_neg (w : List Letter) (z : ℂ) :
    applyWord 5 R (w.map exchange) (-z) = -applyWord 5 R w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    have h (c : ℂ) (z : ℂ) := (FoldedWalk.neg_diskPerm 5 R c z).symm
    have hi (c : ℂ) : (diskPerm 5 (-c) R)⁻¹ (-z) = -(diskPerm 5 c R)⁻¹ z := by
      rw [Equiv.Perm.inv_eq_iff_eq, h]
      exact congrArg Neg.neg ((diskPerm 5 c R).apply_symm_apply z).symm
    have hl : (exchange l).perm 5 R (-z) = -l.perm 5 R z := by
      cases l <;> simp only [exchange, Letter.perm, permA, permB, leftCenter, rightCenter]
      · simpa only [neg_neg] using h (-1) z
      · simpa only [neg_neg] using hi (-1)
      · exact h 1 z
      · exact hi 1
    rw [List.map_cons, applyWord, hl, ih, applyWord]

/-- The same control in the other direction by exchanging the two centres. -/
theorem neg_pairTrack_control (x : ℝ) (i : ℕ) :
    ∃ w : List Letter, w.length ≤ 24 ∧
      (∀ y : ℝ, ∀ j : ℕ, applyWord 5 R w (pairTrack y j) = pairTrack y j) ∧
      applyWord 5 R w (-pairTrack x i) = -pairTrack x (i + 1) := by
  obtain ⟨w, hw, hf, he⟩ := pairTrack_control x i
  refine ⟨w.map exchange, by simpa, fun y j ↦ ?_, by rw [exchange_neg, he]⟩
  simpa only [hf, neg_neg] using exchange_neg w (-pairTrack y j)

/-- Both directions of control on a fixed pair of tracks. -/
theorem pairTrack_controls (x y : ℝ) :
    PairControl R 24 (pairTrack x) (fun j ↦ -pairTrack y j) ∧
    PairControl R 24 (fun j ↦ -pairTrack y j) (pairTrack x) := by
  constructor
  · intro i
    obtain ⟨w, hw, hf, he⟩ := pairTrack_control x i
    exact ⟨w, hw, he, hf y⟩
  · intro j
    obtain ⟨w, hw, hf, he⟩ := neg_pairTrack_control y j
    exact ⟨w, hw, he, hf x⟩

/-- A common word on each edge of the product of any two such tracks. -/
theorem pairTrack_grid (x y : ℝ) :
    PairGrid R 24 (fun p ↦ (pairTrack x p.1, -pairTrack y p.2)) := by
  intro i j
  obtain ⟨u, hu, h₁, h₂⟩ := pairTrack_control x i
  obtain ⟨v, hv, h₃, h₄⟩ := neg_pairTrack_control y j
  exact ⟨⟨u, hu, h₂, h₁ y j⟩, ⟨v, hv, h₃ x i, h₄⟩⟩

/-- The pair recovers both natural indices, for all fixed starting phases. -/
theorem pairTrack_grid_injective (x y : ℝ) :
    Function.Injective (fun p : ℕ × ℕ ↦ (pairTrack x p.1, -pairTrack y p.2)) := by
  intro p q e
  exact Prod.ext (pairTrack_injective x (congrArg Prod.fst e))
    (pairTrack_injective y (neg_injective (congrArg Prod.snd e)))

end TDCSG.Five.Label

end
