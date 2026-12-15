/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.DriftTwoBasic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Drift recovery at forty ticks

A finite family of scattered subword tests separates the thirteen intact
classes. The tests do not need the original indices of the survivors.
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open List

variable {δ ε : ℝ} {r : ℕ}

private noncomputable def sample : Fin 13 → ℝ :=
  ![-1 / 10, -88 / 975, -24 / 475, -8 / 225, -24 / 875, -1 / 50, 0,
    1 / 50, 24 / 925, 24 / 725, 8 / 175, 88 / 925, 1 / 10]

private def rate : Fin 13 → ℕ × ℕ :=
  ![(395, 16), (964, 39), (472, 19), (224, 9), (872, 35), (399, 16), (25, 1),
    (401, 16), (928, 37), (728, 29), (176, 7), (936, 37), (405, 16)]

private theorem sample_bound (i : Fin 13) : |sample i| ≤ 1 / 10 := by
  fin_cases i <;> norm_num [sample]

private theorem sample_rate (i : Fin 13) :
    0 < (rate i).2 ∧ 1 + sample i / 8 = (rate i).1 / (25 * ((rate i).2 : ℝ)) := by
  fin_cases i <;> norm_num [sample, rate]

local macro "choose_sample " i:num : tactic => `(tactic|
  (refine ⟨$i, ?_⟩
   norm_num [Matches, sample]
   (repeat' apply And.intro) <;> linarith))

private theorem exists_sample (δ : ℝ) : ∃ i, Matches δ (sample i) 40 := by
  rcases lt_or_ge δ (-88 / 975) with h | h
  · choose_sample 0
  rcases le_or_gt δ (-24 / 275) with h' | h'
  · choose_sample 1
  rcases le_or_gt δ (-24 / 475) with h'' | h''
  · choose_sample 2
  rcases le_or_gt δ (-8 / 225) with h''' | h'''
  · choose_sample 3
  rcases le_or_gt δ (-24 / 875) with h₄ | h₄
  · choose_sample 4
  rcases lt_trichotomy δ 0 with h₅ | h₅ | h₅
  · choose_sample 5
  · choose_sample 6
  rcases lt_or_ge δ (24 / 925) with h₆ | h₆
  · choose_sample 7
  rcases lt_or_ge δ (24 / 725) with h₇ | h₇
  · choose_sample 8
  rcases lt_or_ge δ (8 / 175) with h₈ | h₈
  · choose_sample 9
  rcases lt_or_ge δ (24 / 325) with h₉ | h₉
  · choose_sample 10
  rcases le_or_gt δ (88 / 925) with h₁₀ | h₁₀
  · choose_sample 11
  choose_sample 12

/-- The tests give the clock period and a string of hits and misses to read as
a sublist of a survivor. They range over the set of possible records. -/
private def probes : List (ℕ × String) :=
  [(8, "011111111110100000"), (8, "11111111100000011111"), (8, "1111111100000011111"),
    (8, "11101111111110000001"), (8, "0111000000111010101"), (8, "1010101010111"),
    (8, "000001010101010"), (4, "111110000010001011111"), (4, "110111111111111111111")]

private def probeWord (s : String) : List Bool := s.toList.map (· == '1')

private def signature (i : Fin 13) : List Bool :=
  probes.map fun (p, s) ↦
    (gridWords 40 p (rate i).1 (rate i).2).any fun w ↦ decide (probeWord s <+ w)

private theorem probe_bounds :
    ∀ q ∈ probes, (q.1 = 4 ∨ q.1 = 8) ∧ (probeWord q.2).length ≤ 21 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Verify the signatures of all rational representatives.
private theorem signature_injective : Function.Injective signature :=
  List.nodup_ofFn.mp (by decide +kernel)

private theorem signature_eq {i j : Fin 13} (h : r ≤ 19)
    (h₄ : SameAfter r (sample i) (sample j) 40 4)
    (h₈ : SameAfter r (sample i) (sample j) 40 8) :
    signature i = signature j := by
  unfold signature
  apply List.map_congr_left
  rintro ⟨p, s⟩ hs
  obtain ⟨hp, hs'⟩ := probe_bounds _ hs
  change (probeWord s).length ≤ 21 at hs'
  have hp' : 0 < p := by rcases hp with rfl | rfl <;> decide
  have he : SameAfter r (sample i) (sample j) 40 p := by
    rcases hp with rfl | rfl
    · exact h₄
    · exact h₈
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq,
    ← attainable_iff_grid hp' (sample_rate i).1 (sample_rate i).2,
    ← attainable_iff_grid hp' (sample_rate j).1 (sample_rate j).2]
  exact he.test (by omega)

/-- At forty scheduled ticks, any budget of at most nineteen unlocated
deletions preserves exactly the intact drift classes on the calibrated interval. -/
theorem after_iff (hr : r ≤ 19) (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10) :
    SameAfter r δ ε 40 4 ∧ SameAfter r δ ε 40 8 ↔ Matches δ ε 40 := by
  constructor
  · rintro ⟨h₄, h₈⟩
    obtain ⟨i, hi⟩ := exists_sample δ
    obtain ⟨j, hj⟩ := exists_sample ε
    obtain ⟨hδ₄, hδ₈⟩ := (full_iff le_rfl hδ (sample_bound i)).mpr hi
    obtain ⟨hε₄, hε₈⟩ := (full_iff le_rfl hε (sample_bound j)).mpr hj
    have he := signature_injective (signature_eq hr
      (fun w ↦ (hδ₄.sameAfter w).symm.trans ((h₄ w).trans (hε₄.sameAfter w)))
      (fun w ↦ (hδ₈.sameAfter w).symm.trans ((h₈ w).trans (hε₈.sameAfter w))))
    subst j
    exact (full_iff le_rfl hδ hε).mp
      ⟨fun w ↦ (hδ₄ w).trans (hε₄ w).symm, fun w ↦ (hδ₈ w).trans (hε₈ w).symm⟩
  intro h
  obtain ⟨h₄, h₈⟩ := (full_iff le_rfl hδ hε).mpr h
  exact ⟨h₄.sameAfter, h₈.sameAfter⟩

/-- In particular, two arbitrary independently unlocated deletions preserve
the same thirteen drift classes as the intact forty-tick experiment. -/
theorem twice_deleted_iff (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10) :
    SameAfter 2 δ ε 40 4 ∧ SameAfter 2 δ ε 40 8 ↔ Matches δ ε 40 :=
  after_iff (by decide) hδ hε

/-- The survivor pair has exactly thirteen classes for every budget in the
recovery range. Both clock labels remain observable. -/
theorem after_classes (hr : r ≤ 19) :
    ∃ sample : Fin 13 → ℝ, (∀ i, |sample i| ≤ 1 / 10) ∧
      ∀ δ : ℝ, |δ| ≤ 1 / 10 → ∃! i,
        SameAfter r δ (sample i) 40 4 ∧ SameAfter r δ (sample i) 40 8 := by
  obtain ⟨f, hf, h⟩ := deleted_classes
  refine ⟨f, hf, fun δ hδ ↦ ?_⟩
  simpa only [after_iff hr hδ (hf _), deleted_iff hδ (hf _)] using h δ hδ

/-- No pair of different intact classes merges in the recovery range. -/
theorem not_merger_forty (hr : r ≤ 19) : ¬ Merger r 40 := by
  rintro ⟨_, δ, ε, hδ, hε, h₄, h₈, h⟩
  exact h ((full_iff le_rfl hδ hε).mpr ((after_iff hr hδ hε).mp ⟨h₄, h₈⟩))

end TDCSG.Smoothing.DriftBands
