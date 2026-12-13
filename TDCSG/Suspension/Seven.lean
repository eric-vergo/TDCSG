/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.OrigamiRealize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.PositiveReturns
import TDCSG.CriticalRadius.SevenChordCopy

/-!
# Irrational sections for orders at least seven

The section at radius 29 admits a pair of translations. Two successive scaled copies
transport its full rotation law to order seven at radius 1.623576492. Removing inactive
letters produces legal words that continue to work at every larger radius.
-/

@[expose] public section

namespace TDCSG.Suspension

open Set CriticalRadius CriticalRadius.IntervalWalk
open scoped Real

variable {n : ℕ} {r R : ℝ}

/-- The step on a unit interval after normalizing the two translation lengths. -/
noncomputable def wrappedSpeed (n : ℕ) : ℝ := (2 * Real.cos (2 * π / n) + 1)⁻¹

/-- A single half-open chord carries the indicated rotation at every radius above
and including the given bound, with the same finite set of legal representatives. -/
def LegalChordRotation (n : ℕ) (r δ : ℝ) : Prop :=
  Irrational δ ∧ δ ∈ Ioo 0 1 ∧
    ∃ (V : ℂ) (W : Set (List Letter)), V ≠ 0 ∧ W.Finite ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ W, ∀ R ≥ r,
        WordValid n R w (t * V) (t * V) ∧
          applyWord n R w (t * V) = ((Int.fract (t + δ) : ℝ) : ℂ) * V

private def Simulated (n : ℕ) (r δ : ℝ) : Prop :=
  Irrational δ ∧ δ ∈ Ioo 0 1 ∧
    ∃ (V : ℂ) (W : List (List Letter)), V ≠ 0 ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ W,
        applyWord n r w (t * V) = ((Int.fract (t + δ) : ℝ) : ℂ) * V

private theorem simulated_twentyNine (hn : 7 ≤ n) : Simulated n 29 (wrappedSpeed n) := by
  let τ : ℝ := 2 * Real.cos (2 * π / n)
  let v : ℂ := 2 * (1 - Letter.factor n .a)
  obtain ⟨hτ, hi, hv, hf, hb⟩ := translations_twentyNine_of_seven_le hn
  have hL : 1 < τ + 1 := by linarith
  have hp : 0 < τ + 1 := zero_lt_one.trans hL
  have hs : wrappedSpeed n ∈ Ioo 0 1 := ⟨inv_pos.mpr hp, inv_lt_one_of_one_lt₀ hL⟩
  have he : wrappedSpeed n * (τ + 1) = 1 := inv_mul_cancel₀ hp.ne'
  have hirr : Irrational (τ + 1) := by simpa using hi.add_intCast 1
  refine ⟨hirr.inv, hs, ((τ + 1 : ℝ) : ℂ) * v,
    [[.aInv, .b], [.aInv, .bInv, .a, .a, .a, .bInv]],
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hv, ?_⟩
  intro t ht
  have hx : t * (τ + 1) ∈ Ico 0 (τ + 1) :=
    ⟨mul_nonneg ht.1 hp.le, mul_lt_of_lt_one_left hp ht.2⟩
  simp only [← mul_assoc, ← Complex.ofReal_mul]
  by_cases h : t + wrappedSpeed n < 1
  · refine ⟨[.aInv, .b], by simp, ?_⟩
    rw [hf _ hx, Int.fract_eq_self.mpr ⟨add_nonneg ht.1 hs.1.le, h⟩, add_mul, he]
  · refine ⟨[.aInv, .bInv, .a, .a, .a, .bInv], by simp, ?_⟩
    rw [hb _ hx, ← Int.fract_sub_one, Int.fract_eq_self.mpr
      ⟨by linarith, by linarith [ht.2, hs.2]⟩, sub_mul, add_mul, he, one_mul,
      show t * (τ + 1) + 1 - (τ + 1) = t * (τ + 1) - τ by ring]

private theorem Simulated.copy {δ : ℝ} (h : Simulated 7 R δ) (hR : 0 ≤ R)
    (hmargin : (1 + R) * (0.000000665 / 1.5636) ≤ r / 2 - 0.81178713) :
    Simulated 7 r δ := by
  obtain ⟨C, g, hC, _, hg, hright⟩ :=
    Seven.exists_algebraic_scaled_right_of_closePair hR hmargin
  obtain ⟨f, hf, hleft⟩ := exists_scaled_left_of_scaled_right hg hright
  choose U hU using exists_list_simulators hf hg hleft hright
  obtain ⟨hi, hs, V, W, hV, hw⟩ := h
  refine ⟨hi, hs, C * V, W.flatMap U, mul_ne_zero hC hV, fun t ht ↦ ?_⟩
  obtain ⟨w, hmem, he⟩ := hw t ht
  obtain ⟨u, hu, hu'⟩ := hU w (t * V)
  refine ⟨u, List.mem_flatMap.mpr ⟨w, hmem, hu⟩, ?_⟩
  rwa [he, mul_left_comm C (t : ℂ), mul_left_comm C ((Int.fract (t + δ) : ℝ) : ℂ)] at hu'

private theorem Simulated.legal {δ : ℝ} (h : Simulated n r δ) :
    LegalChordRotation n r δ := by
  obtain ⟨hi, hs, V, W, hV, hw⟩ := h
  refine ⟨hi, hs, V, {w | w ∈ W.flatMap List.sublists}, hV, List.finite_toSet _, ?_⟩
  intro t ht
  obtain ⟨w, hmem, he⟩ := hw t ht
  obtain ⟨u, hu, hvalid, hue⟩ := exists_active_sublist n r w (t * V)
  refine ⟨u, List.mem_flatMap.mpr ⟨w, hmem, List.mem_sublists.mpr hu⟩, fun R hR ↦ ?_⟩
  have hv := WordValid.mono hR hvalid
  exact ⟨hv, (applyWord_eq_globalWord_of_valid hv).trans (hue.trans he)⟩

theorem legalChordRotation_of_seven_le (hn : 7 ≤ n) :
    LegalChordRotation n 29 (wrappedSpeed n) :=
  (simulated_twentyNine hn).legal

theorem legalChordRotation_seven : LegalChordRotation 7 1.623576492 (wrappedSpeed 7) := by
  have h : Simulated 7 1.62361 (wrappedSpeed 7) :=
    (simulated_twentyNine le_rfl).copy (by norm_num) (by norm_num)
  exact (h.copy (r := 1.623576492) (by norm_num) (by norm_num)).legal

namespace Origami

variable {d : ℕ} (O : Origami d)

theorem realize_of_legalChordRotation {δ : ℝ} (h : LegalChordRotation n R δ) (hr : R ≤ r) :
    ∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ O.Realized n r s := by
  obtain ⟨hi, _, V, W, hV, hW, hw⟩ := h
  refine O.realize (P := fun t : ℝ ↦ (t : ℂ) * V) ?_ hi hW ?_
  · exact fun _ _ _ _ he ↦ Complex.ofReal_injective (mul_right_cancel₀ hV he)
  · intro t ht
    obtain ⟨w, hm, hv⟩ := hw t ht
    exact ⟨w, hm, hv r hr⟩

theorem realize_of_seven_le (hn : 7 ≤ n) (hr : 29 ≤ r) :
    ∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ O.Realized n r s :=
  O.realize_of_legalChordRotation (legalChordRotation_of_seven_le hn) hr

theorem realize_seven (hr : 1.623576492 ≤ r) :
    ∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ O.Realized 7 r s :=
  O.realize_of_legalChordRotation legalChordRotation_seven hr

end Origami

end TDCSG.Suspension

end
