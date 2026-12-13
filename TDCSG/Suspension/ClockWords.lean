/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.InductionGolden
public import TDCSG.Suspension.Itinerary
import Mathlib.Tactic.FieldSimp

/-!
# The letter counts of actual chord words

Order five has a five-letter base and a one-letter surcharge, order ten a four-letter
base and a two-letter surcharge. Both words on the non-wrapping interval cost the same.
-/

@[expose] public section

namespace TDCSG.Suspension

open scoped goldenRatio

theorem fiveChord_tau : fiveChord.tau = alpha := by
  change (2 * φ - 2) / (2 * 1) = alpha
  rw [alpha_eq_sub_one]
  ring

theorem tenChord_tau : tenChord.tau = beta := by
  change (2 * φ - 2) / (2 * (2 * φ - 1)) = 1 / (φ + 2)
  have := Real.one_lt_goldenRatio
  have hn : 0 < 2 * φ - 1 := by linarith
  rw [div_eq_div_iff (by positivity) (by linarith)]
  linear_combination 2 * Real.goldenRatio_sq

/-- A common length before the wrap suffices for the two-valued roof. -/
theorem Chord.length_eq_roof {n : ℕ} (C : Chord n) (a b : ℕ)
    (h₁ : C.first.length = a) (h₂ : C.second.length = a) (h₃ : C.third.length = a + b)
    {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ((C.word (C.phase x)).length : ℝ) = roof a b C.tau x := by
  unfold Chord.word roof
  by_cases h : C.phase x < C.cut
  · have hf : ⌊x + C.tau⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨add_nonneg hx.1 C.tau_mem.1.le, (C.phase_lt_cut_iff x).mp h⟩
    simp only [hf, Int.cast_zero, mul_zero, add_zero, h, ↓reduceIte]
    split <;> simp [h₁, h₂]
  · have h' := mt (C.phase_lt_cut_iff x).mpr h
    have hf : ⌊x + C.tau⌋ = 1 := by
      rw [Int.floor_eq_iff, Int.cast_one]
      exact ⟨le_of_not_gt h', add_lt_add hx.2 C.tau_mem.2⟩
    have hs := mt (fun h'' => lt_trans h'' C.switch_lt) h
    simp [h, hs, h₃, hf]

theorem fiveChord_length {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ((fiveChord.word (fiveChord.phase x)).length : ℝ) = roof 5 1 alpha x := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, fiveChord_tau] using
    fiveChord.length_eq_roof 5 1 rfl rfl rfl hx

theorem tenChord_length {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ((tenChord.word (tenChord.phase x)).length : ℝ) = roof 4 2 beta x := by
  simpa only [Nat.cast_ofNat, tenChord_tau] using
    tenChord.length_eq_roof 4 2 rfl rfl rfl hx

end TDCSG.Suspension
