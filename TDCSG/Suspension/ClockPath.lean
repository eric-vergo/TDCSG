/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ClockWords
public import TDCSG.Suspension.ItineraryTransport

/-!
# Letter time for a concatenation

The length of the whole path equals the sum of the one-step roof over its rotation orbit.
-/

@[expose] public section

namespace TDCSG.Suspension

theorem Chord.path_length {n : ℕ} (C : Chord n) {a b τ : ℝ} (ht : C.tau = τ)
    (hw : ∀ {x}, x ∈ Set.Ico (0 : ℝ) 1 →
      ((C.word (C.phase x)).length : ℝ) = roof a b τ x)
    {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    ((C.path (C.phase x) k).length : ℝ) = clock a b τ x k := by
  induction k generalizing x with
  | zero => simp [Chord.path, clock]
  | succ k ih =>
    have hy : Int.fract (x + τ) ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [Chord.path, List.length_append, Nat.cast_add, hw hx, C.next_phase hx, ht, ih hy]
    have he := clock_phase a b τ hx (k + 1)
    rw [Nat.cast_add, Nat.cast_one, add_mul _ _ τ, one_mul, add_comm ((k : ℝ) * τ),
      ← add_assoc x,
      ← Int.fract_fract_add (x + τ)] at he
    linear_combination roof_phase a b τ x + clock_phase a b τ hy k - he

theorem fiveChord_path_length {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    ((fiveChord.path (fiveChord.phase x) k).length : ℝ) = clock 5 1 alpha x k :=
  fiveChord.path_length fiveChord_tau fiveChord_length hx k

theorem tenChord_path_length {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    ((tenChord.path (tenChord.phase x) k).length : ℝ) = clock 4 2 beta x k :=
  tenChord.path_length tenChord_tau tenChord_length hx k

end TDCSG.Suspension
