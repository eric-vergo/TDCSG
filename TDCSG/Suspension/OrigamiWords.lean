/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Origami
public import TDCSG.Suspension.SheetsWords
public import TDCSG.Suspension.ClockWords
import TDCSG.Family.RepeatWord

/-!
# Fivefold disk realization of square gluings

For any d ≤ 5 the encoded section is injective. Each finite itinerary is
valid at the critical radius, acts there by the iterated bottom return and
has global multiplier determined by just the initial and final labels.
-/

@[expose] public section

open TDCSG.Continuation TDCSG.Family TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.Suspension.Origami

noncomputable section

variable {d : ℕ} (O : Origami d) (hd : d ≤ 5)

/-- Physical location of a labelled bottom-edge state. -/
def encode (p : State d) : ℂ :=
  sheet (Fin.castLE hd p.1) (fiveChord.phase p.2.val)

theorem encode_injective : Function.Injective (encode hd) := by
  intro p q h
  obtain ⟨hi, ht⟩ := sheet_injective (fiveChord.phase_mem p.2.property)
    (fiveChord.phase_mem q.2.property) h
  refine Prod.ext (Fin.ext (congrArg (@Fin.val 5) hi)) (Subtype.ext ?_)
  change (2 * p.2.val - 1) * 1 = (2 * q.2.val - 1) * 1 at ht
  linarith

/-- One prescribed return with both sheet rotations. -/
def word (p : State d) : List Letter :=
  sheetWord (Fin.castLE hd p.1) (Fin.castLE hd (O.step alpha p).1) (fiveChord.phase p.2.val)

theorem word_valid (p : State d) :
    WordValid 5 (criticalRadius 5) (O.word hd p) (encode hd p) (encode hd p) :=
  sheetWord_valid _ _ (fiveChord.phase_mem p.2.property)

theorem word_cost (p : State d) :
    wordCost 5 (O.word hd p) (encode hd p) =
      max (max (sheetCost (Fin.castLE hd p.1) (fiveChord.phase p.2.val))
          (wordCost 5 (fiveChord.word (fiveChord.phase p.2.val))
            (fiveChord.point (fiveChord.phase p.2.val))))
        (sheetCost (Fin.castLE hd (O.step alpha p).1)
          (fiveChord.phase (O.step alpha p).2.val)) := by
  rw [word, encode, sheetWord_cost, fiveChord.next_phase p.2.property, fiveChord_tau, step_snd]

theorem word_cost_lt (p : State d) (hp : fiveChord.Regular (fiveChord.phase p.2.val)) :
    wordCost 5 (O.word hd p) (encode hd p) < criticalRadius 5 :=
  sheetWord_cost_lt _ _ hp

theorem word_length (p : State d) :
    ((O.word hd p).length : ℝ) =
      p.1.val + roof 5 1 alpha p.2.val + (O.step alpha p).1.val := by
  simp only [word, sheetWord, List.length_append, List.length_replicate, Fin.val_castLE,
    Nat.cast_add, fiveChord_length p.2.property]

theorem word_apply (p : State d) :
    applyWord 5 (criticalRadius 5) (O.word hd p) (encode hd p) = encode hd (O.step alpha p) := by
  rw [word, encode, sheetWord_apply _ _ (fiveChord.phase_mem p.2.property),
    fiveChord.next_phase p.2.property, fiveChord_tau, encode, step_snd]

/-- Concatenate the literal disk letters of successive returns. -/
def journey : ℕ → State d → List Letter
  | 0, _ => []
  | n + 1, p => O.word hd p ++ journey n (O.step alpha p)

theorem journey_global (n : ℕ) (p : State d) (z : ℂ) :
    globalWord 5 (O.journey hd n p) z =
      encode hd ((O.step alpha)^[n] p) +
        sheetSlope (Fin.castLE hd p.1) (Fin.castLE hd ((O.step alpha)^[n] p).1) *
          (z - encode hd p) := by
  induction n generalizing p z with
  | zero =>
    have hn := pow_ne_zero p.1.val (Five.isPrimitiveRoot_zeta.ne_zero (by decide))
    simp [journey, globalWord, sheetSlope, mul_inv_cancel₀ hn]
  | succ n ih =>
    rw [journey, globalWord_append, ih, word, sheetWord_global,
      fiveChord.next_phase p.2.property, fiveChord_tau, Function.iterate_succ_apply]
    change _ + _ * (encode hd (O.step alpha p) + _ - encode hd (O.step alpha p)) = _
    rw [add_sub_cancel_left, ← mul_assoc, sheetSlope_trans]
    rfl

theorem journey_valid (n : ℕ) (p : State d) :
    WordValid 5 (criticalRadius 5) (O.journey hd n p) (encode hd p) (encode hd p) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    rw [journey, wordValid_append_iff, ← applyWord_eq_globalWord_of_valid (O.word_valid hd p),
      O.word_apply]
    exact ⟨O.word_valid hd p, ih _⟩

theorem journey_apply (n : ℕ) (p : State d) :
    applyWord 5 (criticalRadius 5) (O.journey hd n p) (encode hd p) =
      encode hd ((O.step alpha)^[n] p) := by
  rw [applyWord_eq_globalWord_of_valid (O.journey_valid hd n p), O.journey_global,
    sub_self, mul_zero, add_zero]

end
end TDCSG.Suspension.Origami
end
