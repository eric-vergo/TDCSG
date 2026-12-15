/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.IndexedPulseEight
public import TDCSG.Walls.IndexedPulseMasks
public import TDCSG.Walls.IndexedPulseParity

/-!
# Exact indexed tests for pulsed disk readings
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset Smoothing.SlowResonance Smoothing.CollarTransport PulseDuration

variable {L t u : ℕ} {A B : Finset ℕ} {w : ℝ}

/-- Number of visible ticks in two residue classes. -/
def visible (L : ℕ) (S : Finset ℕ) (a b : ℕ) : ℕ :=
  #{i ∈ range L | i ∉ S ∧ (i % 8 = a ∨ i % 8 = b)}

/-- Finite test on the two parity classes of the calibrated signal. -/
def collision (L t u : ℕ) (S : Finset ℕ) : Bool :=
  (List.range 8).any fun a ↦ (List.range 8).any fun b ↦
    a % 2 != b % 2 && visible L S a b ≤ t + u

/-- Unknown phases and fixed, possibly different masks under the two physical hypotheses. -/
def Resonant (w : ℝ) (L t u : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ x y : ℝ, Possible L t u A B (flag 1 (seed w (x / 4)) 1 (profile w 0 3))
    (flag 1 (seed w (y / 8)) 1 (profile w 0 6))

/-- At resonance, compare the least observed even and odd residues. Both orientations and
every separation of opposite parity are attained by the actual logistic profiles. -/
theorem resonant_iff (hw : 1 / 3 < w) (hw' : w < 3 / 8) :
    Resonant w L t u A B ↔ collision L t u (A ∪ B) = true := by
  have hs := logistic (w := w) (d := 0) hw (by linarith) (by norm_num)
  simp only [collision, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, y, h⟩
    rw [(hs x y).1, (hs x y).2, possible_iff] at h
    obtain ⟨a, ha, ha', hx⟩ := forced_residue hw (by linarith) x y 0
    obtain ⟨b, hb, hb', hy⟩ := forced_residue hw (by linarith) x y 1
    refine ⟨a, ha, b, hb, by omega, (card_le_card ?_).trans h⟩
    intro i hi
    obtain ⟨hi, ht, hp⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi, hp.elim (hx i) (hy i)⟩, ht⟩
  rintro ⟨a, ha, b, hb, hp, h⟩
  obtain ⟨x, y, he⟩ := attain_residues hw hw' ha hb hp
  refine ⟨x, y, ?_⟩
  rw [(hs x y).1, (hs x y).2, possible_iff]
  apply le_trans (card_le_card ?_) h
  intro i hi
  obtain ⟨hi, ht⟩ := mem_sdiff.mp hi
  obtain ⟨hi, he'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, ht, (he i).mp he'⟩

/-- In the absence of susceptibility this is the original smooth ambiguity test. -/
theorem clean_iff : Resonant w L t t ∅ ∅ ↔ ambiguous w 0 L t := by
  simp [Resonant, Possible, cost, ambiguous, errors]

/-- All widths in the open interval have the same exact unmasked cutoff. -/
theorem ambiguity_interval (hw : 1 / 3 < w) (hw' : w < 3 / 8) :
    ambiguous w 0 L t ↔ L < 8 * t + 7 := by
  rw [← clean_iff, resonant_iff hw hw',
    ← resonant_iff (w := 9 / 25) (by norm_num) (by norm_num), clean_iff, ambiguity_iff]

end TDCSG.Walls.IndexedPulse
