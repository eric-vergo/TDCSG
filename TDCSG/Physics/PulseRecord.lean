/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MarkedMeanGeometry

/-!
# One rising edge from actual disk turns

The bit is strict membership in the right disk, including above radius two.
The placement theorem marks the complement there. Both transitions matter
because reversing the record interchanges their roles.
-/

@[expose] public section

open Metric ZMod

namespace TDCSG.Physics.Pulse

open Walls.MarkedMean

variable {N k : ℕ} {R : ℝ}

/-- Read the strict right-disk test after the indicated number of clockwise left turns. -/
def record (N : ℕ) (R : ℝ) (z : ℂ) (i : ZMod N) : Prop :=
  dist ((genA N R)^[i.val] z) rightCenter < R

/-- The first accepted tick after a rejection. -/
def rise (s : ZMod N → Prop) (i : ZMod N) : Prop := s i ∧ ¬s (i - 1)

/-- One cyclic rising edge. -/
def Single (s : ZMod N → Prop) : Prop := ∃! i, rise s i

/-- A single rising edge prevents a shorter period. -/
theorem Single.period {s : ZMod N → Prop} (h : Single s) (d : ZMod N) :
    (∀ i, s (i + d) ↔ s i) ↔ d = 0 := by
  obtain ⟨a, ha, hu⟩ := h
  refine ⟨fun hd ↦ ?_, by rintro rfl; simp⟩
  have hb : rise s (a + d) := by
    rw [rise, add_sub_right_comm, hd, hd]
    exact ha
  exact add_left_cancel ((hu _ hb).trans (add_zero a).symm)

/-- Changing the initial tick retains a single edge. -/
theorem Single.shift {s : ZMod N → Prop} (h : Single s) (b : ZMod N) :
    Single (fun i ↦ s (b + i)) := by
  obtain ⟨a, ha, hu⟩ := h
  have he (i : ZMod N) : rise (fun j ↦ s (b + j)) i ↔ rise s (b + i) := by
    simp only [rise, ← add_sub_assoc]
  refine ⟨a - b, (he _).mpr (by simpa using ha), fun i hi ↦ ?_⟩
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hu _ ((he _).mp hi)))

/-- Reading backward uses the falling edge of the forward word. -/
theorem reverse {s : ZMod N → Prop} (h : Single (fun i ↦ ¬s i)) (b : ZMod N) :
    Single (fun i ↦ s (b - i)) := by
  obtain ⟨a, ha, hu⟩ := h
  have he (i : ZMod N) : rise (fun j ↦ s (b - j)) i ↔
      rise (fun j ↦ ¬s j) (b - i + 1) := by
    simp only [rise, sub_sub_eq_add_sub, add_sub_cancel_right, not_not, and_comm]
    rw [add_sub_right_comm]
  refine ⟨b + 1 - a, (he _).mpr ?_, fun i hi ↦ ?_⟩
  · rwa [show b - (b + 1 - a) + 1 = a by abel]
  · have hi' := hu _ ((he _).mp hi)
    rw [← hi']
    abel

variable [NeZero N]

private theorem transitions (hk : 0 < k) (hkN : k < N) :
    Single (fun i : ZMod N ↦ i.val < k) ∧ Single (fun i : ZMod N ↦ ¬i.val < k) := by
  have : Fact (1 < N) := ⟨by omega⟩
  have step (i : ZMod N) (hi : i ≠ 0) : (i - 1).val = i.val - 1 := by
    have hx := (val_eq_zero i).not.mpr hi
    rw [val_sub (by rw [val_one]; omega), val_one]
  have h₀ : ((0 : ZMod N) - 1).val = N - 1 := by
    rw [zero_sub, val_neg_of_ne_zero, val_one]
  have hv : (k : ZMod N).val = k := val_natCast_of_lt hkN
  constructor
  · refine ⟨0, ?_, ?_⟩
    · simp only [rise, val_zero, h₀]
      omega
    · intro i hi
      by_contra h
      simp only [rise, step i h] at hi
      omega
  · refine ⟨k, ?_, ?_⟩
    · have h : (k : ZMod N) ≠ 0 := (val_eq_zero _).not.mp (by omega)
      simp only [rise, step _ h, hv, not_not]
      omega
    · intro i hi
      have h : i ≠ 0 := by rintro rfl; exact hi.1 (by simpa)
      simp only [rise, step i h, not_not] at hi
      exact val_injective N (by omega)

/-- A strict seed gives the recorded bit at every tick, including after wraparound.
Both edges occur just once. -/
theorem exists_record (hN : 3 ≤ N) (hR : 1 < R) :
    ∃ z : ℂ, (∀ m : ℕ, dist ((genA N R)^[m] z) leftCenter < R ∧
      dist ((genA N R)^[m] z) rightCenter ≠ R ∧
      (dist ((genA N R)^[m] z) rightCenter < R ↔ record N R z m)) ∧
      Single (record N R z) ∧ Single (fun i ↦ ¬record N R z i) := by
  obtain ⟨k, hk, hkN, _, ⟨p⟩⟩ := exists_placement hN hR
  have hr (i : ZMod N) : record N R (p.site 0) i ↔ dist (p.site i) rightCenter < R := by
    rw [record, p.turns, zero_add, natCast_zmod_val]
  refine ⟨p.site 0, fun m ↦ ?_, ?_⟩
  · rw [p.turns, zero_add, hr]
    exact ⟨p.left _, p.clear _, Iff.rfl⟩
  · obtain ⟨ha, hb⟩ := transitions hk (by omega : k < N)
    have hmem (i : ZMod N) : p.site i ∈ rightDisk R ↔ record N R (p.site 0) i := by
      rw [rightDisk, mem_closedBall, hr, (p.clear i).le_iff_lt]
    by_cases h : R ≤ 2
    · have he : record N R (p.site 0) = fun i ↦ i.val < k := by
        funext i
        exact propext (by simpa only [flag, h, ↓reduceIte, hmem] using p.accepts i)
      rw [he]
      exact ⟨ha, hb⟩
    · have he : record N R (p.site 0) = fun i ↦ ¬i.val < k := by
        funext i
        exact propext (by simpa only [flag, h, ↓reduceIte, hmem, not_not] using (p.accepts i).not)
      rw [he]
      simpa only [not_not] using And.intro hb ha

end TDCSG.Physics.Pulse
