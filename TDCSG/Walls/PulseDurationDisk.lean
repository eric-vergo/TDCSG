/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PulseDurationBasic
public import TDCSG.Walls.MarkedMeanGeometry

/-!
# Disk placement as a periodic pulse

The phase is the clockwise coordinate of the initial site. Above radius two the calibrated
flag denotes nonmembership in the right disk.
-/

@[expose] public section

namespace TDCSG.Walls.PulseDuration

open MarkedMean

variable {n w a : ℕ} {x : ℕ → Bool}

private theorem residue (a : ℕ) {k : ℕ} (hk : k < n) :
    ∃ r < n, ∀ i, (i + a) % n = k ↔ i % n = r := by
  let b := k + (n - a % n)
  have hb : (b + a) % n = k := by
    have ha := Nat.mod_lt a (by omega : 0 < n)
    unfold b
    rw [← Nat.add_mod_mod, Nat.add_assoc, Nat.sub_add_cancel ha.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  refine ⟨b % n, Nat.mod_lt _ (by omega), fun i ↦ ?_⟩
  rw [← hb]
  exact ⟨Nat.ModEq.add_right_cancel' _, Nat.ModEq.add_right _⟩

/-- Every nonempty proper interval gives one transition of each type, at every phase. -/
theorem interval_pulse (hw : 0 < w) (hn : w < n)
    (hx : ∀ i, x i = decide ((i + a) % n < w)) : Pulse n x := by
  intro c
  let k := if c then n - 1 else w - 1
  obtain ⟨r, hr, he⟩ := residue a (show k < n by unfold k; split <;> omega)
  refine ⟨r, hr, fun i ↦ ?_⟩
  rw [← he, edge, hx, hx, add_right_comm, ← Nat.mod_add_mod (i + a) n 1]
  have := Nat.mod_lt (i + a) (by omega : 0 < n)
  by_cases h : (i + a) % n + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    cases c <;> simp [k] <;> omega
  rw [show (i + a) % n + 1 = n by omega, Nat.mod_self]
  cases c <;> simp [k, hw] <;> omega

/-- Actual iterates of the clockwise left generator on a calibrated placement. -/
theorem placement [NeZero n] {R : ℝ} (P : Placement n R w) (a : ℕ)
    (hw : 0 < w) (hn : w < n) :
    ∃ x, Pulse n x ∧ ∀ i : ℕ, x i = true ↔ flag R ((genA n R)^[i] (P.site a)) := by
  refine ⟨fun i ↦ decide ((i + a) % n < w), interval_pulse hw hn (a := a) (fun _ ↦ rfl),
    fun i ↦ ?_⟩
  rw [decide_eq_true_eq, P.turns, P.accepts, ← Nat.cast_add, ZMod.val_natCast, add_comm]

end TDCSG.Walls.PulseDuration
