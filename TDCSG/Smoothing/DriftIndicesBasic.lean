/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.IndexedPulseMasks
public import TDCSG.Smoothing.SlowResonance

/-!
# Calibrated flags and forced disagreements
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.DriftIndices

open Finset CollarTransport SlowResonance Walls.IndexedPulse Walls.PulseDuration

/-- The two calibrated flags, with phases in tick units. -/
def short (d x : ℝ) := flag 1 (seed (9 / 25) (x / 4)) 1 (profile (9 / 25) d 3)

def long (d y : ℝ) := flag 1 (seed (9 / 25) (y / 8)) 1 (profile (9 / 25) d 6)

/-- Original tick labels on the window starting at zero. -/
def indices (d x y : ℝ) := changes 31 (short d x) (long d y)

/-- One residue can cross an endpoint. The other active residue stays on. -/
def shortRow (a : ℕ) (rise active : Bool) (i : ℕ) : Bool :=
  let r := (i + a) % 4
  if rise then r == 1 || (r == 0 && active) else r == 0 || (r == 1 && active)

/-- Only two guaranteed long hits and their two opposite misses are tested. -/
def forced (a b : ℕ) (rise neg : Bool) (k i : ℕ) : Bool :=
  let r := (i + b) % 8
  let active := ((i < k) == (rise == neg))
  r % 4 < 2 && (shortRow a rise active i != decide (r < 2))

end TDCSG.Smoothing.DriftIndices
