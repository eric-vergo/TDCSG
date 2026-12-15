/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.Marking
public import TDCSG.Tiling.MarkingExample
public import TDCSG.Tiling.Motion
public import TDCSG.Tiling.Readout
public import TDCSG.Tiling.ReadoutMarks
public import TDCSG.Tiling.Rhombs

/-!
# Tile placements and observations

The fivefold placements, symmetry quotients and quantum observations use
Mathlib's indexed prototiles. Geometry, markings and the observer's choice
of symbols are separate inputs.
-/
