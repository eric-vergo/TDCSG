/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcGridSquare
public import TDCSG.Tiling.ArcTest
public import TDCSG.Tiling.CirclePatterns
public import TDCSG.Tiling.Distance
public import TDCSG.Tiling.DistanceRecovery
public import TDCSG.Tiling.FactorLeak
public import TDCSG.Tiling.FactorLeakPuncture
public import TDCSG.Tiling.FactorLeakSamples
public import TDCSG.Tiling.FactorQuantitativeRecovery
public import TDCSG.Tiling.GoldenBell
public import TDCSG.Tiling.GoldenLeak
public import TDCSG.Tiling.Marking
public import TDCSG.Tiling.MarkingExample
public import TDCSG.Tiling.Motion
public import TDCSG.Tiling.OneChart
public import TDCSG.Tiling.Parity
public import TDCSG.Tiling.ParityDistance
public import TDCSG.Tiling.PatternCapacity
public import TDCSG.Tiling.PatternRigidity
public import TDCSG.Tiling.PatternSynthesis
public import TDCSG.Tiling.PhysicalSupportFixed
public import TDCSG.Tiling.Readout
public import TDCSG.Tiling.ReadoutMarks
public import TDCSG.Tiling.Rhombs
public import TDCSG.Tiling.SampleTable
public import TDCSG.Tiling.Shatter
public import TDCSG.Tiling.SpinFlip
public import TDCSG.Tiling.SpinReference
public import TDCSG.Tiling.StarCapacity
public import TDCSG.Tiling.StarTable
public import TDCSG.Tiling.SwitchCodeBound
public import TDCSG.Tiling.TapDomino
public import TDCSG.Tiling.TripleCode

/-!
# Tile placements and observations

The fivefold placements, symmetry quotients and quantum observations use
Mathlib's indexed prototiles (`Rhombs`, `Marking`, `Readout`). Geometry, markings and the
observer's choice of symbols are separate inputs. The other modules treat finite codes, mechanical
words and circle patterns without tiles.
-/
