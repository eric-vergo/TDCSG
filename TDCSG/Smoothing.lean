/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.CollarTransport
public import TDCSG.Smoothing.CollarTransportPulse
public import TDCSG.Smoothing.DeletedResonance
public import TDCSG.Smoothing.DetunedLoss
public import TDCSG.Smoothing.DriftBands
public import TDCSG.Smoothing.DriftIndices
public import TDCSG.Smoothing.DriftSurvivors
public import TDCSG.Smoothing.DriftTwoSharp
public import TDCSG.Smoothing.DriftTwoWindows
public import TDCSG.Smoothing.DriftWindowSharp
public import TDCSG.Smoothing.EdgeRecovery
public import TDCSG.Smoothing.EscapeProfiles
public import TDCSG.Smoothing.FourierOrbit
public import TDCSG.Smoothing.HorseshoeLimit
public import TDCSG.Smoothing.InvariantProfiles
public import TDCSG.Smoothing.OuterEntryLogistic
public import TDCSG.Smoothing.OuterEntryPulse
public import TDCSG.Smoothing.Profiles
public import TDCSG.Smoothing.RandomExtremes
public import TDCSG.Smoothing.RandomTwistProfiles
public import TDCSG.Smoothing.RandomTwistWords
public import TDCSG.Smoothing.RegisteredPeriod
public import TDCSG.Smoothing.RimCentered
public import TDCSG.Smoothing.RimDeletion
public import TDCSG.Smoothing.RimPeriodic
public import TDCSG.Smoothing.RimResolution
public import TDCSG.Smoothing.RimScale
public import TDCSG.Smoothing.RimShift
public import TDCSG.Smoothing.RimShiftUpper
public import TDCSG.Smoothing.RimTraceEntropy
public import TDCSG.Smoothing.SeparationProfiles
public import TDCSG.Smoothing.SharedCost
public import TDCSG.Smoothing.SigmoidAccess
public import TDCSG.Smoothing.SigmoidPoles
public import TDCSG.Smoothing.SigmoidSweepDensity
public import TDCSG.Smoothing.SignedCapBounds
public import TDCSG.Smoothing.SignedCapReadout
public import TDCSG.Smoothing.SignedCapThreshold
public import TDCSG.Smoothing.SlowResonance
public import TDCSG.Smoothing.SquareExtension
public import TDCSG.Smoothing.SquareLift
public import TDCSG.Smoothing.SwitchGrowth
public import TDCSG.Smoothing.TangentRecords
public import TDCSG.Smoothing.TupleTorusMotion
public import TDCSG.Smoothing.Tuples
public import TDCSG.Smoothing.TwistCrossover
public import TDCSG.Smoothing.TwistCrossoverKernel

/-!
# Dynamics of radial twists

Turns about two centers whose angle depends on the distance from the center: forward orbits,
invariant measures, separation by common words, density of tuples and symbolic dynamics. Also what
can be read from such a motion: codes on the rim that survive a deletion, the period and order of
calibrated flags, readings lost or taken with a drift, and caps with signed potentials. The account
is `notes/smoothing.md`; the rim codes are in `notes/proofs/rim-deletion.md`.
-/
