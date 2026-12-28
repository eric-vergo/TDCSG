/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.AdaptiveProfile
public import TDCSG.Tensor.CapacitySynthesis
public import TDCSG.Tensor.CensoredSweepGolden
public import TDCSG.Tensor.Clearance
public import TDCSG.Tensor.ClearanceLower
public import TDCSG.Tensor.Code
public import TDCSG.Tensor.CrossingPower
public import TDCSG.Tensor.Cut
public import TDCSG.Tensor.CutDiscrepancy
public import TDCSG.Tensor.CutSynthesis
public import TDCSG.Tensor.CutSynthesisRank
public import TDCSG.Tensor.CutWidth
public import TDCSG.Tensor.FiniteSwitch
public import TDCSG.Tensor.Gaussian
public import TDCSG.Tensor.GaussianCode
public import TDCSG.Tensor.GaussianCut
public import TDCSG.Tensor.GaussianPolar
public import TDCSG.Tensor.GaussianThreshold
public import TDCSG.Tensor.GrowthGrid
public import TDCSG.Tensor.GrowthHalf
public import TDCSG.Tensor.GrowthSynthesis
public import TDCSG.Tensor.GrowthUpper
public import TDCSG.Tensor.Hexagon
public import TDCSG.Tensor.HexagonVertices
public import TDCSG.Tensor.HexagonWidth
public import TDCSG.Tensor.Laminar
public import TDCSG.Tensor.LaminarCrossing
public import TDCSG.Tensor.LaminarExamples
public import TDCSG.Tensor.LaminarFieldExamples
public import TDCSG.Tensor.LaminarPower
public import TDCSG.Tensor.LaminarPowerBound
public import TDCSG.Tensor.LaminarPowerDimension
public import TDCSG.Tensor.LaminarPowerGrid
public import TDCSG.Tensor.LaminarPowerMass
public import TDCSG.Tensor.LaminarPowerPrice
public import TDCSG.Tensor.LaminarPowerProjector
public import TDCSG.Tensor.LaminarPowerRank
public import TDCSG.Tensor.LaminarPowerSlots
public import TDCSG.Tensor.LaminarPowerTrace
public import TDCSG.Tensor.LaminarPowerTriangle
public import TDCSG.Tensor.LaminarSparse
public import TDCSG.Tensor.MinorEnergy
public import TDCSG.Tensor.MinorExistence
public import TDCSG.Tensor.MinorGrid
public import TDCSG.Tensor.MinorKernel
public import TDCSG.Tensor.MinorUpper
public import TDCSG.Tensor.MovableCut
public import TDCSG.Tensor.OffLine
public import TDCSG.Tensor.Orbit
public import TDCSG.Tensor.OrbitCrossing
public import TDCSG.Tensor.OrbitCrossingControl
public import TDCSG.Tensor.OrbitDisk
public import TDCSG.Tensor.OrbitSweep
public import TDCSG.Tensor.OrbitWeight
public import TDCSG.Tensor.Perimeter
public import TDCSG.Tensor.Phase
public import TDCSG.Tensor.PhaseTaylor
public import TDCSG.Tensor.PolygonCut
public import TDCSG.Tensor.RankGapsDesign
public import TDCSG.Tensor.RankQutrit
public import TDCSG.Tensor.RobustCut
public import TDCSG.Tensor.RobustIdentity
public import TDCSG.Tensor.RobustLimit
public import TDCSG.Tensor.RobustWire
public import TDCSG.Tensor.SeparatedMasks
public import TDCSG.Tensor.Shared
public import TDCSG.Tensor.SharedBlocks
public import TDCSG.Tensor.SharedEnergy
public import TDCSG.Tensor.SharedLimit
public import TDCSG.Tensor.SharedRestriction
public import TDCSG.Tensor.SharedSum
public import TDCSG.Tensor.Spectral
public import TDCSG.Tensor.SpectralFailure
public import TDCSG.Tensor.SpectralMatrix
public import TDCSG.Tensor.SpectralOperations
public import TDCSG.Tensor.SpectralSum
public import TDCSG.Tensor.Stadium
public import TDCSG.Tensor.StadiumWidth
public import TDCSG.Tensor.StripLabels
public import TDCSG.Tensor.StripRecovery
public import TDCSG.Tensor.SwitchSynthesis
public import TDCSG.Tensor.Taylor

/-!
# Tensors of finite orbit windows

Tensors built from the points of a finite window, and from where one turn sends them or which of
them share an orbit; their ranks across cuts, and codes made from them. The accounts are
`notes/orbit-tensors.md` and `notes/continuation-tensors.md`.
-/
