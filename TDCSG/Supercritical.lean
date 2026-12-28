/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ActiveTripleItinerary
public import TDCSG.CriticalRadius.ActiveTripleSeven
public import TDCSG.Supercritical.ActiveCore
public import TDCSG.Supercritical.ActiveCoreDensity
public import TDCSG.Supercritical.AnnulusAngles
public import TDCSG.Supercritical.AnnulusBounds
public import TDCSG.Supercritical.AnnulusChord
public import TDCSG.Supercritical.AnnulusDensity
public import TDCSG.Supercritical.AnnulusFrontier
public import TDCSG.Supercritical.AnnulusGeometry
public import TDCSG.Supercritical.AnnulusStrict
public import TDCSG.Supercritical.AnnulusTransfer
public import TDCSG.Supercritical.AnnulusTurn
public import TDCSG.Supercritical.Basic
public import TDCSG.Supercritical.ChordGeometry
public import TDCSG.Supercritical.ContractionAngle
public import TDCSG.Supercritical.CoreTransfer
public import TDCSG.Supercritical.Density
public import TDCSG.Supercritical.Descent
public import TDCSG.Supercritical.DescentAngle
public import TDCSG.Supercritical.Domains
public import TDCSG.Supercritical.EightCoverChord
public import TDCSG.Supercritical.EightCoverExact
public import TDCSG.Supercritical.EightCoverWords
public import TDCSG.Supercritical.EqualGap
public import TDCSG.Supercritical.EqualGapLimits
public import TDCSG.Supercritical.Equality
public import TDCSG.Supercritical.Existence
public import TDCSG.Supercritical.Family
public import TDCSG.Supercritical.FamilyThresholds
public import TDCSG.Supercritical.FirstRadius
public import TDCSG.Supercritical.FiveBound
public import TDCSG.Supercritical.FiveCore
public import TDCSG.Supercritical.FiveCover
public import TDCSG.Supercritical.FiveEndpoint
public import TDCSG.Supercritical.FiveExact
public import TDCSG.Supercritical.FiveTriangle
public import TDCSG.Supercritical.FrontierChords
public import TDCSG.Supercritical.FrontierDirection
public import TDCSG.Supercritical.GoldenBridge
public import TDCSG.Supercritical.GoldenBridgeBasic
public import TDCSG.Supercritical.GoldenBridgeGeometry
public import TDCSG.Supercritical.GoldenBridgeReverse
public import TDCSG.Supercritical.GoldenBridgeRoutes
public import TDCSG.Supercritical.GoldenBridgeSharp
public import TDCSG.Supercritical.GoldenDeflation
public import TDCSG.Supercritical.GoldenDeflationSteps
public import TDCSG.Supercritical.GoldenExact
public import TDCSG.Supercritical.GoldenFrame
public import TDCSG.Supercritical.GoldenOrbit
public import TDCSG.Supercritical.Height
public import TDCSG.Supercritical.HeightAngles
public import TDCSG.Supercritical.HeightBasic
public import TDCSG.Supercritical.HeightEmbedding
public import TDCSG.Supercritical.HeightLarge
public import TDCSG.Supercritical.HeightSigns
public import TDCSG.Supercritical.HeightStep
public import TDCSG.Supercritical.LargeOverlap
public import TDCSG.Supercritical.LargeOverlapGeometry
public import TDCSG.Supercritical.LocalShifts
public import TDCSG.Supercritical.Midpoints
public import TDCSG.Supercritical.Necklace
public import TDCSG.Supercritical.Obstructions
public import TDCSG.Supercritical.OtherOrders
public import TDCSG.Supercritical.OverlapAxial
public import TDCSG.Supercritical.OverlapMono
public import TDCSG.Supercritical.OverlapReplay
public import TDCSG.Supercritical.OverlapSector
public import TDCSG.Supercritical.PolygonTrap
public import TDCSG.Supercritical.QuadraticBounds
public import TDCSG.Supercritical.QuadraticEntry
public import TDCSG.Supercritical.QuadraticLocal
public import TDCSG.Supercritical.QuadraticLower
public import TDCSG.Supercritical.QuadraticOverlap
public import TDCSG.Supercritical.SevenCover
public import TDCSG.Supercritical.SevenCoverBounds
public import TDCSG.Supercritical.SevenExact
public import TDCSG.Supercritical.SevenOrigin
public import TDCSG.Supercritical.SevenTriangle
public import TDCSG.Supercritical.SharpOverlap
public import TDCSG.Supercritical.SharpOverlapGeometry
public import TDCSG.Supercritical.SharpOverlapLimits
public import TDCSG.Supercritical.SmallHeight
public import TDCSG.Supercritical.SmallHeightGeometry
public import TDCSG.Supercritical.SmallHeightNine
public import TDCSG.Supercritical.SmallHeightWeights
public import TDCSG.Supercritical.SmallOrderAlgebraicity
public import TDCSG.Supercritical.Stability
public import TDCSG.Supercritical.TenCover
public import TDCSG.Supercritical.TenCoverArithmetic
public import TDCSG.Supercritical.TenCoverChord
public import TDCSG.Supercritical.TenCoverExact
public import TDCSG.Supercritical.Thresholds
public import TDCSG.Supercritical.TranslationContraction
public import TDCSG.Supercritical.TranslationDensity
public import TDCSG.Supercritical.Translations
public import TDCSG.Supercritical.TwelveCover
public import TDCSG.Supercritical.TwelveCoverArithmetic
public import TDCSG.Supercritical.TwelveCoverExact
public import TDCSG.Supercritical.Universal

/-!
# Beyond the critical radius

The radii at which some or every orbit is infinite or dense, for equal and for different orders. The
account is `notes/supercritical-radii.md`.
-/
