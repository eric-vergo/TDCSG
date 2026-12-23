/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Fable 5.2
-/
import TDCSGFigures.Data
import TDCSGFigures.Style
import TDCSGFigures.Front
import TDCSGFigures.Data.Early
import TDCSGFigures.Data.RunningExamples
import TDCSGFigures.Data.Films.Appendix
import TDCSGFigures.Data.Films.Box
import TDCSGFigures.Data.Films.Centers
import TDCSGFigures.Data.Films.Chord
import TDCSGFigures.Data.Films.Common
import TDCSGFigures.Data.Films.Front
import TDCSGFigures.Data.Films.OtherChords
import TDCSGFigures.Data.Films.OtherWalls
import TDCSGFigures.Data.Films.Proof
import TDCSGFigures.Data.Films.Survey
import TDCSGFigures.Data.Films.TwoDisks
import TDCSGFigures.Data.Films.Walls
import TDCSGFigures.FilmFigures
import TDCSGFigures.Films
import TDCSGFigures.Compound
import TDCSGFigures.TwoDisks
import TDCSGFigures.Parts
import TDCSGFigures.Chord
import TDCSGFigures.OtherOrders
import TDCSGFigures.Lift
import TDCSGFigures.FramePair
import TDCSGFigures.FramePairMotion
import TDCSGFigures.Levels
import TDCSGFigures.Confinement
import TDCSGFigures.ProofDiagrams
import TDCSGFigures.OrbitLoop

/-!
# The figures of the blueprint

Every figure of the site is the value of a declaration with the attribute `@[figure]`, drawn by
PILean from exact data (`TDCSGFigures.Data`, `TDCSGFigures.Data.Early`,
`TDCSGFigures.Data.PartTwo`, `TDCSGFigures.Data.Frames`) in the house style
(`TDCSGFigures.Style`), one module per subject: `TDCSGFigures.OrbitLoop` for the orbit of zero as
the radius grows, `TDCSGFigures.Compound` for one ball and for disjoint balls,
`TDCSGFigures.TwoDisks` for the moves of the two disks, `TDCSGFigures.Parts` for the radius line,
`TDCSGFigures.Front` and `TDCSGFigures.Chord` for the critical chord and its three words,
`TDCSGFigures.Lift` for the walk of the centers, `TDCSGFigures.Levels` for the walls, `TDCSGFigures.Confinement` for the box, and `TDCSGFigures.OtherOrders` for the orders
8, 10 and 12.
`TDCSGFigures.ProofDiagrams` draws the interval exchange, the coordinate bounds and the
classification at the critical radius. `TDCSGFigures.FramePair` holds the key figures of the two
frames of the walk of the centers, and `TDCSGFigures.FramePairMotion` animates them as two panels on
one clock (`TDCSGFigures.Lift.framePair`, an animation of the site). `TDCSGFigures.Data.Moves` holds
the exact moves of the other animations and their exact arrival check. An animation that replaced a
figure with a linked theorem ends on that figure and keeps the theorem; the others are marked
`@[figure illustration]`, and the data of the key frames of all of them are stated on the page of
the figures' theorems. The files `TDCSGFigures.Data.Films.*` hold the exact data of
the films, one file for each chapter, with the facts of their captions as theorems, and
`TDCSGFigures.Films` the films, which `TDCSGFigures.FilmFigures` makes figures of the site. The library
needs neither Mathlib nor Verso. The specification theorem `<name>_spec` of each figure, which
writes out what it draws, is stated and proved on the blueprint's page of the figures' theorems,
`TDCSGFigureTheorems`, and attached to the figure there.
-/
