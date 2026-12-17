/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import PILeanVerso
import TDCSGFigureTheorems

/-! # The table of the site's figures -/

-- The table classifies the linked theorem of every figure again.
set_option maxHeartbeats 4000000 in
/-- The figures of the site with the source and the theorems their pages show. The generator runs
interpreted, so it must import this table from a compiled module: the initializer of this module
registers the table, and PILean refuses the page data of a table that is not registered. -/
def TDCSGBlueprint.figureTable : PILeanVerso.SiteFigures := site_figures%
