/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Style
import TDCSGFigures.Films.Walls.TipAndLine
import TDCSGFigures.Films.Walls.WalkMeetsWall

/-!
# The films

The films of the blueprint, one module for each, in the common style `TDCSGFigures.Films.Style` and
from the exact data of `TDCSGFigures.Data.Films`. The storyboards are in `notes/storyboards.md`.
`lake exe tdcsg-film-preview` writes a page for each film. `TDCSGFigures.FilmFigures` makes figures of
the site of them.
-/

namespace TDCSGFigures.Films

/-- A film with the caption that stands under it, beside those of its steps. -/
structure Film where
  /-- The name of its files. -/
  name : String
  /-- The film. -/
  scene : PILean.Scene Num
  /-- What the picture shows and what its marks mean. -/
  caption : String

/-- The films, in the order of the chapters. -/
def films : List Film := [
  { name := "tip-and-line", scene := Walls.tipAndLine
    caption := "The window, centered at the point we follow, with a right center (square). A full \
      step ends in the window, a dashed one outside. The second circle is the window moved back by \
      the slanted step, and the two circles share the lens. The round inset enlarges the tip of the \
      lens and the edge of the window below it; green is the part of the window beyond \
      the line. The last picture is drawn at a radius less than $10^{-9}$ below the critical one." },
  { name := "walk-meets-wall", scene := Walls.walkMeetsWall
    caption := "Above, the window turned so that the direction we watch points right, at $r = 2.13$. \
      The midpoint of a stair up from a floor lies on one of the vertical lines of that floor. The \
      strip holds the midpoints of ordinary stairs; the dark line in the inset is the last place at \
      which a stair fits in the window. Below, the floors of the counter $n_2$, with \
      each center under its place in the window. A disk is a left center, a square a right one." } ]

end TDCSGFigures.Films
