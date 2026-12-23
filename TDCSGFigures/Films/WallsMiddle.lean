/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.Walls.TipAndLine
import TDCSGFigures.Films.Walls.WalkMeetsWall

/-!
# The two films in the middle of the chapter "Walls"

*The tip and the line* (4.4 of the storyboards) and *The walk meets a wall* (4.5).
-/

namespace TDCSGFigures.Films.WallsMiddle

/-- The films of this part, in the order of the page. -/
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

end TDCSGFigures.Films.WallsMiddle
