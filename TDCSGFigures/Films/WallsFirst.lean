/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.WallsFirst.DeadEnd
import TDCSGFigures.Films.WallsFirst.FloorsAndStairs
import TDCSGFigures.Films.WallsFirst.WhereStairsStand

/-!
# The films of the first part of the chapter "Walls"

*A dead end* (4.1 of the storyboards), *Floors and stairs* (4.2) and *Where the stairs stand* (4.3).
-/

namespace TDCSGFigures.Films.WallsFirst

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "a-dead-end", scene := aDeadEnd
    caption := "The window at $r = 2.13$, centered at $x = 0.93$, with the six centers of the \
      walk. A disk is a left center, a square a right one. The filled point with a halo is the \
      walker. A dashed step ends outside the window, at an open ring. The round inset enlarges the \
      place where the walker stands: it is $0.0076$ inside the rim. \
      The other four outer centers are dead ends too; we follow this one." },
  { name := "floors-and-stairs", scene := floorsAndStairs
    caption := "The six centers in the window, each with its counter $n_2$, and the same centers \
      sorted by it. The places on the two shelves, and the bent steps there, are a choice of \
      the drawing; only the floor of a center has a meaning." },
  { name := "where-stairs-stand", scene := whereStairsStand
    caption := "The window at $r = 2.13$, centered at $x = 0.93$, turned so that the arrow \
      $\\zeta^2$ points right. A stair goes from a left center (disk) to a right center (square), \
      and its midpoint is marked. The stairs that appear are some of infinitely many; most of them \
      do not fit in the window. From one floor to the next, each line really moves by one whole \
      spacing more than the picture shows, which gives the same set of lines. The last picture \
      shows a part of the lines of each floor, one floor above the other, with the window's center \
      on the dashed line." } ]

end TDCSGFigures.Films.WallsFirst
