/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.OtherWalls.OneWall

/-!
# The films of the chapter "Walls again"

*One wall per direction*, for the orders 8, 10 and 12 (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.OtherWalls

open PILean.Exact

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { Field := QSqrt 2, name := "one-wall", scene := OneWall.oneWall
    caption := "Above, the window at $r = 1.71$, with the walk from the point $0.854\\,i$ for turns by an \
      eighth. Bold steps are stairs. The midpoint of a stair up from a floor lies on one of the \
      horizontal lines of that floor, and the strip has the height of the chapter's example. The \
      caps are only $0.002$ deep and are drawn deeper, and also \
      wider except in the last three steps. Below, the floors, with the walker under its \
      place in the window; when all places are shown, they stand on \
      their counted floors. The next wall below is floor $-577$. The last \
      two steps end at a radius less than $10^{-8}$ below the critical one." } ]

end TDCSGFigures.Films.OtherWalls
