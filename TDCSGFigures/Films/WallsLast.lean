/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.WallsLast.NoWallsLeft
import TDCSGFigures.Films.WallsLast.WallsKeepComing

/-!
# The films of the last part of the chapter "Walls"

*Walls keep coming* (4.6 of the storyboards) and *No walls left* (4.7).
-/

namespace TDCSGFigures.Films.WallsLast

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "walls-keep-coming", scene := wallsKeepComing
    caption := "The counter $n_0$ at $r = 1.8$, for one point. The line through the middle of the \
      window is rolled up on a circle that is one spacing around, and drawn larger. A floor is a \
      wall exactly when its mark is in the green arc. Which floors are walls is computed exactly; \
      the pictures while the line rolls up are an illustration. The bound of 8 floors is for \
      $r = 1.8$ and is argued on paper, not in Lean. Every radius below the critical one has \
      such a bound." },
  { name := "no-walls-left", scene := noWallsLeft
    caption := "The counter $n_2$ of the walk that met a wall, on the same circle. The marks of \
      the floors stay, and only the radius grows. The round inset enlarges the top of the circle. \
      Which floors are walls is computed exactly. The last two pictures are drawn at a radius less \
      than $10^{-9}$ below the critical one, and the circle unrolls as an illustration." } ]

end TDCSGFigures.Films.WallsLast
