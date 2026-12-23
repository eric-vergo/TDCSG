/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Boxed.Room
import TDCSGFigures.Films.Boxed.TheBox
import TDCSGFigures.Films.Film

/-!
# The films of the chapter "Boxed in"

*Running out of room* and *The box* (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.Boxed

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "running-out-of-room", scene := Room.runningOutOfRoom
    caption := "At the left the window at $r = 2.13$ for the point $z = -0.6$, turned so that a step \
      that raises the third counter $n_2$ goes straight up. A disk is a left center, a square a right \
      one; a dashed step ends outside the window. At the right the five counters, each on its floors. \
      A green line is a wall, and the pale band over it stands for the stairs up from its floor. The \
      last steps show for each counter the nearest wall, as defined in Chapter 4, on either side of \
      the floors it takes; for $n_0$ that is floor $2$. The heights of the floors are a choice of \
      the drawing. Everything else is computed exactly." },
  { name := "the-box", scene := TheBox.theBox
    caption := "The point $z = 0$. First a walk at $r = 2.1317$, $265$ steps and one step back: the \
      line shows the floor of the counter $n_2$ after each step. A green line is a wall, \
      and the pale band over it stands for \
      the stairs up from its floor, the only ones that cross the wall: so the walk gets down to the \
      line of the lower wall and one floor above the line of the upper one. Then the same point at \
      $r = 1.95$, with its window and all five counters. For each counter the picture shows the \
      nearest wall at floor $-3$ or below and the nearest at floor $3$ or above, as in the proof; \
      $n_1$ and $n_4$ have one more wall, at floor $2$. The lines of the $18$ centers share many of \
      their pieces. The walls depend on the point, but for each \
      radius below the critical one a single bound on the floors serves every point (proved in Lean). \
      The walk, the walls and the centers are computed exactly; while the line of the walk is \
      drawn, the mark glides straight ahead." } ]

end TDCSGFigures.Films.Boxed
