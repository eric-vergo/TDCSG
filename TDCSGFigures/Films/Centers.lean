/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.Centers.HoldThePoint
import TDCSGFigures.Films.Centers.NearIsNotEnough

/-!
# The films of the chapter "Following the centers"

*Hold the point, move the disks* and *Near is not enough* (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.Centers

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "hold-the-point", scene := holdThePoint
    caption := "The ten turns $b\\,b\\,a\\,a\\,a\\,a\\,a\\,b\\,b\\,b$ of the point $z = 0.86$ at \
      $r = 2.13$, both pictures at half scale. Above, the disks stay and the point turns. Below, \
      the point stays and the centers move. A blue dot is a left center, a rust square a right \
      one, an open ring a place outside the window. The line from the center of a disk to its \
      edge only shows how the disk turns, and the gold line is the path of the point. Each $b$ is \
      two steps of the walk below, in to the middle and out again; the five $a$ bring the right \
      center back to where it was. The two dots on the right are just inside the window: at \
      distance 1.057 from the point, against 1.065. The places at the steps are exact." },
  { name := "near-is-not-enough", scene := nearIsNotEnough
    caption := "Walks of steps of length 1, forward and backward in turn, each with its five \
      counters. A dot is a left center, a square a right one. The places at the steps are exact, \
      and the distances are rounded. In the last two steps the picture \
      is enlarged about 11 times, and then about 4 times more. That \
      the places go on in this way for ever is proved on paper, in the text." } ]

end TDCSGFigures.Films.Centers
