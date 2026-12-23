/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.FrontAndTwoDisks.BuildingAMove
import TDCSGFigures.Films.FrontAndTwoDisks.OneMorePlace

/-!
# The films of the front page and the chapter "Two disks"

*One more place* and *Building a word, one turn at a time* (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.FrontAndTwoDisks

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "one-more-place", scene := Front.onePlaceMore
    caption := "The places of the point $0$, the middle of the picture. New places are ochre; \
      earlier ones have the color of the text. At the first four radii all places are drawn, computed \
      exactly. At the last one, the critical radius, only the first of infinitely many are drawn, 2375 \
      in all; the number above the disks counts what is drawn until then. The line of radii below \
      shows the finite part thin and the infinite part thick, with the critical radius in the \
      infinite part." },
  { name := "building-a-move", scene := TwoDisks.buildingAMove
    caption := "Two disks of the radius $2.13$ and the point $0.86$. A disk is shown with spokes while \
      it turns; the point rides in the dark sector. An open ring marks its start. The square inset \
      enlarges the neighborhood of the right center. A letter in parentheses finds the point \
      outside its disk. The last step plays the same word on the point $0$, an open \
      ring, and writes it in a second row." } ]

end TDCSGFigures.Films.FrontAndTwoDisks
