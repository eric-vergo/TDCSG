/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.OtherChords.SmallerCopies
import TDCSGFigures.Films.OtherChords.ThreeMoreChords

/-!
# The films of the chapter "Infinite orbits"

*Three more chords* and *Smaller and smaller copies*, for the orders 8, 10 and 12 (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.OtherChords

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { Field := Num8, name := "three-more-chords", scene := threeMoreChords
    caption := "The left disk is blue, the right one rust, and the short marks on their rims show how \
      they turn. A letter $a$ turns the left disk clockwise by an eighth, $b$ the right one, and \
      $a^{-1}$, $b^{-1}$ turn them back. Pieces 1 and 2 of a chord always move forward along it; all \
      others, purple, move back. The short line inside a circle shows where the ends of the chord \
      meet. The pieces of the short chord of order 12 are easier to see on its circle. In the last \
      step the point of order 10 starts at the middle of its chord, the two others at an end. The \
      number $\\varphi \\approx 1.618$ is the golden ratio. Every turn of order 8 ends at exact \
      places; how the chord bends into a circle is an illustration." },
  { Field := Num8, name := "smaller-copies", scene := smallerCopies
    caption := "Order 8 at the radius $\\sqrt{10-5\\sqrt2}$. The points $q_k$ stand at the heights \
      $4(\\sqrt2-1)^{k+1}$ above $p^*$. The box shows the small frame around $p^*$ enlarged, with \
      points and names at their usual size; its open rings stay in place, at the heights to which \
      the points come back. The blue line is the rim of the left disk with its marks; it looks \
      straighter the more it is enlarged. All places are exact, at every time of the \
      enlargement." } ]

end TDCSGFigures.Films.OtherChords
