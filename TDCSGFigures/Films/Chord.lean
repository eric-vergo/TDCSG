/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Film
import TDCSGFigures.Films.Chord.CutSlideRepeat
import TDCSGFigures.Films.Chord.OneWord
import TDCSGFigures.Films.Chord.SmallerDisks

/-!
# The films of the chapter "The chord that never repeats"

*Cut, slide, repeat* and the smaller films of chapter 2 (`notes/storyboards.md`).
-/

namespace TDCSGFigures.Films.Chord

/-- The caption of the film of the word `i`. -/
def wordCaption (i : Nat) : String :=
  let word := String.join ((Early.wordPiece i).1.map fun l => ((letterTex l).drop 1 |>.dropEnd 1).toString)
  s!"Word {i}, ${word}$, on piece {i} of the chord, at the critical radius. The disk that turns is \
    tinted and shows five spokes. The thin line is the chord with its three pieces, the thick one \
    the copy that is carried. A point marks an end that lies exactly on the rim of the disk that \
    turns next. All turns are exact."

/-- The films of this part, in the order of the page. -/
def films : List Film := [
  { name := "cut-slide-repeat", scene := cutSlideRepeat
    caption := "The two disks at the critical radius $R = \\sqrt{3+\\varphi}$ and the chord with its \
      three pieces: thin where they start, thick where the turns carry them. The disk that turns is \
      tinted and shows five spokes. In the rows and circles, a piece keeps its color and its number; \
      the short line marks where the ends of the chord are joined. The turns, the exchange and the \
      marks are exact. The bending of the chord is an illustration, and the circles are not to the \
      scale of the chord." },
  { name := "word-1", scene := oneWord 1, caption := wordCaption 1 },
  { name := "word-2", scene := oneWord 2, caption := wordCaption 2 },
  { name := "word-3", scene := oneWord 3, caption := wordCaption 3 },
  { name := "smaller-disks", scene := smallerDisks
    caption := "The pieces are torn at $r = 2.05$, where the lost parts are easy to see. The same turns \
      miss a part of their piece at every radius from $1.992$ up to the critical one, but not at that \
      one. The last steps show the chord alone at $r = 2.13$, turned level and enlarged; the shaded \
      parts are missed by a turn of their word. The point is drawn on half circles from place to \
      place, which is a choice of the drawing. This shows that these three words fail, not that the \
      group is finite: the next chapters prove that." } ]

end TDCSGFigures.Films.Chord
