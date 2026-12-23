/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Boxed
import TDCSGFigures.Films.Centers
import TDCSGFigures.Films.Chord
import TDCSGFigures.Films.FrontAndTwoDisks
import TDCSGFigures.Films.OtherChords
import TDCSGFigures.Films.OtherWalls
import TDCSGFigures.Films.SurveyAndProof
import TDCSGFigures.Films.WallsFirst
import TDCSGFigures.Films.WallsLast
import TDCSGFigures.Films.WallsMiddle

/-!
# The films

The films of the blueprint, one module for each, in the common style `TDCSGFigures.Films.Style` and
from the exact data of `TDCSGFigures.Data.Films`. Each part of the blueprint has a list of its films
in a module of its own, and this module joins the lists. The storyboards are in
`notes/storyboards.md`. `lake exe tdcsg-film-preview` writes a page for each film.
`TDCSGFigures.FilmFigures` makes figures of the site of them.
-/

namespace TDCSGFigures.Films

/-- The films, in the order of the chapters. -/
def films : List Film :=
  FrontAndTwoDisks.films ++ Chord.films ++ Centers.films ++ WallsFirst.films ++
    WallsMiddle.films ++ WallsLast.films ++ Boxed.films ++ OtherChords.films ++
    OtherWalls.films ++ SurveyAndProof.films

end TDCSGFigures.Films
