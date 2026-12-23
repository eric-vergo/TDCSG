/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import PILean.Trust.Attr
import TDCSGFigures.Films

/-!
# The films as figures of the site

Each film that a page of the site shows is here a figure of PILean, an illustration, and is listed
in `siteFilms`, from which `lake exe tdcsg-motion-out` writes what the browser checks expect.

The attribute stands here and not beside the films, because the films are drawn in compiled code:
Lake compiles the library `TDCSGFigures.Films` to a shared library, and PILean's module of the
attribute cannot be loaded with it. No module in or below `TDCSGFigures.Films` may import
`PILean.Trust.Attr`.
-/

namespace TDCSGFigures.FilmFigures

open TDCSGFigures.Films

/-- The film `TDCSGFigures.Films.Walls.tipAndLine`. -/
@[figure illustration]
def tipAndLine : SiteFilm := filmFigure "tip-and-line" Walls.tipAndLine

/-- The film `TDCSGFigures.Films.Walls.walkMeetsWall`. -/
@[figure illustration]
def walkMeetsWall : SiteFilm := filmFigure "walk-meets-wall" Walls.walkMeetsWall

/-- The films of the site, each with the name of its declaration in this module, which names its
files in the site. -/
def siteFilms : List (String × SiteFilm) :=
  [ ("tipAndLine", tipAndLine),
    ("walkMeetsWall", walkMeetsWall) ]

end TDCSGFigures.FilmFigures
