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

/-- The film `one-more-place`. -/
@[figure illustration]
def oneMorePlace : SiteFilm := filmFigure "one-more-place" Front.onePlaceMore

/-- The film `building-a-move`. -/
@[figure illustration]
def buildingAMove : SiteFilm := filmFigure "building-a-move" TwoDisks.buildingAMove

/-- The film `cut-slide-repeat`. -/
@[figure illustration]
def cutSlideRepeat : SiteFilm := filmFigure "cut-slide-repeat" Chord.cutSlideRepeat

/-- The film `word-1`. -/
@[figure illustration]
def word1 : SiteFilm := filmFigure "word-1" (Chord.oneWord 1)

/-- The film `word-2`. -/
@[figure illustration]
def word2 : SiteFilm := filmFigure "word-2" (Chord.oneWord 2)

/-- The film `word-3`. -/
@[figure illustration]
def word3 : SiteFilm := filmFigure "word-3" (Chord.oneWord 3)

/-- The film `smaller-disks`. -/
@[figure illustration]
def smallerDisks : SiteFilm := filmFigure "smaller-disks" Chord.smallerDisks

/-- The film `hold-the-point`. -/
@[figure illustration]
def holdThePoint : SiteFilm := filmFigure "hold-the-point" Centers.holdThePoint

/-- The film `near-is-not-enough`. -/
@[figure illustration]
def nearIsNotEnough : SiteFilm := filmFigure "near-is-not-enough" Centers.nearIsNotEnough

/-- The film `a-dead-end`. -/
@[figure illustration]
def aDeadEnd : SiteFilm := filmFigure "a-dead-end" WallsFirst.aDeadEnd

/-- The film `floors-and-stairs`. -/
@[figure illustration]
def floorsAndStairs : SiteFilm := filmFigure "floors-and-stairs" WallsFirst.floorsAndStairs

/-- The film `where-stairs-stand`. -/
@[figure illustration]
def whereStairsStand : SiteFilm := filmFigure "where-stairs-stand" WallsFirst.whereStairsStand

/-- The film `tip-and-line`. -/
@[figure illustration]
def tipAndLine : SiteFilm := filmFigure "tip-and-line" Walls.tipAndLine

/-- The film `walk-meets-wall`. -/
@[figure illustration]
def walkMeetsWall : SiteFilm := filmFigure "walk-meets-wall" Walls.walkMeetsWall

/-- The film `walls-keep-coming`. -/
@[figure illustration]
def wallsKeepComing : SiteFilm := filmFigure "walls-keep-coming" WallsLast.wallsKeepComing

/-- The film `no-walls-left`. -/
@[figure illustration]
def noWallsLeft : SiteFilm := filmFigure "no-walls-left" WallsLast.noWallsLeft

/-- The film `running-out-of-room`. -/
@[figure illustration]
def runningOutOfRoom : SiteFilm := filmFigure "running-out-of-room" Boxed.Room.runningOutOfRoom

/-- The film `the-box`. -/
@[figure illustration]
def theBox : SiteFilm := filmFigure "the-box" Boxed.TheBox.theBox

/-- The film `three-more-chords`. -/
@[figure illustration]
def threeMoreChords : SiteFilm := filmFigure "three-more-chords" OtherChords.threeMoreChords

/-- The film `smaller-copies`. -/
@[figure illustration]
def smallerCopies : SiteFilm := filmFigure "smaller-copies" OtherChords.smallerCopies

/-- The film `one-wall`. -/
@[figure illustration]
def oneWall : SiteFilm := filmFigure "one-wall" OneWall.oneWall

/-- The film `critical-map`. -/
@[figure illustration]
def criticalMap : SiteFilm := filmFigure "critical-map" SurveyAndProof.criticalMap

/-- The film `sentence-to-proof`. -/
@[figure illustration]
def sentenceToProof : SiteFilm := filmFigure "sentence-to-proof" SurveyAndProof.sentenceToProof

/-- The films of the site, each with the name of its declaration in this module, which names its
files in the site. -/
def siteFilms : List (String × SiteFilm) :=
  [ ("oneMorePlace", oneMorePlace),
    ("buildingAMove", buildingAMove),
    ("cutSlideRepeat", cutSlideRepeat),
    ("word1", word1),
    ("word2", word2),
    ("word3", word3),
    ("smallerDisks", smallerDisks),
    ("holdThePoint", holdThePoint),
    ("nearIsNotEnough", nearIsNotEnough),
    ("aDeadEnd", aDeadEnd),
    ("floorsAndStairs", floorsAndStairs),
    ("whereStairsStand", whereStairsStand),
    ("tipAndLine", tipAndLine),
    ("walkMeetsWall", walkMeetsWall),
    ("wallsKeepComing", wallsKeepComing),
    ("noWallsLeft", noWallsLeft),
    ("runningOutOfRoom", runningOutOfRoom),
    ("theBox", theBox),
    ("threeMoreChords", threeMoreChords),
    ("smallerCopies", smallerCopies),
    ("oneWall", oneWall),
    ("criticalMap", criticalMap),
    ("sentenceToProof", sentenceToProof) ]

end TDCSGFigures.FilmFigures
