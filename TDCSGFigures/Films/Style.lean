/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import PILean.Trust.SceneFigure
import TDCSGFigures.Style
import TDCSGFigures.Data.Films.Common

/-!
# The common style of the films

Every film of the blueprint is a `PILean.Scene` over one field of numbers, drawn with the two themes
of this file and made of the pieces below, so that an object looks the same in every chapter: the
left disk, left centers and their labels are blue and round, the right ones are rust and square, the
lens is violet, the window is a dark slate circle, walls are bluish green, and what the reader's eye
is to follow is ochre.

**The page.** The page of a film is white in the light theme and has the color of the site's page in
the dark one. The site blends its pictures with its page (`blueprint/book.css`), so that a film lies
on cream paper, or on its dark twin, without an edge.

**The size.** A film is `filmWidth` points wide, which is 520 pixels, and is scaled down as a whole on
a smaller screen. Its height is a whole number of pixels (`filmFrame`). Its text is large enough to be
read at 340 pixels. A picture has few words: what a step shows is said by its caption under the
picture.

**The numbers.** `Num` is the real field of the regular pentagon. It holds `√5`, the coordinates of
all points of `ℤ[ζ₅]` and all turns by fifths, so a film draws these exactly. A square root that
the field does not hold is replaced by a rational number less than `2⁻²⁴` below it (`sqrtNear`).

**The timing.** A film is a list of steps (`beat`). A step waits for a moment, so that its caption is
seen before anything moves, plays its clips, and rests before its pause point; it lasts at least as
long as its caption takes to read.

## Main definitions

* `Num`, `num`, `ofSqrt5`, `arrow5`, `place`, `middle`, `sqrtNear`: numbers and points.
* `tracking`, `showing`: elements that follow tracked values.
* `filmLight`, `filmDark`, `filmOptions`: the two themes.
* `SiteFilm`, `filmFigure`: a film as a figure of the site.
* `windowCircle`, `leftCenter`, `rightCenter`, `openEnd`, `stepLine`, `region`, `point`, `tag`: the cast.
* `Magnifier`, `magnified`: a part of the picture enlarged in a round inset.
* `filmWidth`, `filmFrame`: the size.
* `beat`, `moveTime`, `showTime`, `withPoster`: the timing and the still.
-/

namespace TDCSGFigures.Films

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene

/-! ### Numbers and points -/

/-- The numbers of the films: the real field of the regular pentagon. -/
abbrev Num := PolygonField 5

/-- A point or a vector of the plane of a film. -/
abbrev Pt := Num × Num

/-- A rational number. -/
def num (q : Rat) : Num := .ofRat q

/-- A rational number less than `2⁻¹⁰⁰` from the number `2 cos 18°` that generates the field. -/
def generatorNear : Rat := (⟨[0, 1]⟩ : Num).near 100

/-- The floating-point value of a number, for the writer of the pictures: the polynomial of the
number at `generatorNear`. The instance of PILean finds the generator again for every number, which
takes most of the time of a film. Which steps stay and which lines fall in a strip is decided with
the exact numbers, not with these. -/
instance (priority := high) instApproxNum : Approx Num :=
  ⟨fun x => toFloat (x.coeffs.foldr (fun a v => a + v * generatorNear) 0)⟩

/-- `√5 = 1 + 4 cos 72°`. -/
def root5 : Num := num 1 + num 4 * .cos 4

/-- A number of `ℚ(√5)`. -/
def ofSqrt5 (q : QSqrt5) : Num := num q.a + num q.b * root5

/-- The arrow `ζʲ`, a vector of length one. -/
def arrow5 (j : Nat) : Pt := vertex 5 j

/-- The point of the plane that the number `z` of `ℚ(ζ₅)` is. -/
def place (z : ZetaFrac) : Pt := vsmul (num (1 / z.den)) z.num.toReal

/-- The point with the rational coordinates `x` and `y`. -/
def spot (x y : Rat) : Pt := (num x, num y)

/-- The point `0` of the plane of a film. -/
def middle : Pt := spot 0 0

/-- A rational number at most `√q` and less than `2⁻²⁴` below it, for `q ≥ 0`. -/
def sqrtNear (q : Rat) : Rat :=
  (natSqrt (q * 4 ^ 24).floor.toNat : Rat) / 2 ^ 24

/-- What follows tracked values, with the values on their way between two keys rounded to multiples of
`2⁻²⁰`, which is far less than a pixel. The rate of a move gives fractions with many digits there, and
each digit makes the exact numbers of a picture slower to draw. The values at the keys stay as they
are, as long as their denominators are at most `2³²`. -/
def tracking (f : (String → Rat) → Elem Num) (v : String → Rat) : Elem Num :=
  f fun name =>
    let q := v name
    if q.den ≤ 2 ^ 32 then q else (q * 2 ^ 20).floor / 2 ^ 20

/-- The elements `es` as one group with the opacity `o`. What follows tracked values comes and goes by
a tracked value of its own, given here, and not by a clip that acts on it: for every clip on such an
element PILean computes everything that follows tracked values once more, at every time it looks. -/
def showing (o : Rat) (es : List (Elem Num)) : Elem Num := scope es |>.groupOpacity o

/-! ### The themes -/

/-- The role of what the eye is to follow: a line in the strip, the trail of a walker. -/
def focusRole : String := "focus"

/-- The role of small words that only help. They are darker than the faint lines, so that their
contrast to the page is more than 4.5. -/
def quietRole : String := "quiet"

/-- The colors of the films with their light and dark values: those of the figures, and the colors of
`focusRole` and `quietRole`. -/
def filmRoles : Array PlaneRole :=
  roles ++ partTwoRoles ++ #[⟨focusRole, ⟨146, 98, 0, 255⟩, ⟨235, 190, 92, 255⟩⟩,
    ⟨quietRole, ⟨95, 88, 78, 255⟩, ⟨181, 173, 159, 255⟩⟩]

/-- The ink of a named role. -/
def ink (role : String) : Ink := .role (.named role)

/-- The light theme: ink on a white page, which the site turns into its cream paper. -/
def filmLight : Theme :=
  { ink := ⟨38, 35, 31, 255⟩, faint := ⟨138, 131, 120, 255⟩, page := ⟨255, 255, 255, 255⟩
    named := filmRoles.toList.map fun r => (r.name, r.light)
    lineWidth := 6 / 5, textSize := 13, dotRadius := 3, tint := 17 / 100
    dashes := [3, 5 / 2], labelDistance := 4 }

/-- The dark theme: the same picture in light ink on the site's dark page. -/
def filmDark : Theme :=
  { filmLight with
    ink := ⟨236, 230, 218, 255⟩, faint := ⟨140, 133, 122, 255⟩, page := ⟨31, 29, 28, 255⟩
    named := filmRoles.toList.map fun r => (r.name, r.dark) }

/-- The options with which the film `s` is written. The unit of the themes is the length of a unit of
the film's plane, so that a point of the style is a point of the page. -/
def filmOptions (idPrefix : String) (s : Scene Num) : WebOptions :=
  let unit := s.width / (s.frame.aspect * s.frame.height)
  { light := { filmLight with unit }, dark := { filmDark with unit }, idPrefix }

/-- A film as a figure of the site. The files are those of PILean's `Trust.SceneFigure`, drawn once
for a run of the generator: PILean asks a figure for its files again and again, also when it only
wants to know its standing, and drawing a film takes minutes. -/
structure SiteFilm where
  /-- The film with its options. -/
  figure : Trust.SceneFigure Num
  /-- Its files, drawn when they are first asked for. -/
  files : Thunk (Array Trust.Output) := Thunk.mk fun _ => Trust.ToOutputs.outputs figure

instance : Trust.ToOutputs SiteFilm := ⟨fun f => f.files.get⟩

/-- The film `s` as a figure of the site, with the themes of the films. A page can show several films,
and the ids of each begin with its own `idPrefix`. -/
def filmFigure (idPrefix : String) (s : Scene Num) : SiteFilm :=
  { figure := { scene := s, options := filmOptions idPrefix s } }

/-- The width of a film, in points: 520 pixels. -/
def filmWidth : Rat := 390

/-- The frame of a film about `center` that is `width` units of its plane wide and `pixels` pixels
high on the page. The height is a whole number of pixels because the page writes it as one: a still
whose height had a fraction would move the text below it when its file loads. -/
def filmFrame (center : Rat × Rat) (width : Rat) (pixels : Nat) : Scene.Frame :=
  { center, height := width * pixels / 520, aspect := 520 / pixels }

/-- The width of a line that carries the meaning of a step. -/
def boldLine : Rat := 11 / 5

/-- The width of a line that only helps. -/
def fineLine : Rat := 4 / 5

/-! ### The cast -/

/-- A marker of the size `d` points: the outline `shape` filled with `i`, with a rim in the color of
the page that sets it off from the lines under it. -/
def marker (p : Pt) (shape : NodeShape) (d : Rat) (i : Ink) : Elem Num :=
  node "" "" |>.pos (.pt p) |>.shape shape |>.innerSep 0 |>.minSize d d |>.paint (.flat i true)
    |>.stroke .page |>.width 1

/-- The window, a circle of the radius `r` about `c`. -/
def windowCircle (c : Pt) (r : Num) : Elem Num :=
  disk (.pt c) r |>.stroke (ink windowRole) |>.width (8 / 5)

/-- A left center: a blue disk. -/
def leftCenter (p : Pt) : Elem Num := marker p .circle 8 (ink leftRole)

/-- A right center: a rust square. -/
def rightCenter (p : Pt) : Elem Num := marker p .rect 8 (ink rightRole)

/-- The end of a step that leaves the window: an open ring. -/
def openEnd (p : Pt) : Elem Num :=
  node "" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize 7 7
    |>.paint (.flat .page true) |>.stroke .faint |>.width (6 / 5)

/-- The element as a region without an outline, in the ink `i` at the opacity `o`. -/
def region (e : Elem Num) (i : Ink) (o : Rat) : Elem Num :=
  e.paint (.flat i true) |>.noStroke |>.fillOpacity o

/-- A step from `a` to `b`: a full line if it stays in the window, a faint dashed one if not. -/
def stepLine (a b : Pt) (stays : Bool := true) : Elem Num :=
  let l := segment (.pt a) (.pt b)
  if stays then l |>.width (8 / 5) else l.faint.dashed

/-- The traveling point or the walker: a filled point with a halo. -/
def point (p : Pt) : Elem Num :=
  scope
    [ region (marker p .circle 17 (ink focusRole)) (ink focusRole) (3 / 10),
      marker p .circle 9 .ink ]

/-- Words in the picture, with their anchor `a` at `p`. -/
def tag (p : Pt) (text : String) (a : Anchor := .center) (i : Ink := .ink) : Elem Num :=
  node "" text |>.pos (.pt p) a |>.innerSep 0 |>.textInk i

/-! ### A magnified part -/

/-- A round inset that shows a small part of the picture enlarged. Lengths grow; lines, markers and
words keep their size. -/
structure Magnifier where
  /-- The center of the part that is shown. -/
  source : Pt
  /-- The magnification. -/
  factor : Rat
  /-- The center of the inset. -/
  center : Pt
  /-- The radius of the inset. -/
  radius : Rat

/-- The two outer tangents of the circles about `a` and `b` with the radii `r < s`, as segments between
the points of contact. The points are rounded. -/
def outerTangents (a b : Pt) (r s : Rat) : List (Elem Num) :=
  let v := vsub b a
  let x := v.1.near 24
  let y := v.2.near 24
  let d2 := x * x + y * y
  let k := (s - r) / d2
  let h := sqrtNear (d2 - (s - r) * (s - r)) / d2
  let side := fun (e : Rat) =>
    -- the unit normal of the tangent, which points away from the other tangent
    let n : Pt := spot (-k * x - e * h * y) (-k * y + e * h * x)
    segment (.pt (vadd a (vsmul (num r) n))) (.pt (vadd b (vsmul (num s) n)))
      |>.faint |>.width fineLine
  [side 1, side (-1)]

/-- The horizontal place in the inset of what has the horizontal place `x` in the picture. -/
def Magnifier.shown (m : Magnifier) (x : Num) : Num :=
  m.center.1 + num m.factor * (x - m.source.1)

/-- The words under the inset of `m` that say how much it enlarges. -/
def Magnifier.words (m : Magnifier) : Elem Num :=
  tag (vsub m.center (num 0, num (m.radius + 1 / 12))) s!"enlarged ${(m.factor + 1 / 2).floor}\\times$"
    .north (ink quietRole)

/-- The elements `body` of the picture as the inset `m` shows them, with the small circle around the
part that is shown and two lines from there to the inset. The elements `notes` are over it, in the
coordinates of the picture. The magnification stands under the inset (`Magnifier.words`). In a film
that changes it, the words are objects of their own that take turns: a number that runs makes the
writer look for the time of every change of its digits. -/
def magnified (m : Magnifier) (body : List (Elem Num))
    (notes : List (Elem Num) := [m.words]) : Elem Num :=
  let small := m.radius / m.factor
  let rim := disk (.pt m.center) (num m.radius)
  scope (outerTangents m.source m.center small m.radius ++
    [ disk (.pt m.source) (num small) |>.width fineLine |>.stroke .faint,
      rim |>.paint (.flat .page true) |>.noStroke,
      scope body |>.shift (vneg m.source) |>.scale (num m.factor) |>.shift m.center
        |>.clip (.disk (.pt m.center) (num m.radius)),
      rim |>.stroke .faint ] ++ notes)

/-! ### The timing -/

/-- The time of a move that the eye follows, in seconds. -/
def moveTime : Rat := 7 / 5

/-- The time in which something appears or goes. -/
def showTime : Rat := 3 / 5

/-- The time between the start of a step and its first clip. -/
def leadTime : Rat := 7 / 10

/-- The least time between the last clip of a step and its pause point. -/
def restTime : Rat := 6 / 5

/-- The time that a reader takes for the text: a third of a second for a word, and one second. -/
def readTime (text : String) : Rat := (text.splitOn " ").length / 3 + 1

/-- A step of a film: a moment, the clips one after the other, a rest, and the pause point `name`
with the caption, which the page shows during the whole step. -/
def beat (name caption : String) (clips : List (Clip Num)) : Clip Num :=
  let played := leadTime + Clip.dur (seq clips)
  seq ([wait leadTime] ++ clips ++
    [wait (max restTime (readTime caption - played)), pause name caption])

/-- Clips together, in the time `d`. -/
def allIn (d : Rat) (clips : List (Clip Num)) : Clip Num := together clips |>.during d

/-- The film with the picture at the pause point `name` as the still that stands for it where nothing
moves. -/
def withPoster (s : Scene Num) (name : String) : Scene Num :=
  { s with poster := (s.pauses.find? (·.1 == name)).map (·.2.1) }

end TDCSGFigures.Films
