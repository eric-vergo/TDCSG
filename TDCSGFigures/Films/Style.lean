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
a smaller screen. Its height is an even number of pixels (`filmFrame`). Its text is large enough to be
read at 340 pixels. A picture has few words: what a step shows is said by its caption under the
picture.

**The numbers.** `Num` is the real field of the regular pentagon. It holds `√5`, the coordinates of
all points of `ℤ[ζ₅]` and all turns by fifths, so a film draws these exactly. A square root that
the field does not hold is replaced by a rational number less than `2⁻²⁴` below it (`sqrtNear`). The
films of the orders 8 and 12 are over `QSqrt 2` and `QSqrt 3`, which hold their turns; the cast, the
timing, the trails and the insets are for every field, and `at_` gives a point of any of them.

**The camera.** The view of a film goes to a point and back (`lookAt`, `lookBack`), or keeps an
object in its center while it moves (`keepCentered`). Lines and words grow with the view. An inset is
a second view in a box of the picture: `closeUp` gives one in the house style, `followIn` lets it
follow an object, and lines and words keep their size in it. `magnified` is the round inset of a
film whose view stays as it is.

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
* `lookAt`, `lookBack`, `keepCentered`, `closeUp`, `followIn`: the views.
* `keepTrail`, `fadeTrail`: the trail of an object.
* `changeTo`, `changeBy`, `rewrite`: an object or a formula goes to another.
* `counter`, `decimal`, `count`: numbers that run.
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

/-- The unit vectors at the multiples of a twentieth of a turn, which are those that the field
holds. -/
def unitVectors : Array (Num × Num) :=
  (Array.range 20).map fun (k : Nat) => (RealCyc.unit? ((k : Rat) / 20)).getD (0, 0)

/-- The operations of PILean on the numbers, with the unit vectors looked up in `unitVectors`.
PILean computes the vector of a turn again for every arc of every picture, which takes much of the
time of a trail. -/
instance (priority := high) instScalarNum : Scalar Num :=
  { (inferInstanceAs (Scalar (RealCyc (Nat.lcm 4 5))) : Scalar Num) with
    unit? := fun t =>
      let q := t * 20
      if q.den = 1 then unitVectors[(q.num % 20).toNat]? else none }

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

/-- The point with the rational coordinates `x` and `y`, over any field. -/
def at_ {K : Type} [Scalar K] (x y : Rat) : K × K := (Scalar.ofRat x, Scalar.ofRat y)

/-- A rational number at most `√q` and less than `2⁻²⁴` below it, for `q ≥ 0`. -/
def sqrtNear (q : Rat) : Rat :=
  (natSqrt (q * 4 ^ 24).floor.toNat : Rat) / 2 ^ 24

/-- What follows tracked values, with the values on their way between two keys rounded to multiples of
`2⁻²⁰`, which is far less than a pixel. The rate of a move gives fractions with many digits there, and
each digit makes the exact numbers of a picture slower to draw. The values at the keys stay as they
are, as long as their denominators are at most `2³²`. -/
def tracking {K : Type} (f : (String → Rat) → Elem K) (v : String → Rat) : Elem K :=
  f fun name =>
    let q := v name
    if q.den ≤ 2 ^ 32 then q else (q * 2 ^ 20).floor / 2 ^ 20

/-- The elements `es` as one group with the opacity `o`. What follows tracked values comes and goes by
a tracked value of its own, given here, and not by a clip that acts on it: for every clip on such an
element PILean computes everything that follows tracked values once more, at every time it looks. -/
def showing {K : Type} (o : Rat) (es : List (Elem K)) : Elem K := scope es |>.groupOpacity o

/-! ### The themes -/

/-- The role of what the eye is to follow: a line in the strip, the trail of a walker. -/
def focusRole : String := "focus"

/-- The role of small words that only help. They are darker than the faint lines, so that their
contrast to the page is more than 4.5. -/
def quietRole : String := "quiet"

/-- The colors of the films with their light and dark values: those of the figures (among
them `finiteRole` and `infiniteRole` of the radius line), and the colors of `focusRole` and
`quietRole`. -/
def filmRoles : Array PlaneRole :=
  roles ++ partTwoRoles ++ radiusRoles ++ #[⟨focusRole, ⟨146, 98, 0, 255⟩, ⟨235, 190, 92, 255⟩⟩,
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
the film's plane, so that a point of the style is a point of the page. What the
writer follows by samples may be a twentieth of a pixel from its place. -/
def filmOptions {K : Type} (idPrefix : String) (s : Scene K) : WebOptions :=
  let unit := s.width / (s.frame.aspect * s.frame.height)
  { light := { filmLight with unit }, dark := { filmDark with unit }, idPrefix, tolerance := 0.05 }

/-- A film as a figure of the site: its files, and what the checks of the site need of it. The files
are those of PILean's `Trust.SceneFigure`, drawn once for a run of the generator: PILean asks a figure
for its files again and again, also when it only wants to know its standing, and drawing a film takes
minutes. The numbers of the film do not show here, so that the films over every field have one type. -/
structure SiteFilm where
  /-- The pause points: the name, the time and the caption of each. -/
  pauses : List (String × Rat × String)
  /-- The length in seconds. -/
  dur : Rat
  /-- Whether the film starts again at its end. -/
  loops : Bool
  /-- The time of the still. -/
  poster : Option Rat
  /-- The picture at a time as an SVG file, in the dark theme or not, without the animated file. -/
  svgAt : Rat → Bool → Except String String
  /-- Its files, drawn when they are first asked for. -/
  files : Thunk (Array Trust.Output)

instance : Trust.ToOutputs SiteFilm := ⟨fun f => f.files.get⟩

/-- The film `s` as a figure of the site, over any field. -/
def siteFilm {K : Type} [Scalar K] [Approx K] [DecidableEq K] (idPrefix : String) (s : Scene K) :
    SiteFilm :=
  let options := filmOptions idPrefix s
  { pauses := s.pauses, dur := s.dur, loops := s.loop.isSome, poster := s.poster
    svgAt := fun t dark => (s.at t).toSvg
      { theme := if dark then options.dark else options.light, engine := options.engine }
    files := Thunk.mk fun _ =>
      Trust.ToOutputs.outputs ({ scene := s, options } : Trust.SceneFigure K) }

/-- A field over which the site has films. An instance names a `noinline` function that is `siteFilm`
over this field: Lean makes the code for a field where the field is known, and that must be in this
library, which is compiled, and not in `TDCSGFigures.FilmFigures`, whose code the generator
interprets. -/
class FilmField (K : Type) where
  /-- `siteFilm` over this field. -/
  site : String → Scene K → SiteFilm

/-- `siteFilm` over the field of the regular pentagon. -/
@[noinline] def siteFilmNum (idPrefix : String) (s : Scene Num) : SiteFilm := siteFilm idPrefix s

instance : FilmField Num := ⟨siteFilmNum⟩

/-- `siteFilm` over `ℚ(√2)`, which holds the turns by an eighth. -/
@[noinline] def siteFilmSqrtTwo (idPrefix : String) (s : Scene (QSqrt 2)) : SiteFilm :=
  siteFilm idPrefix s

instance : FilmField (QSqrt 2) := ⟨siteFilmSqrtTwo⟩

/-- The film `s` as a figure of the site, with the themes of the films. A page can show several films,
and the ids of each begin with its own `idPrefix`. -/
def filmFigure {K : Type} [FilmField K] (idPrefix : String) (s : Scene K) : SiteFilm :=
  FilmField.site idPrefix s

/-- The width of a film, in points: 520 pixels. -/
def filmWidth : Rat := 390

/-- The frame of a film about `center` that is `width` units of its plane wide and `pixels` pixels
high on the page. The height is a whole number of pixels because the page writes it as one: a still
whose height had a fraction would move the text below it when its file loads. It is even because the
moving picture places everything from its middle: at half a pixel, a browser that moves parts of the
picture as finished images shows their texts blurred. -/
def filmFrame (center : Rat × Rat) (width : Rat) (pixels : Nat) : Scene.Frame :=
  { center, height := width * pixels / 520, aspect := 520 / pixels }

/-- The width of a line that carries the meaning of a step. -/
def boldLine : Rat := 11 / 5

/-- The width of a line that only helps. -/
def fineLine : Rat := 4 / 5

/-! ### The cast -/

section Cast

variable {K : Type} [Scalar K]

/-- A marker of the size `d` points: the outline `shape` filled with `i`, with a rim in the color of
the page that sets it off from the lines under it. -/
def marker (p : K × K) (shape : NodeShape) (d : Rat) (i : Ink) : Elem K :=
  node "" "" |>.pos (.pt p) |>.shape shape |>.innerSep 0 |>.minSize d d |>.paint (.flat i true)
    |>.stroke .page |>.width 1

/-- The window, a circle of the radius `r` about `c`. -/
def windowCircle (c : K × K) (r : K) : Elem K :=
  disk (.pt c) r |>.stroke (ink windowRole) |>.width (8 / 5)

/-- A left center: a blue disk. -/
def leftCenter (p : K × K) : Elem K := marker p .circle 8 (ink leftRole)

/-- A right center: a rust square. -/
def rightCenter (p : K × K) : Elem K := marker p .rect 8 (ink rightRole)

/-- The end of a step that leaves the window: an open ring. -/
def openEnd (p : K × K) : Elem K :=
  node "" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize 7 7
    |>.paint (.flat .page true) |>.stroke .faint |>.width (6 / 5)

/-- The element as a region without an outline, in the ink `i` at the opacity `o`. -/
def region (e : Elem K) (i : Ink) (o : Rat) : Elem K :=
  e.paint (.flat i true) |>.noStroke |>.fillOpacity o

/-- A step from `a` to `b`: a full line if it stays in the window, a faint dashed one if not. -/
def stepLine (a b : K × K) (stays : Bool := true) : Elem K :=
  let l := segment (.pt a) (.pt b)
  if stays then l |>.width (8 / 5) else l.faint.dashed

/-- The traveling point or the walker: a filled point with a halo. -/
def point (p : K × K) : Elem K :=
  scope
    [ region (marker p .circle 17 (ink focusRole)) (ink focusRole) (3 / 10),
      marker p .circle 9 .ink ]

/-- Words in the picture, with their anchor `a` at `p`. -/
def tag (p : K × K) (text : String) (a : Anchor := .center) (i : Ink := .ink) : Elem K :=
  node "" text |>.pos (.pt p) a |>.innerSep 0 |>.textInk i

end Cast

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

section Steps

variable {K : Type}

/-- A step of a film: a moment, the clips one after the other, a rest, and the pause point `name`
with the caption, which the page shows during the whole step. -/
def beat (name caption : String) (clips : List (Clip K)) : Clip K :=
  let played := leadTime + Clip.dur (seq clips)
  seq ([wait leadTime] ++ clips ++
    [wait (max restTime (readTime caption - played)), pause name caption])

/-- Clips together, in the time `d`. -/
def allIn (d : Rat) (clips : List (Clip K)) : Clip K := together clips |>.during d

/-- The film with the picture at the pause point `name` as the still that stands for it where nothing
moves. -/
def withPoster (s : Scene K) (name : String) : Scene K :=
  { s with poster := (s.pauses.find? (·.1 == name)).map (·.2.1) }

/-! ### The views -/

/-- A rational point less than `2⁻²³` from `p`, for the camera, whose center is rational. -/
def nearPoint (p : Pt) : Rat × Rat := (p.1.near 24, p.2.near 24)

/-- The view goes to the point `c` and is `height` high there. Lines and words grow with it. -/
def lookAt (c : Rat × Rat) (height : Rat) (d : Rat := moveTime) : Clip K :=
  cameraTo c height |>.during d

/-- The view goes to `f`, the frame of the film at its start. -/
def lookBack (f : Frame) (d : Rat := moveTime) : Clip K := lookAt f.center f.height d

/-- The clip `c` with the object `n` in the center of the view all the time. The view jumps to the
object at the start, so a `lookAt` before it brings the view there. -/
def keepCentered (n : String) (c : Clip K) : Clip K := together [c, follow n |>.during c.dur]

/-- An inset in the house style for a film with the frame `f`: it shows the part about `c` that is
`height` high, in the box of the picture from `lo` to `hi`, which are fractions of its width and its
height from the lower left corner. Lines, markers and words have the size there that they have in
the picture. The clips `fadeIn name` and `fadeOut name` bring it in and take it away. -/
def closeUp (f : Frame) (name : String) (c : Rat × Rat) (height : Rat) (lo hi : Rat × Rat) :
    Inset :=
  inset name c height lo hi f.aspect { stroke := some .faint, width := some 1 }
    (some { stroke := some .faint, width := some fineLine })

/-- How many times larger the inset `i` shows its part at the start than a film with the frame `f`
does. -/
def enlargement (f : Frame) (i : Inset) : Rat := (i.hi.2 - i.lo.2) * f.height / i.source.height

/-- The clip `c`, during which the inset `view` keeps the object `n` in its center. -/
def followIn (view n : String) (c : Clip K) : Clip K :=
  together [c, (follow n |>.during c.dur).inView view]

/-- The inset `view` goes to the part about `c` that is `height` high. -/
def lookIn (view : String) (c : Rat × Rat) (height : Rat) (d : Rat := moveTime) : Clip K :=
  (cameraTo c height |>.during d).inView view

/-! ### Trails -/

/-- The style of a trail: a line in the ink of the role, by default that of the walker's trail. -/
def trailStyle (role : String := focusRole) : StyleDelta :=
  { stroke := some (ink role), width := some 3 }

/-- The trail of the center of the object `n`, which stays: the object `n-trail`. -/
def keepTrail (n : String) (role : String := focusRole) : Trail K := trail n (trailStyle role)

/-- The trail of the center of the object `n`, of which each part is gone `d` seconds after it was
drawn, in eight steps. The writer needs far more time for it than for a trail that stays, above all in
a film with an inset; there `keepTrail` with a `fadeOut` of the object `n-trail` does. -/
def fadeTrail (n : String) (d : Rat := 2) (role : String := focusRole) : Trail K :=
  { (keepTrail n role).fading d with steps := 8 }

/-! ### Changes of shape -/

/-- The object `n` goes to the shape `e`. The shapes between are an illustration. -/
def changeTo (n : String) (e : Elem K) (d : Rat := moveTime) : Clip K := morph n e |>.during d

/-- The object `n` goes to the shape `e` with its points on arcs of the part `q` of a full turn. -/
def changeBy (q : Turn) (n : String) (e : Elem K) (d : Rat := moveTime) : Clip K :=
  (morph n e).turning q |>.during d

/-- The formula `n` goes to the formula `tex`, with no dollar signs: what both have goes to its new
place, and the rest fades. The pairs `keys` say which part of the first goes to which of the
second. -/
def rewrite (n tex : String) (keys : List (String × String) := []) (d : Rat := moveTime) : Clip K :=
  matchTo n tex keys |>.during d

/-! ### Numbers that run -/

/-- The tracked value `x` as the object `name`, with `places` decimals between the words `pre` and
`post` (`"$r = "` and `"$"` for a number of a formula). Its left end is at `p`. -/
def decimal [Scalar K] (name x : String) (p : K × K) (places : Nat) (pre post : String := "")
    (i : Ink := .ink) (v : String → Rat) : Elem K :=
  readout name x (.pt p) places pre post v |>.innerSep 0 |>.textInk i

/-- The tracked value `x`, rounded to a whole number, as the object `name`. -/
def counter [Scalar K] (name x : String) (p : K × K) (pre post : String := "") (i : Ink := .ink) :
    (String → Rat) → Elem K :=
  decimal name x p 0 pre post i

/-- The tracked value `x` runs to `to` at a steady rate, so that no number stays longer than
another. -/
def count (x : String) (to : Rat) (d : Rat := moveTime) : Clip K :=
  set x to |>.during d |>.rate .linear

end Steps

end TDCSGFigures.Films
