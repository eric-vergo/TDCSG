/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Survey
import TDCSGFigures.Films.Style

/-!
# The film "The map of critical radii"

The order of the turns goes to the right and the radius upward. The four known critical radii are
points, the bounds for the order 7 are in a round inset, and the computed values are open rings. All
lie on or above the curve `g(n) = |2 - e^{2πi/n}|`. Then the map is squeezed to show the orders up
to `60`, with the band in which the critical radius is proved to lie from the order `25` on.

The plane of the film is that of the page, with 30 points for a unit. The order `n` is at
`1.3 (n - 4)`, and the radius `r` at the height `6 (r - 1)` (`mapPoint`). The squeeze is the linear
map `(x, y) ↦ (0.15 x, y)`, exact at every moment.

The square roots and cosines of the map are not in the field of the film. The four critical radii
are drawn less than `10⁻⁶` from their place (`exactRadii_heights`), the curve and the band at places
rounded to a millionth, joined by straight pieces.

## Main definitions

* `criticalMap`: the film.
-/

namespace TDCSGFigures.Films.SurveyAndProof

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Films.Survey

/-! ### Places on the map -/

/-- The horizontal place of the order `n`. -/
def orderAt (n : Rat) : Rat := 13 / 10 * (n - 4)

/-- The height of the radius `r`. -/
def heightOf (r : Rat) : Rat := 6 * (r - 1)

/-- The place of the radius `r` for the order `n`. -/
def mapPoint (n r : Rat) : Pt := spot (orderAt n) (heightOf r)

/-- How much the map is squeezed for the large orders. -/
def squeeze : Rat := 3 / 20

/-- The place of the radius `r` for the order `n` on the squeezed map. -/
def widePoint (n r : Rat) : Pt := spot (squeeze * orderAt n) (heightOf r)

/-- The float `x`, rounded to a millionth. -/
def toMillionth (x : Float) : Rat := ((x * 1000000).round.toUInt64.toNat : Rat) / 1000000

/-- The height of the curve `g` at the order `n`, rounded to a millionth. -/
def lowerBound (n : Rat) : Rat := toMillionth (curve (toFloat n))

/-- The upper bound `g(n) + 272 |1 - q|⁴`, where `|1 - q| = 2 sin(π/n)`, rounded to a millionth. It
is proved for the orders `n ≥ 25`. -/
def upperBound (n : Rat) : Rat :=
  let s := 2 * Float.sin (3.141592653589793 / toFloat n)
  toMillionth (curve (toFloat n) + 272 * (s * s) * (s * s))

/-- The four critical radii that are known exactly, as the order, the height to a millionth (checked
by `exactRadii_heights`) and the formula. -/
def exactPoints : List (Nat × Rat × String) :=
  [(5, 2148961 / 1000000, "\\sqrt{3+\\varphi}"), (8, 1711412 / 1000000, "\\sqrt{10-5\\sqrt2}"),
    (10, 1543362 / 1000000, "\\sqrt{4-\\varphi}"), (12, 1376547 / 1000000, "\\sqrt{40-22\\sqrt3}")]

/-- The computed critical radius of the order `n`, or `0`. -/
def computedRadius (n : Nat) : Rat := ((numericalRadii.lookup n).getD 0 : Rat) / 1000000

/-- The two proved bounds for the order 7. -/
def sevenBounds : Rat × Rat := (sevenInterval.1.1, sevenInterval.2.1)

/-! ### Marks -/

/-- The mark of a critical radius that is known exactly. -/
def exactMark (p : Pt) : Elem Num := marker p .circle 9 .ink

/-- The mark of a computed value: an open ring of the size `d`. -/
def computedMark (p : Pt) (d : Rat := 8) : Elem Num :=
  node "" "" |>.pos (.pt p) |>.shape .circle |>.innerSep 0 |>.minSize d d
    |>.paint (.flat .page true) |>.stroke .ink |>.width (7 / 5)

/-- The mark of the order 7, whose critical radius is known between two bounds: a flat bar. -/
def betweenMark (p : Pt) : Elem Num :=
  node "" "" |>.pos (.pt p) |>.shape .rect |>.innerSep 0 |>.minSize 13 4
    |>.paint (.flat (ink focusRole) true) |>.stroke .page |>.width (1 / 2)

/-- A thin upright line from the axis to the radius `r` of the order `n`. -/
def dropLine (n : Nat) (r : Rat) : Elem Num :=
  segment (.pt (mapPoint n 1)) (.pt (mapPoint n r)) |>.faint |>.width fineLine

/-- The name of the point and of the thin line of an order. -/
def markOf (n : Nat) : String := s!"mark{n}"
@[inherit_doc markOf] def dropOf (n : Nat) : String := s!"drop{n}"

/-! ### The curve and the band -/

/-- The orders between `a` and `b`, both included, in `k` equal steps. -/
def between (a b : Rat) (k : Nat) : List Rat :=
  (List.range (k + 1)).map fun i : Nat => a + (b - a) * i / k

/-- The orders of the curve in the first picture: from the axis to the edge on the right. -/
def nearOrders : List Rat := between 4 13 60

/-- The orders of the curve beyond the edge of the picture. -/
def farOrders : List Rat := between 13 30 40 ++ (between 30 60 30).tail

/-- The curve over the orders of the list. -/
def curveOver (ns : List Rat) : Elem Num :=
  polyline (ns.map fun n => .pt (mapPoint n (lowerBound n))) |>.stroke (ink finiteRole)
    |>.width boldLine

/-- The region between the axis and the curve. -/
def belowCurve : Elem Num :=
  let ns := nearOrders ++ farOrders.tail
  region (polygon (.pt (spot 0 0) ::
    ns.map (fun n => .pt (mapPoint n (lowerBound n))) ++ [.pt (mapPoint 60 1)]))
    (ink finiteRole) (7 / 50)

/-- The orders at which the band is computed. -/
def bandOrders : List Rat := between 25 60 70

/-- The upper edge of the band. -/
def bandEdge : Elem Num :=
  polyline (bandOrders.map fun n => .pt (widePoint n (upperBound n))) |>.stroke (ink goodRole)
    |>.width boldLine

/-- The band between the two proved bounds. -/
def band : Elem Num :=
  region (polygon (bandOrders.map (fun n => .pt (widePoint n (upperBound n))) ++
    bandOrders.reverse.map fun n => .pt (widePoint n (lowerBound n)))) (ink goodRole) (1 / 4)

/-! ### The order 7 in the inset -/

/-- The inset of the order 7: it shows heights `factor` times larger. -/
def sevenGlass : Magnifier :=
  { source := mapPoint 7 ((sevenBounds.1 + sevenBounds.2) / 2), factor := 80
    center := spot (39 / 10) (66 / 10), radius := 3 / 2 }

/-- The height in the inset of the radius `r` of the order 7. -/
def glassHeight (r : Rat) : Rat :=
  66 / 10 + 80 * (heightOf r - heightOf ((sevenBounds.1 + sevenBounds.2) / 2))

/-- An upright bar in the inset, from the height `lo` to the height `hi`. -/
def glassBar (lo hi w : Rat) (role : String) : Elem Num :=
  segment (.pt (spot (39 / 10) lo)) (.pt (spot (39 / 10) hi)) |>.stroke (ink role) |>.width w

/-- A thin line from the bar to a number beside the inset, at the radius `r`. -/
def glassTick (r : Rat) (words : String) : Elem Num :=
  let y := glassHeight r
  scope [ segment (.pt (spot (18 / 5) y)) (.pt (spot (28 / 5) y)) |>.width 1,
    tag (spot (57 / 10) y) words .west ]

/-- What belongs to the inset, each part as an object. -/
def glassStage : List (Elem Num) :=
  let m := sevenGlass
  let (lo, hi) := sevenBounds
  [ scope (outerTangents m.source m.center (3 / 20) m.radius ++
      [ disk (.pt m.source) (num (3 / 20)) |>.faint |>.width fineLine,
        disk (.pt m.center) (num m.radius) |>.paint (.flat .page true) |>.stroke .faint,
        tag (spot (39 / 10) (41 / 5)) "enlarged $80\\times$" .south (ink quietRole) ])
      |>.named "glass",
    glassBar (glassHeight lo) (glassHeight hi) 5 focusRole |>.dashed |>.named "gap",
    glassBar (51 / 10 + 1 / 50) (glassHeight lo) 4 finiteRole |>.named "under",
    glassBar (81 / 10 - 1 / 50) (glassHeight hi) 6 infiniteRole |>.named "over",
    glassTick lo "$1.621$" |>.named "underTick", glassTick hi "$1.62358$" |>.named "overTick",
    tag (spot (57 / 10) (54 / 10)) "finite" .west (ink finiteRole) |>.named "underWord",
    tag (spot (57 / 10) (78 / 10)) "infinite" .west (ink infiniteRole) |>.named "overWord",
    tag (spot (41 / 10) (66 / 10)) "?" .west (ink focusRole) |>.named "gapWord" ]

/-- The names of the parts of the inset. -/
def glassParts : List String :=
  ["glass", "gap", "under", "over", "underTick", "overTick", "underWord", "overWord", "gapWord"]

/-! ### One order, in the first step -/

/-- The centers of the two disks of the first step, and the length of their unit. -/
def diskCenters : Pt × Pt := (spot (59 / 10) (43 / 10), spot (81 / 10) (43 / 10))
@[inherit_doc diskCenters] def diskUnit : Rat := 11 / 10

/-- The radius at which the first step ends. -/
def lastShown : Rat := 47 / 20

/-- What follows the radius `r` in the first step: the two disks with their radius, and the upright
line of the order 5, thin up to the critical radius and thick above it. -/
def oneOrder (v : String → Rat) : Elem Num :=
  let r := v "r"
  let c := heightOf (2148961 / 1000000)
  let y := heightOf r
  let x := num (orderAt 5)
  let (a, b) := diskCenters
  let reach := num (diskUnit * r)
  showing (v "one")
    ([ region (disk (.pt a) reach) (ink leftRole) (3 / 25),
      region (disk (.pt b) reach) (ink rightRole) (3 / 25),
      disk (.pt a) reach |>.stroke (ink leftRole), disk (.pt b) reach |>.stroke (ink rightRole),
      leftCenter a, rightCenter b,
      segment (.pt a) (.pt (vsub a (reach, num 0))) |>.stroke (ink leftRole),
      tag (vsub a (num (diskUnit * r / 2), num (-1 / 10))) "$r$" .south (ink leftRole),
      segment (.pt (x, num 0)) (.pt (x, num (min y c))) |>.stroke (ink finiteRole) |>.width 3 ] ++
      (if c < y then
        [segment (.pt (x, num c)) (.pt (x, num y)) |>.stroke (ink infiniteRole) |>.width 6]
      else []) ++
      [marker (x, num y) .rect 6 .ink, showing (v "dot") [exactMark (x, num c)]])

/-! ### The film -/

/-- The names of what the squeeze moves. -/
def squeezed : List String :=
  [5, 8, 10, 12, 9, 11].map markOf ++ ["mark7", "far", "nearCurve", "farCurve", "below"]

/-- The axes, with the marks of the first map and of the squeezed one. -/
def axes : List (Elem Num) :=
  [ segment (.pt (spot 0 0)) (.pt (spot (23 / 2) 0)) |>.width 1,
    segment (.pt (spot 0 0)) (.pt (spot 0 8)) |>.width 1,
    tag (spot (-7 / 5) (42 / 5)) "radius $r$" .west,
    tag (spot (57 / 5) (-6 / 5)) "order $n$" .east ] ++
  [(1, "$1$"), (3 / 2, "$1.5$"), (2, "$2$")].flatMap (fun ((r : Rat), words) =>
    [ segment (.pt (spot (-3 / 20) (heightOf r))) (.pt (spot 0 (heightOf r))) |>.width 1,
      tag (spot (-3 / 10) (heightOf r)) words .east ]) ++
  (List.range 8).map (fun (i : Nat) => tag (spot (orderAt (i + 5)) (-1 / 5)) s!"${i + 5}$" .north
    |>.named s!"order{i + 5}") ++
  [scope ([10, 20, 30, 40, 50, 60].flatMap fun (n : Nat) =>
    let x := squeeze * orderAt n
    [ segment (.pt (spot x 0)) (.pt (spot x (-3 / 20))) |>.width 1,
      tag (spot x (-1 / 5)) s!"${n}$" .north ]) |>.named "wideOrders"]

/-- The points of the map and their words. -/
def marks : List (Elem Num) :=
  exactPoints.map (fun (n, r, _) => dropLine n r |>.named (dropOf n)) ++
  [dropLine 7 (sevenBounds.1) |>.named (dropOf 7)] ++
  [9, 11].map (fun (n : Nat) => dropLine n (computedRadius n) |>.named (dropOf n)) ++
  [ curveOver nearOrders |>.named "nearCurve", curveOver farOrders |>.named "farCurve",
    scope ((List.range 48).map fun (i : Nat) =>
      computedMark (mapPoint (i + 13) (computedRadius (i + 13))) 5) |>.named "far" ] ++
  [9, 11].map (fun (n : Nat) => computedMark (mapPoint n (computedRadius n)) |>.named (markOf n)) ++
  [betweenMark (mapPoint 7 ((sevenBounds.1 + sevenBounds.2) / 2)) |>.named (markOf 7)] ++
  exactPoints.map (fun (n, r, _) => exactMark (mapPoint n r) |>.named (markOf n)) ++
  exactPoints.map (fun (n, r, tex) =>
    let p := vadd (mapPoint n r) (spot 0 (3 / 10))
    (if n == 12 then tag (spot (57 / 5) (heightOf r + 9 / 20)) s!"${tex}$" .southEast
      else tag p s!"${tex}$" .south) |>.named s!"formula{n}") ++
  [9, 11].map (fun (n : Nat) => tag (vadd (mapPoint n (computedRadius n)) (spot 0 (2 / 5)))
    (if n == 9 then "$\\approx 1.408$" else "$\\approx 1.291$") .south |>.named s!"about{n}") ++
  [ scope [ tag (spot (orderAt 6) (4 / 5)) "always", tag (spot (orderAt 6) (3 / 10)) "finite" ]
      |>.named "six",
    tag (spot (orderAt 6) (3 / 10)) "none" |>.named "none" ]

/-- **The map of critical radii.** -/
def criticalMap : Scene Num := withPoster (name := "curve")
  { title := "The map of critical radii"
    description := "The order of the turns goes to the right, the radius upward. Exact points \
      stand at the orders 5, 8, 10 and 12, a small bar at 7 with its two bounds enlarged beside \
      it, and open rings for computed values at 9 and 11. A curve is drawn below all of them. \
      Then the map is squeezed to the orders up to 60: the points come down to the curve, and a \
      band that closes holds them from the order 25 on."
    width := filmWidth
    frame := { center := (5, 18 / 5), height := 51 / 5, aspect := 65 / 51 }
    trackers := [("r", 1), ("one", 0), ("dot", 0)]
    stage :=
      [belowCurve |>.named "below", band |>.named "band"] ++ axes ++ marks ++
      [ bandEdge |>.named "bandEdge",
        tag (spot (17 / 10) (heightOf (3 / 2))) "finite" .west (ink finiteRole)
          |>.named "finiteWord",
        tag (spot (17 / 10) (38 / 5)) "infinite" .west (ink infiniteRole)
          |>.named "infiniteWord",
        tag (spot (3 / 20) (29 / 10)) "$g(n)=|2-e^{2\\pi i/n}|$" .west (ink finiteRole)
          |>.named "curveWord",
        tag (spot (31 / 10) (13 / 10)) "always finite" .center (ink finiteRole)
          |>.named "belowWord",
        tag (spot (43 / 20) (3 / 2)) "computed" .west |>.named "computedWord",
        tag (spot (32 / 5) (19 / 5)) "proved bounds" .west (ink goodRole) |>.named "bandWord" ] ++
      glassStage
    derived := [tracking oneOrder, decimal "number" "r" (spot (31 / 5) (4 / 5)) 2 "$r = " "$"]
    play :=
      [ beat "radius" "One upright line for each order. For order 5, turns by fifths, the group \
            is finite below the critical radius, and infinite from there on."
          [ allIn showTime [set "one" 1, fadeIn "number"],
            together [set "r" (2148961 / 1000000) |>.during (12 / 5),
              seq [wait 1, fadeIn "finiteWord"]],
            allIn showTime [set "dot" 1, fadeIn "mark5"], wait (3 / 5),
            together [set "r" lastShown |>.during (6 / 5), fadeIn "infiniteWord"] ],
        beat "four" "Four critical radii are known exactly. For order 6 there is none: that group \
            is always finite."
          ([ allIn showTime [set "one" 0, fadeOut "number", fadeOut "finiteWord",
              fadeOut "infiniteWord",
              fadeIn "drop5"], fadeIn "formula5" ] ++
            [8, 10, 12].map (fun n => seq [create (dropOf n) |>.during (1 / 2),
              together [fadeIn (markOf n), fadeIn s!"formula{n}"]]) ++ [fadeIn "six"]),
        beat "seven" "For order 7 the critical radius lies between 1.621 and 1.62358. The exact value \
            is not known."
          [ fadeOut "formula8", create "drop7" |>.during (1 / 2), fadeIn "mark7", fadeIn "glass",
            together [create "under", fadeIn "underWord"], fadeIn "underTick",
            together [create "over", fadeIn "overWord"], fadeIn "overTick",
            together [fadeIn "gap", fadeIn "gapWord"] ],
        beat "nine" "For the orders 9 and 11 there are only computed values: open rings, no proof."
          ([ allIn showTime (fadeIn "formula8" :: glassParts.map fadeOut) ] ++
            [9, 11].map fun n => seq [create (dropOf n) |>.during (1 / 2),
              together [fadeIn (markOf n), fadeIn s!"about{n}"]]),
        beat "curve" "Proved: no critical radius lies below this curve."
          [ allIn showTime (fadeOut "six" :: [5, 7, 8, 9, 10, 11, 12].map fun n =>
              fadeOut (dropOf n)), fadeIn "none",
            create "nearCurve" |>.during 2, fadeIn "curveWord",
            together [fadeIn "below", fadeIn "belowWord"] ],
        beat "large" "Now the orders up to 60. The new points are computed, not proved. All points \
            come down to the curve, and both go down to 1."
          [ allIn showTime ([5, 8, 10, 12].map (fun n => fadeOut s!"formula{n}") ++
              [9, 11].map (fun n => fadeOut s!"about{n}") ++
              (List.range 8).map (fun i => fadeOut s!"order{i + 5}") ++
              [fadeOut "curveWord", fadeOut "belowWord", fadeOut "none"]),
            allIn (12 / 5) (squeezed.map fun n => applyMatrix n (num squeeze) 0 0 1),
            together [fadeIn "wideOrders", fadeIn "computedWord"] ],
        beat "band" "From order 25 on this much is proved: the critical radius lies in the band. \
            For large orders the band closes."
          [ create "bandEdge" |>.during 2, together [fadeIn "band", fadeIn "bandWord"] ] ] }

end TDCSGFigures.Films.SurveyAndProof
