/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Walls.TipAndLine
import TDCSGFigures.Films.WallsLast.RollUp

/-!
# The film "No walls left"

The counter `n₂` of the short walk (window center `0.93`) on the circle of the film "Walls keep
coming", with the floors `-13, …, 13` as a tower. The points of the floors stay, and the disks grow:
the arc that the strip leaves free gets shorter, and the points leave it one after the other
(`rowWalls_eq`). At `r = 2.141` the nearest walls are the floors `-234` and `143` (`farWalls`). At
the critical radius the arc is a point. There the circle is unrolled: the strip is one spacing wide.

The last radius is the rational number `lastRadius`, less than `10⁻⁹` below the critical one
(`lastRadius_near`).

## Main definitions

* `noWallsLeft`: the film.
-/

namespace TDCSGFigures.Films.WallsLast

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples TDCSGFigures.Films.Walls

/-- The places on the circle of the floors `-13, …, 13` of the counter `n₂`. -/
def lastPlaces : Array Rat := ((intsFrom (-13) 27).map (placeOn shortX 2)).toArray

/-- The place on the circle of the floor `m`, for `-13 ≤ m ≤ 13`, of the counter `n₂`. -/
def lastPlace (m : Int) : Rat := lastPlaces.getD (m + 13).toNat 0

/-- The floors among `-13, …, 13` that are walls at `r = 1.8`. -/
def fourWalls : List Int := rowWalls (9 / 5)

/-- How far the point of the floor `m` is inside the arc at the radius `r`, as a part of the
circumference: positive exactly for a wall. -/
def depth (r : Rat) (m : Int) : Rat := Rat.abs (lastPlace m) - (1 / 2 - arcOf r)

/-- The numbers `-9` and `12` are farther apart on the circle than their marks. -/
def lastAside (m : Int) : Rat := if m = -9 then 1 / 125 else if m = 12 then -1 / 125 else 0

/-- The numbers of floors next to each other in the tower are a little apart. -/
def lastUp (m : Int) : Rat := if m = 12 then -1 / 40 else if m = -1 then -1 / 30 else 0

/-- How much of a wall is drawn: nothing outside the arc, and all of it from `1/500` of the
circumference inside. -/
def wallShown (r : Rat) (m : Int) : Rat := max 0 (min 1 (500 * depth r m))

/-- The highest floor that the lowered tower shows. -/
def lastReach : Nat := 240

/-! ### The inset -/

/-- The inset in the circle, which enlarges its top. -/
def topMagnifier (k : Rat) : Magnifier :=
  { source := spot 0 ringRadius, factor := k, center := spot 0 (-1 / 20), radius := 37 / 50 }

/-- The walls next to the floor `0` at `r = 2.141`. -/
def nextWalls : List Int := [-234, 143]

/-- The places on the circle of the floors `nextWalls`. -/
def nextPlaces : List Rat := nextWalls.map (placeOn shortX 2)

/-- How much of a far wall with the place `s` is drawn at the radius `r`: nothing outside the arc,
and all of it from `1/2000` of the circumference inside. -/
def nextShown (r s : Rat) : Rat := max 0 (min 1 (2000 * (Rat.abs s - (1 / 2 - arcOf r))))

/-- The two magnifications of the inset. -/
def topFactors : List Rat := [12, 40]

/-- The ends of the arc, short lines across the circle. -/
def arcEnds (a h w : Rat) : List (Elem Num) :=
  [1 / 2 - a, 1 / 2 + a].map fun s =>
    segment (.pt (onCircle s (ringRadius - h))) (.pt (onCircle s (ringRadius + h)))
      |>.stroke (ink goodRole) |>.width w

/-- The top of the circle at the radius `r`, `k` times as large, with the marks of the floors
`nextWalls` at the opacity `far`. -/
def topInset (r k far : Rat) : Elem Num :=
  let a := arcOf r
  let across := fun (s : Rat) => num k * (onCircle s).1
  magnified (topMagnifier k)
    ([ rolledPart 1 (47 / 100) (53 / 100) 4 |>.stroke (ink focusRole) |>.width 5, freeArc a ] ++
      arcEnds a (1 / 10 / k) 2 ++
      -- a marker keeps its size in the inset, unlike the outlines of `floorMark`
      [ marker (onCircle (lastPlace (-1))) .circle 7 .ink,
        shown far fun _ => nextPlaces.map fun s => marker (onCircle s) .circle 7 .ink ])
    (notes := [tag (vadd (topMagnifier k).center
      (across (lastPlace (-1)) - num (1 / 50), num (1 / 5))) "floor $-1$" .west,
      shown far fun _ => (nextWalls.zip nextPlaces).map fun (m, s) =>
        tag (vadd (topMagnifier k).center (across s, num (-1 / 5))) (signed m)])

/-! ### The unrolled line -/

/-- The radius of the window at the critical radius. -/
def lastRim : Rat := lastRadius / 2

/-- The place of the comb in the last step at the start, in spacings: that of the floor `-1`. -/
def slideStart : Rat := lastPlace (-1)

/-- The lines of the comb that is moved by `u` spacings, in the window: thick and in the color of
the strip when they are in it. -/
def slidingLines (u : Rat) : Elem Num :=
  scope ((intsFrom (-3) 6).map fun (k : Int) =>
    let s := slideStart + u + k
    let x := num (s * spacing)
    let l := segment (.pt (x, num (-6 / 5))) (.pt (x, num (6 / 5)))
    if Rat.abs s ≤ 1 / 2 then l |>.stroke (ink focusRole) |>.width (13 / 5)
    else l |>.faint |>.width (8 / 5))
    |>.clip (.disk (.pt middle) (num lastRim))

/-! ### The film -/

/-- What follows the tracked values: the radius `r`, the magnification `k`, the part `b` to which
the line is rolled up, the way `u` of the comb, and the opacities of the parts. -/
def lastDerived : List ((String → Rat) → Elem Num) :=
  [ fun v => shown (v "line") (fun _ => [tape (v "b"), tapeStrip (v "b") (1 / 2)])
      |>.onLayer .background,
    fun v => shown (v "arc")
      (fun _ => freeArc (arcOf (v "r")) :: arcEnds (arcOf (v "r")) (3 / 50) 2),
    fun v => scope (fourWalls.map fun m => shown (v "walls" * wallShown (v "r") m) fun _ =>
      (wallBar reach m :: floorTag reach m (ink goodRole) (lastUp m) ::
        wallMark (lastPlace m) m (lastAside m))),
    fun v => shown (v "inset") fun _ => [topInset (v "r") (v "k") (v "far")],
    fun v => scope ((nextWalls.zip nextPlaces).map fun (m, s) =>
      shown (v "far" * nextShown (v "r") s) fun _ =>
        [wallBar lastReach m, floorTag lastReach m (ink goodRole)]),
    fun v => shown (v "lines") fun _ =>
      [slidingLines (v "u"), tapePoints 0 (slideStart + v "u") (intsFrom (-3) 6)],
    fun v => shown (v "number") fun _ =>
      [decimal "radius" "r" (spot (-37 / 25) (17 / 10)) 3 "$r = " "$" .ink v] ]

/-- The disks grow to the radius `r`. -/
def grow (r : Rat) (d : Rat := moveTime) : Clip Num := set "r" r |>.during d

/-- **No walls left.** -/
def noWallsLeft : Scene Num := withPoster (name := "last")
  { title := "No walls left"
    description := "A circle with an arc at its top, and the floors of a counter as a tower. As \
      the disks grow, the arc gets shorter, and the walls disappear one after the other. At the \
      critical radius the arc is a point. The circle is unrolled to a line, on which the strip is \
      as wide as the spacing of the points."
    width := filmWidth
    frame := rollFrame
    trackers := [("r", 9 / 5), ("k", 12), ("b", 1), ("u", 0), ("line", 0), ("arc", 1),
      ("inset", 0), ("lines", 0), ("walls", 0), ("far", 0), ("number", 1)]
    stage :=
      [ ring |>.named "ring", scope towerFrame |>.named "frame",
        scope [towerShelves] |>.named "tower",
        scope ((intsFrom (-13) 27).map fun m => floorMark (lastPlace m)) |>.named "marks"
          |>.onLayer .foreground,
        scope [floorTag reach 13 .ink (1 / 25), floorTag reach (-13)] |>.named "ends13",
        floorTag reach 0 .ink (1 / 40) |>.named "name0",
        tag (spot 0 (-1)) "strip" .center (ink focusRole) |>.named "insideWord",
        region (polygon [.pt (spot (-spacing / 2) (-6 / 5)), .pt (spot (spacing / 2) (-6 / 5)),
            .pt (spot (spacing / 2) (6 / 5)), .pt (spot (-spacing / 2) (6 / 5))])
          (ink focusRole) (1 / 6) |>.clip (.disk (.pt middle) (num lastRim)) |>.named "band",
        tag (spot (29 / 100) (4 / 5)) "strip" .center (ink focusRole) |>.named "bandWord",
        tag (spot 0 (-33 / 25)) "window" .center (ink windowRole) |>.named "windowWord",
        tag (spot 0 (8 / 5)) "at the critical radius" |>.named "radiusWord",
        windowCircle middle (num lastRim) |>.named "window" ] ++
      topFactors.zipIdx.map fun (k, i) => (topMagnifier k).words |>.named s!"factor{i}"
    derived := lastDerived.map tracking
    play :=
      [ beat "four" "The third counter of our walk, in small disks. Four of these floors are walls."
          [ allIn 1 [set "walls" 1] ],
        beat "fewer" "Larger disks leave a shorter arc, and fewer walls."
          [ grow (19 / 10), wait 1, grow (39 / 20), wait 1, grow 2 ],
        beat "last" "Now the arc is a sliver. One of these walls is left: floor −1, which stopped \
            our walk."
          [ together [grow (213 / 100) 2, fadeOut "insideWord"],
            allIn showTime [set "inset" 1, fadeIn "factor0"] ],
        beat "none" "The disks grow a little more, and floor −1 is a wall no longer."
          [ fadeOut "factor0", set "k" 40, fadeIn "factor1", grow (2141 / 1000) 2 ],
        beat "far" "The nearest walls are now the floors −234 and 143. Below the critical radius \
            there are always more."
          [ fadeOut "ends13", allIn moveTime [lowerTo "tower" lastReach, fadeOut "tower.shelves"],
            allIn showTime [set "far" 1] ],
        beat "closed" "At the critical radius the arc closes to a point. No floor is a wall."
          [ grow lastRadius 4 ],
        beat "flat" "Unroll the circle: the strip is exactly as wide as the spacing. However the \
            lines slide, one of them is in the strip."
          [ allIn showTime (set "inset" 0 :: set "arc" 0 :: set "number" 0 ::
              ["marks", "frame", "name0", "factor1"].map fadeOut),
            set "line" 1 |>.during (1 / 10), vanish "ring",
            together [set "b" 0 |>.during 4, lookBack lineFrame 1],
            together (["window", "windowWord", "band", "bandWord", "radiusWord"].map fadeIn ++
              [set "lines" 1 |>.during fadeDur]),
            set "u" (3 / 2) |>.during 6 ] ] }

end TDCSGFigures.Films.WallsLast
