/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Walls
import TDCSGFigures.Films.Style

/-!
# The film "The tip and the line"

From a right center far enough to the right, every step but the straight one leaves the window. The
places from which a slanted step stays in the window form a lens, the window met with its copy moved
back by the step. The lens ends at a tip, and beyond the line `κ - η`, a little to the right of the
tip, a right center is a dead end. As the disks grow, the tip comes closer to the line, and at the
critical radius it touches the line.

The origin is the center of the window. At every radius the window, its moved copy, the line and the
steps are exact. The tip of the lens has a square root that the field of the film does not hold;
it is drawn less than `2⁻²⁴` from its place. The last radius is the rational number `lastRadius`,
less than `10⁻⁹` below the critical one (`lastRadius_near`).

## Main definitions

* `tipAndLine`: the film.
-/

namespace TDCSGFigures.Films.Walls

open PILean PILean.Exact PILean.Picture PILean.Picture.Vec PILean.Scene
open TDCSGFigures.Examples

/-! ### What is drawn at the radius `r` -/

/-- The window's edge, at the radius `r` of the disks. -/
def edgeOf (r : Rat) : Num := num (r / 2)

/-- Whether the place lies in the window. -/
def isInside (r : Rat) (v : Pt) : Bool := !klt (num (r * r / 4)) (vnormSq v)

/-- The line `κ - η`. -/
def lineOf (r : Rat) : Num := ofSqrt5 (cutLine (rat (r * r)))

/-- The corner of the lens on the right (`e = 1`) or on the left (`e = -1`), for the slanted step
`-ζ`: `ζ/2 + e √(r² - 1)/2 · (sin 72°, -cos 72°)`, the square root rounded. -/
def corner (r : Rat) (e : Rat) : Pt :=
  let u := arrow5 1
  vadd (vsmul (num (1 / 2)) u) (vsmul (num (e * sqrtNear (r * r - 1) / 2)) (u.2, -u.1))

/-- The point `p` reflected in the horizontal axis. -/
def mirrored (p : Pt) : Pt := (p.1, -p.2)

/-- The lens of the slanted step `-ζ`: the window met with the window moved by `ζ`. -/
def lensShape (r : Rat) : Path (Coord Num) :=
  Path.start (.pt (corner r 1))
    |>.arcTo (.pt middle) (.pt (corner r (-1)))
    |>.arcTo (.pt (arrow5 1)) (.pt (corner r 1)) |>.close

/-- The lens of the other slanted step, `-ζ⁴`. -/
def lensMirrored (r : Rat) : Path (Coord Num) :=
  Path.start (.pt (mirrored (corner r 1)))
    |>.arcTo (.pt middle) (.pt (mirrored (corner r (-1)))) false
    |>.arcTo (.pt (mirrored (arrow5 1))) (.pt (mirrored (corner r 1))) false |>.close

/-- The part of the window beyond the line, when the line meets the window. -/
def beyond (r : Rat) : List (Elem Num) :=
  let x := lineOf r
  if klt x (edgeOf r) then
    let y := num (sqrtNear ((vnormSq (edgeOf r, num 0) - x * x).near 32))
    [region (draw (Path.start (.pt (x, -y)) |>.arcTo (.pt middle) (.pt (x, y)) |>.close))
      (ink goodRole) (3 / 10)]
  else []

/-- The outline of the other lens inside the window: an arc of the window moved by `ζ⁴`. The rest of
that circle reaches below the picture. -/
def arcMirrored (r : Rat) : Elem Num :=
  draw (Path.start (.pt (mirrored (corner r (-1))))
    |>.arcTo (.pt (mirrored (arrow5 1))) (.pt (mirrored (corner r 1))) false)
    |>.stroke (ink lensRole)

/-- The line, from the height `lo` to the height `hi`. -/
def lineAt (r lo hi : Rat) : Elem Num :=
  segment (.pt (lineOf r, num lo)) (.pt (lineOf r, num hi)) |>.stroke (ink goodRole)
    |>.width boldLine

/-- The mark of a tip, of the size `d`. -/
def tipMark (p : Pt) (d : Rat := 5) : Elem Num := marker p .circle d (ink lensRole)

/-- A place beyond the line at `r = 2.13`, near enough to the tip to be in the inset with it. -/
def beyondPlace : Pt := spot (10563 / 10000) (23 / 200)

/-- A right center at `beyondPlace` with its two slanted steps, which leave the window. -/
def deadCenter : List (Elem Num) :=
  let ends := [1, 4].map fun j => vsub beyondPlace (arrow5 j)
  ends.map (stepLine beyondPlace · false) ++ ends.map openEnd ++ [rightCenter beyondPlace]

/-- A rational number just below the critical radius `√(3 + φ)`. -/
def lastRadius : Rat := 2148961141 / 1000000000

/-- `lastRadius` is less than `10⁻⁹` below the critical radius. -/
theorem lastRadius_near :
    QSqrt.lt (rat (lastRadius * lastRadius)) threePlusPhi = true ∧
      QSqrt.lt threePlusPhi (rat ((lastRadius + 1 / 10 ^ 9) * (lastRadius + 1 / 10 ^ 9))) = true := by
  decide +kernel

/-! ### The film -/

/-- The place of the wandering center, `(p, 2 q sin 72°)` for the tracked values `p` and `q`. -/
def wanderer (v : String → Rat) : Pt :=
  (num (v "p"), num (2 * v "q") * (arrow5 1).2)

/-- The inset of the film: the tip of the lens stays at one place of it. -/
def tipMagnifier (v : String → Rat) : Magnifier :=
  let k := v "factor"
  { source := vadd (corner (v "r") 1) (spot (1 / 10 / k) (-31 / 50 / k))
    factor := k, center := spot (203 / 100) (-7 / 20), radius := 4 / 5 }

/-- The radius at which the line enters the window, to three places (`cutLine_enters`). -/
def enterRadius : Rat := 2083 / 1000

/-- The radii of the last four steps, each with its words and the magnification of the inset. -/
def radiusKeys : List (Rat × String × Rat) :=
  [ (radius, "$r = 2.13$", 18), (9 / 5, "$r = 1.8$", 4), (2, "$r = 2$", 4),
    (enterRadius, "$r \\approx 2.083$", 4), (21 / 10, "$r = 2.1$", 10),
    (radius, "$r = 2.13$", 18), (lastRadius, "$r \\approx 2.149$", 18) ]

/-- The words for the key number `i`: the radius, as the object `radius-i`, and the magnification,
as the object `factor-i`. -/
def keyWords : List (Elem Num) :=
  radiusKeys.zipIdx.flatMap fun ((r, words, k), i) =>
    [ tag (spot (203 / 100) (17 / 20)) words |>.named s!"radius{i}",
      (tipMagnifier fun x => if x == "r" then r else k).words |>.named s!"factor{i}" ]

/-- What follows the tracked values: the radius `r`, the place `p`, `q` of the center, the way `moved`
of the second circle, the magnification `factor`, and the opacities of the parts: `copy` for the
second circle, `lens`, `mirror` for the lens of the other slanted step, `tip`, `cut` for the line,
`center` for the right center, `slanted` for its step, `dead` for the center beyond the line, and
`inset`. -/
def tipDerived : List ((String → Rat) → Elem Num) :=
  [ fun v => showing (v "lens") [region (draw (lensShape (v "r"))) (ink lensRole) (1 / 5)],
    fun v => showing (v "mirror")
      [ region (draw (lensMirrored (v "r"))) (ink lensRole) (1 / 5), arcMirrored (v "r"),
        tag (spot (-1 / 5) (-21 / 50)) "other lens" .center (ink lensRole) ],
    fun v => showing (v "cut")
      (beyond (v "r") ++ [ lineAt (v "r") (-6 / 5) (6 / 5),
        tag (vadd (lineOf (v "r"), num (-11 / 10)) (spot (-3 / 50) 0)) "the line" .east
          (ink goodRole) ]),
    fun v => showing (v "copy")
      [ disk (.pt (vsmul (num (v "moved")) (arrow5 1))) (edgeOf (v "r"))
          |>.stroke (ink lensRole) ],
    fun v => windowCircle middle (edgeOf (v "r")),
    fun v => showing (v "mirror") [tipMark (mirrored (corner (v "r") 1))],
    fun v => showing (v "tip") [tipMark (corner (v "r") 1)],
    fun v =>
      let a := wanderer v
      let b := vsub a (arrow5 1)
      let stays := isInside (v "r") b
      showing (v "slanted") [stepLine a b stays, if stays then leftCenter b else openEnd b],
    fun v => showing (v "center") [rightCenter (wanderer v)],
    fun v => showing (v "dead") deadCenter,
    fun v =>
      let r := v "r"
      showing (v "inset") [magnified (tipMagnifier v)
        [ region (draw (lensShape r)) (ink lensRole) (1 / 5),
          showing (v "cut") (beyond r ++ [lineAt r (-1) 1]),
          disk (.pt (arrow5 1)) (edgeOf r) |>.stroke (ink lensRole),
          windowCircle middle (edgeOf r),
          showing (v "dead") deadCenter,
          tipMark (corner r 1) 7 ] (notes := [])] ]

/-- The place `1.06` of the first step. -/
def firstPlace : Pt := place farRight

/-- The step number `j` of the first center, which goes along `-ζʲ`, as the object `step-j`. -/
def firstStep (j : Nat) : List (Elem Num) :=
  let b := vsub firstPlace (arrow5 j)
  let stays := isInside radius b
  [ stepLine firstPlace b stays |>.named s!"step{j}",
    (if stays then leftCenter b else openEnd b) |>.named s!"end{j}" ]

/-- The objects of the first center with the numbers `js` fade out. -/
def firstOut (js : List Nat) : List (Clip Num) :=
  js.flatMap fun j => [fadeOut s!"step{j}", fadeOut s!"end{j}"]

/-- The center goes to a place of `wander`. -/
def wanderTo (v : Rat × Rat) : Clip Num :=
  together [set "p" v.1, set "q" v.2] |>.during (9 / 10)

/-- The radius and the magnification go to those of the key number `i`, and the words change. -/
def growTo (i : Nat) (d : Rat := 9 / 5) : Clip Num :=
  let (r, _, k) := radiusKeys.getD i default
  seq
    [ together [fadeOut s!"radius{i - 1}", fadeOut s!"factor{i - 1}"] |>.during (3 / 10),
      together [set "r" r, set "factor" k] |>.during d,
      together [fadeIn s!"radius{i}", fadeIn s!"factor{i}"] |>.during (3 / 10) ]

/-- **The tip and the line.** -/
def tipAndLine : Scene Num := withPoster (name := "line")
  { title := "The tip and the line"
    description := "A right center far to the right in a circular window has five steps, and only \
      one of them stays in the window. The places from which a slanted step stays form a lens with a \
      tip on the right. A vertical line stands just right of the tip. As the disks grow the tip \
      moves to the line and touches it at the critical radius."
    width := filmWidth
    frame := { center := (89 / 100, 63 / 200), height := 177 / 50, aspect := 200 / 177 }
    trackers := [("r", radius), ("p", 53 / 50), ("q", 0), ("moved", 0), ("factor", 18),
      ("copy", 0), ("lens", 0), ("mirror", 0), ("tip", 0), ("cut", 0), ("center", 0),
      ("slanted", 0), ("dead", 0), ("inset", 0)]
    stage := [2, 3, 0, 4, 1].flatMap firstStep ++
      [ tag (spot 0 (-7 / 10)) "window" .center (ink windowRole) |>.named "windowWord",
        tag (spot (31 / 100) (3 / 2)) "window moved back" .center (ink lensRole)
          |>.named "copyWord",
        tag (spot (-1 / 5) (1 / 2)) "lens" .center (ink lensRole) |>.named "lensWord",
        disk (.pt (corner radius 1)) (num (3 / 20)) |>.stroke (ink lensRole) |>.named "ring" ] ++
      keyWords
    derived := tipDerived.map tracking
    play :=
      [ beat "five" "Five steps from a right center, on the right side."
          [ allIn showTime [set "center" 1],
            lagged (1 / 4) ([0, 1, 4, 2, 3].map fun j => create s!"step{j}"),
            together ([0, 1, 4, 2, 3].map fun j => fadeIn s!"end{j}") ],
        beat "wander"
          "Where can this center stand, so that the slanted step stays in the window?"
          ([ together (firstOut [0, 2, 3, 4]),
             allIn showTime (set "slanted" 1 :: firstOut [1]) ] ++
            wander.map wanderTo),
        beat "lens" "The step ends in the window exactly when it starts in the window moved back by \
            the step. So: in this lens."
          [ allIn (3 / 10) [set "copy" 1], allIn 2 [set "moved" 1],
            allIn showTime [set "lens" 1, fadeIn "copyWord", fadeIn "lensWord"] ],
        beat "tip" "The lens ends at a tip. Farther right, the slanted step always fails."
          [ allIn showTime [set "center" 0, set "slanted" 0],
            allIn showTime [set "tip" 1, create "ring"], fadeOut "ring",
            allIn showTime [set "inset" 1, fadeIn "factor0"] ],
        beat "line" "Beyond this line, a right center is always a dead end. The other slanted step \
            gives the same line."
          [ allIn showTime [set "cut" 1], wait (4 / 5),
            allIn showTime [set "copy" (1 / 4), set "mirror" 1, fadeOut "copyWord"], wait 2,
            allIn showTime [set "copy" 1, set "mirror" 0, fadeIn "copyWord"],
            allIn showTime [set "dead" 1], wait 1 ],
        beat "small" "In small disks the line lies outside the window."
          [allIn showTime [set "dead" 0], growTo 1],
        beat "enter" "At about 2.083 the line enters the window."
          [growTo 2, wait (3 / 5), growTo 3],
        beat "grow" "Larger disks push the tip toward the line."
          [growTo 4, wait (3 / 5), growTo 5],
        beat "touch" "At the critical radius the tip touches the line. There is no room left."
          [growTo 6 (12 / 5), wait 1] ] }

end TDCSGFigures.Films.Walls
