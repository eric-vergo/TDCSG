/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films

/-!
# The films: their steps, and what they draw against the facts

Each film must pass the checks of PILean's scene engine, end every step with a named pause point that
has a caption, and rest long enough for the caption to be read. The places that the films draw are
compared with the facts they show. The lines marked "altered" change one thing and require that the
check then fails.
-/

namespace TDCSGTests.Films

open PILean PILean.Exact PILean.Scene TDCSGFigures TDCSGFigures.Films TDCSGFigures.Films.Walls
open PILean.Picture.Vec TDCSGFigures.Examples

/-! ### The steps -/

/-- What is wrong with the steps of a film. -/
def stepErrors (s : Scene Num) : List String :=
  let ps := s.pauses
  let starts := 0 :: ps.map (·.2.1)
  s.check.map (fun p => toString (repr p)) ++
    (if ps.isEmpty then ["no step"] else []) ++
    (if s.poster.isNone then ["no still"] else []) ++
    (if (ps.getLast?.map (·.2.1)) == some s.dur then []
      else ["the film goes on after its last step"]) ++
    (ps.zip starts).filterMap fun ((n, t, caption), t₀) =>
      if caption.isEmpty then some s!"{n}: no caption"
      else if t - t₀ < readTime caption then some s!"{n}: too short for its caption"
      else none

#guard films.all fun f => stepErrors f.scene == []
#guard (films.map (·.name)).Nodup

-- Altered: a still that is no step, and a step that ends with its last move.
#guard stepErrors (withPoster tipAndLine "nowhere") == ["no still"]
#guard stepErrors { tipAndLine with play := tipAndLine.play ++ [wait 1] } ==
  ["the film goes on after its last step"]
#guard stepErrors (withPoster { tipAndLine with
  play := [fadeOut "windowWord", pause "one" "A caption of seven words needs time."] } "one") ==
    ["one: too short for its caption"]

/-- Whether the picture of the film is as wide as the style says and a whole number of pixels high. -/
def wholePixels (s : Scene Num) : Bool :=
  s.width == filmWidth && (520 / s.frame.aspect).den == 1

#guard films.all fun f => wholePixels f.scene
-- Altered: a frame that gives a height of 517.58 pixels.
#guard !wholePixels { tipAndLine with frame := { height := 107 / 25, aspect := 215 / 214 } }

/-! ### The tip and the line -/

/-- Whether two numbers differ by less than `2⁻²⁰`. -/
def close (x y : Num) : Bool :=
  klt (x - y) (num (1 / 2 ^ 20)) && klt (y - x) (num (1 / 2 ^ 20))

/-- Whether the corners of the lens lie on the window's edge and on the edge of its copy. -/
def cornersFit (r : Rat) (copy : Pt) : Bool :=
  [1, -1].all fun e => close (vnormSq (corner r e)) (num (r * r / 4)) &&
    close (vnormSq (vsub (corner r e) copy)) (num (r * r / 4))

#guard radiusKeys.all fun (r, _) => cornersFit r (arrow5 1)
-- Altered: a copy of the window that is moved by another arrow.
#guard radiusKeys.all fun (r, _) => !cornersFit r (arrow5 2)

/-- The way from the tip of the lens to the line. -/
def gap (r : Rat) : Num := lineOf r - (corner r 1).1

-- The tip is left of the line at every radius of the film, and nearer at each larger radius.
#guard [9 / 5, 2, enterRadius, 21 / 10, 213 / 100].all fun r => klt (num 0) (gap r)
#guard klt (gap 2) (gap (9 / 5)) && klt (gap (21 / 10)) (gap 2) &&
  klt (gap (213 / 100)) (gap (21 / 10)) && klt (gap lastRadius) (gap (213 / 100))
-- At the last radius less than `10⁻⁶` is left. Altered: at 2.15 the tip has passed the line.
#guard klt (gap lastRadius) (num (1 / 10 ^ 6)) && klt (num (-1 / 10 ^ 6)) (gap lastRadius)
#guard klt (gap (215 / 100)) (num (-1 / 10 ^ 4))

-- Of the five steps of the first center only the straight one stays, and of the places to which the
-- center wanders those in the lens are the ones from which the slanted step stays.
#guard (List.range 5).filter (fun j => isInside (213 / 100) (vsub firstPlace (arrow5 j))) == [0]
#guard (wander.map fun (p, q) =>
  isInside (213 / 100) (vsub (num p, num (2 * q) * (arrow5 1).2) (arrow5 1))).contains true
#guard (wander.map fun (p, q) =>
  isInside (213 / 100) (vsub (num p, num (2 * q) * (arrow5 1).2) (arrow5 1))).contains false

-- The line is outside the window at 2.083 and inside at 2.084, and these radii have a step.
#guard klt (edgeOf enterRadius) (lineOf enterRadius)
#guard klt (lineOf (2084 / 1000)) (edgeOf (2084 / 1000))
#guard tipAndLine.pauses.map (·.1) ==
  ["five", "wander", "lens", "tip", "line", "small", "enter", "grow", "touch"]

/-- Whether a right center at `p` is in the window beyond the line, and only its straight step
stays. -/
def isDeadBeyond (r : Rat) (p : Pt) : Bool :=
  isInside r p && klt (lineOf r) p.1 &&
    (List.range 5).filter (fun j => isInside r (vsub p (arrow5 j))) == [0]

#guard isDeadBeyond radius beyondPlace
-- Altered: a center at the same height, left of the line.
#guard !isDeadBeyond radius (spot (105 / 100) (23 / 200))

/-- Whether the inset at the radius `r` with the magnification `k` shows the place `p`. -/
def isShown (r k : Rat) (p : Pt) : Bool :=
  let m := tipMagnifier fun x => if x == "r" then r else k
  klt (vnormSq (vsub p m.source)) (num ((m.radius / m.factor) ^ 2))

-- The inset shows the tip and the center beyond the line together, and where the line enters.
#guard isShown radius 18 (corner radius 1) && isShown radius 18 beyondPlace
#guard isShown enterRadius 4 (edgeOf enterRadius, num 0) &&
  isShown enterRadius 4 (corner enterRadius 1)
-- Altered: at 25 times the center is outside the inset.
#guard !isShown radius 25 beyondPlace

/-! ### The walk meets a wall -/

/-- Whether a line of the comb of the floor `u` is at `x`. -/
def hasLine (u : Rat) (x : Num) : Bool :=
  (intsFrom (-3) 7).any fun k => !klt (combAt u k) x && !klt x (combAt u k)

/-- The number of the lines of the comb of the floor `u` that lie in the strip. -/
def inStrip (u : Rat) : Nat :=
  ((intsFrom (-3) 7).filter fun k => klt (combAt u k) stripHalf && klt (-combAt u k) stripHalf).length

#guard hasLine (-1) stairMiddle
-- Altered: the comb of the floor above has no line there.
#guard !hasLine 0 stairMiddle
#guard [2, 1, 0, -1].map inStrip == [1, 1, 1, 0]
-- The stair is outside the strip, by less than 0.003, and inside the limit.
#guard klt stairMiddle (-stripHalf) && klt (-stripHalf - stairMiddle) (num (3 / 1000)) &&
  klt (-stairLimit) stairMiddle
-- The dead end is in the window, and the ends of its four other steps are not.
#guard isInside (213 / 100) (turnedPlace deadEnd) &&
  failedPlaces.all fun n => !isInside (213 / 100) (turnedPlace n)
-- Every line of the comb that meets the window is drawn.
#guard [2, 1, 0, -1].all fun (u : Rat) => klt (combAt u (-3)) (-rim) && klt rim (combAt u 3)

end TDCSGTests.Films
