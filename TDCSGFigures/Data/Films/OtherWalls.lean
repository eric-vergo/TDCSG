/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Common

/-!
# Data of the films of the chapter on walls for the orders 8, 10 and 12

The running example of *One wall per direction*: order 8, `r = 1.70`, the walk from `0.849 i` in the
disk of radius `0.85`, in `ℚ(√2)`. A vertex is a position together with the center in use; the
steps add an eighth root of unity in the one state and subtract it in the other. A position is
`0.849 i + c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³`, `ζ = e^{2πi/8}`, and its height is
`0.849 + h √2/2 + k` with the counters `h = c₁ + c₃` and `k = c₂` (`height_eq`).

* `walk`: the 64 vertices, layer by layer; `edges`: the 80 edges.
* `mark`, `corrected`: the marks of the cap and of its copy one step lower, with their mirror
  images, and the corrected counter `h - mark`.
* `lineOf`, `stripHalf`, `isWall`: the lines on which the steps of height `√2/2` have their
  midpoints, and the walls of the corrected counter.
* `turnedHeight` and what follows it: the same picture turned by an eighth.
* `cornerEight` and what follows it: the forbidden step, and the corners of the three caps.

The notation is that of `notes/coordinate-barriers.md`. The finite halves are
`TDCSG.CriticalRadius.finite_GG_eight_of_lt` and its companions.
-/

namespace TDCSGFigures.Films.OtherWalls

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Films

/-- A real number of `ℚ(√2)`. -/
abbrev Q2 := QSqrt 2

/-- The rational `q` in `ℚ(√2)`. -/
def rat2 (q : Rat) : Q2 := ⟨q, 0⟩

/-- `√2/2`, the height `A` of a slanted step, and also its sideways part `U`. -/
def slant : Q2 := ⟨0, 1 / 2⟩

/-! ### The walk -/

/-- The radius `1.70` of the disks. -/
def radius : Rat := 17 / 10

/-- The height `0.849` of the starting position `0.849 i`. -/
def startHeight : Rat := 849 / 1000

/-- A vertex of the walk: the coefficients `c₀, c₁, c₂, c₃` of its position, and whether the next
step subtracts a root of unity instead of adding it. -/
structure Vertex where
  /-- The coefficients of `1, ζ, ζ², ζ³`. -/
  c : List Int
  /-- The center in use: `false` when the next step adds a root of unity. -/
  back : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Vertex

/-- The coefficient number `i`. -/
def coeff (v : Vertex) (i : Nat) : Int := v.c.getD i 0

/-- The counter `h` of the steps of height `√2/2`. -/
def h (v : Vertex) : Int := v.coeff 1 + v.coeff 3

/-- The counter `k` of the steps of height `1`. -/
def k (v : Vertex) : Int := v.coeff 2

/-- The height of the position, its imaginary part. -/
def height (v : Vertex) : Q2 := rat2 (startHeight + v.k) + slant * rat2 v.h

/-- The sideways part of the position, its real part. -/
def side (v : Vertex) : Q2 := rat2 (v.coeff 0) + slant * rat2 (v.coeff 1 - v.coeff 3)

/-- Whether the position lies in the disk of radius `r/2`. -/
def inDisk (v : Vertex) : Bool :=
  QSqrt.le (v.height * v.height + v.side * v.side) (rat2 (radius * radius / 4))

/-- The vertex after the step number `j < 8`, along `ζʲ` or, in the other state, along `-ζʲ`. -/
def step (v : Vertex) (j : Nat) : Vertex :=
  let e : Int := if (j < 4) != v.back then 1 else -1
  ⟨v.c.modify (j % 4) (· + e), !v.back⟩

/-- The neighbours of the vertex: the ends of its eight steps that lie in the disk. -/
def neighbours (v : Vertex) : List Vertex := ((List.range 8).map v.step).filter inDisk

end Vertex

/-- The start `0.849 i`. -/
def start : Vertex := ⟨[0, 0, 0, 0], false⟩

/-- The layers of a breadth-first search, from the layer `current` on, `previous` being the one
before it; `none` if `fuel` layers do not end it. A step changes the state, so a new vertex beside a
layer lies in the next one. -/
def layersFrom : (fuel : Nat) → (previous current : List Vertex) → Option (List (List Vertex))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, previous, current =>
    let next := (current.flatMap Vertex.neighbours).foldl
      (fun acc v => if previous.contains v || acc.contains v then acc else acc ++ [v]) []
    (layersFrom fuel current next).map (current :: ·)

/-- The layers of the walk from the start. -/
def layers : List (List Vertex) := (layersFrom 32 [] [start]).getD []

/-- The vertices of the walk. -/
def walk : List Vertex := layers.flatten

/-- The edges: each vertex that adds, with the numbers of its steps that stay in the disk. -/
def edges : List (Vertex × Vertex) :=
  (walk.filter (!·.back)).flatMap fun v => v.neighbours.map (v, ·)

/-- **The walk has 64 vertices** at 64 different positions, in 16 layers, and 80 edges. -/
theorem walk_spec :
    (layersFrom 32 [] [start]).map (·.map List.length) =
        some [1, 3, 3, 3, 6, 6, 4, 4, 6, 6, 6, 5, 5, 4, 1, 1] ∧
      walk.length = 64 ∧ allDistinct (walk.map (·.c)) = true ∧ edges.length = 80 := by
  decide +kernel

/-- The sideways part and the height of a position are the coordinates of
`0.849 i + c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³`, for the 64 vertices. -/
theorem height_eq : walk.all (fun v =>
    let z := combine basis8 v.c.toArray
    v.side == z.1 && v.height == rat2 startHeight + z.2) = true := by
  decide +kernel

/-- The step number `j` changes the height by `±√2/2` when `j` is odd, by `±1` when `j` is `2` or
`6`, and not at all when `j` is `0` or `4`: of the eight steps four are slanted, two are vertical
and two horizontal. -/
theorem step_heights :
    (List.range 8).map (fun j => (start.step j).height - start.height) =
      [rat2 0, slant, rat2 1, slant, rat2 0, -slant, rat2 (-1), -slant] := by
  decide +kernel

/-! ### Marks and the corrected counter -/

/-- The threshold `T = 0.848` of the caps, just below the corner `X = 1/2 + √2/4`. -/
def threshold : Rat := 106 / 125

/-- The half width `Y = 3√2/4 - 1 ≈ 0.061` that the caps never exceed. -/
def capHalf : Q2 := ⟨-1, 3 / 4⟩

/-- The threshold serves the proof at `r = 1.70`, with `R = r/2 = 0.85`: the part of the disk above
it is narrower than `Y`; a slanted step up from it leaves the disk; and so does a slanted step up
from the copy of the cap one step of height `1` lower. -/
theorem threshold_spec :
    1 / 2 < threshold ∧ QSqrt.lt (rat2 threshold) ⟨1 / 2, 1 / 4⟩ = true ∧ threshold < radius / 2 ∧
      QSqrt.lt (rat2 (radius * radius / 4))
        (rat2 (threshold * threshold) + capHalf * capHalf) = true ∧
      QSqrt.lt (rat2 (radius / 2)) (rat2 threshold + slant) = true ∧
      (let up := rat2 (threshold - 1) + slant
        let out := slant - capHalf
        QSqrt.lt (rat2 0) up = true ∧
          QSqrt.lt (rat2 (radius * radius / 4)) (up * up + out * out) = true) := by
  decide +kernel

/-- Whether a position at height `x` is in the cap at the top, or in its copy one step of height `1`
lower. The width needs no test: `cap_width`. -/
def inCap (x : Q2) : Bool :=
  QSqrt.le (rat2 threshold) x ||
    QSqrt.le (rat2 (threshold - 1)) x && QSqrt.le x (rat2 (radius / 2 - 1))

/-- The mark of a position at height `x` and sideways part `y`: `1` in the cap and in its lower
copy, `-1` in their mirror images, and `0` elsewhere. -/
def markAt (x y : Q2) : Int :=
  if QSqrt.le (y * y) (capHalf * capHalf) then
    if inCap x then 1 else if inCap (-x) then -1 else 0
  else 0

/-- The mark of a vertex. -/
def mark (v : Vertex) : Int := markAt v.height v.side

/-- The corrected counter `h - mark`. -/
def corrected (v : Vertex) : Int := v.h - mark v

/-- Two positions of the walk are marked: the start, in the cap, and the position one step lower, in
its copy. No unmarked position is as high as the threshold, or as low as its mirror image. -/
theorem marked_vertices :
    walk.filter (mark · != 0) = [start, start.step 6] ∧ mark start = 1 ∧ mark (start.step 6) = 1 ∧
      walk.all (fun v => mark v != 0 || QSqrt.lt v.height (rat2 threshold) &&
        QSqrt.lt (rat2 (-threshold)) v.height) = true := by
  decide +kernel

/-- **The correction.** The corrected counter does not move along an edge with a marked end. Along
every other edge it moves as `h` does. -/
theorem corrected_edges :
    edges.all (fun (v, w) =>
      if mark v != 0 || mark w != 0 then corrected v == corrected w
      else corrected w - corrected v == w.h - v.h) = true := by
  decide +kernel

/-- *A visit to the cap*: from a slanted neighbour of the start up into the cap, down to its copy,
up again, and out along the other slanted step. -/
def capVisit : List Vertex :=
  [start.step 5, start, start.step 6, start, start.step 7]

/-- **The cap is no dead end**, and the correction hides the visit. Each step of the visit is an
edge; the walk leaves the cap by another step than it came. The counter `h` goes `-1, 0, 0, 0, -1`,
the marks are `0, 1, 1, 1, 0`, and the corrected counter stays at `-1`. Both ends of the slanted
step into the cap have three neighbours. -/
theorem capVisit_spec :
    (capVisit.zip capVisit.tail).all (fun (v, w) => v.neighbours.contains w) = true ∧
      capVisit.map (·.h) = [-1, 0, 0, 0, -1] ∧ capVisit.map mark = [0, 1, 1, 1, 0] ∧
      capVisit.map corrected = [-1, -1, -1, -1, -1] ∧
      [start.step 5, start, start.step 7].map (·.neighbours.length) = [3, 3, 3] ∧
      (start.step 5 == start.step 7) = false := by
  decide +kernel

/-- Both counters on the walk: `h` runs from `-8` to `0`, `k` from `-1` to `5`, and the corrected
counter from `-8` to `-1`. -/
theorem counter_ranges :
    (walk.map (·.h)).min? = some (-8) ∧ (walk.map (·.h)).max? = some 0 ∧
      (walk.map (·.k)).min? = some (-1) ∧ (walk.map (·.k)).max? = some 5 ∧
      (walk.map corrected).min? = some (-8) ∧ (walk.map corrected).max? = some (-1) := by
  decide +kernel

/-! ### Lines, strip and walls -/

/-- The line number `k` of the floor `m`, a height: the steps from `h = m` to `h = m + 1` have their
midpoints on the lines `x₀ + (m + 1/2) √2/2 + k`. They are `1` apart. The first argument is the
height `x₀` of the starting position. -/
def lineOf (x₀ : Q2) (m k : Int) : Q2 := x₀ + slant * rat2 (m + 1 / 2) + rat2 k

/-- Half the width of the strip: a slanted step between two unmarked positions has its midpoint at a
height below `T - √2/4 ≈ 0.4944`, a little less than half the distance of the lines. -/
def stripHalf : Q2 := rat2 threshold - ⟨0, 1 / 4⟩

/-- The heights of the lines of the floor `m` between `-1` and `1`. A floor has lines `1` apart, and
one of the numbers `k` near `-(x₀ + (m + 1/2) √2/2)` gives the line nearest to `0`; `k` runs through
the eight integers around `-(0.7072 m)`. -/
def linesNear (x₀ : Q2) (m : Int) : List Q2 :=
  ((intsFrom (-(7072 * m) / 10000 - 4) 8).map (lineOf x₀ m)).filter fun s =>
    QSqrt.lt (rat2 (-1)) s && QSqrt.lt s (rat2 1)

/-- Whether the floor `m` is a wall: it has two lines between `-1` and `1`, one on each side of the
center, and neither is in the strip. -/
def isWall (x₀ : Q2) (m : Int) : Bool :=
  let ls := linesNear x₀ m
  ls.length == 2 && ls.all fun s => !(QSqrt.le s stripHalf && QSqrt.le (-stripHalf) s)

/-- `linesNear` misses no line: on every floor from `-60` to `60` it finds the two lines between
`-1` and `1`, which are `1` apart. The strip is narrower than this distance by between `0.011` and
`0.012`. -/
theorem linesNear_spec :
    (intsFrom (-60) 121).all (fun m =>
        match linesNear (rat2 startHeight) m with
        | [s, t] => t - s == rat2 1
        | _ => false) = true ∧
      isBetween (11 / 1000) (12 / 1000) (rat2 1 - stripHalf * rat2 2) = true := by
  decide +kernel

/-- The midpoints of the slanted edges between unmarked positions lie in the strip, on the lines of
their floors. The midpoint of the step into the cap is on a line of floor `-1` at a height between
`0.4954` and `0.4955`, outside the strip. -/
theorem midpoints_strip :
    edges.all (fun (v, w) =>
        let s := (v.height + w.height) * rat2 (1 / 2)
        (v.h == w.h || (linesNear (rat2 startHeight) (min v.h w.h)).contains s) &&
          (v.h == w.h || mark v != 0 || mark w != 0 ||
            QSqrt.lt s stripHalf && QSqrt.lt (-stripHalf) s)) = true ∧
      let s := (start.height + (start.step 5).height) * rat2 (1 / 2)
      isBetween (4954 / 10000) (4955 / 10000) s = true ∧ QSqrt.lt stripHalf s = true := by
  decide +kernel

/-- **The walls of the first direction.** Among the floors `-60, …, 60` the walls are `-42` and
`-1`. The corrected counter starts at `-1` and never gets to `0`, though `h` does. On the walk it
stays above the lower wall, `-8` being its least value. -/
theorem walls_first :
    (intsFrom (-60) 121).filter (isWall (rat2 startHeight)) = [-42, -1] := by
  decide +kernel

/-! ### The second direction -/

/-- The height of the position after the picture is turned by an eighth, multiplied by `ζ`:
`(0.849 + c₀ + c₂) √2/2 + c₁`. -/
def turnedHeight (v : Vertex) : Q2 :=
  slant * rat2 (startHeight + (v.coeff 0 + v.coeff 2)) + rat2 (v.coeff 1)

/-- The sideways part after the same turn: `(c₀ - 0.849 - c₂) √2/2 - c₃`. -/
def turnedSide (v : Vertex) : Q2 :=
  slant * rat2 (v.coeff 0 - v.coeff 2 - startHeight) - rat2 (v.coeff 3)

/-- The counter of the slanted steps in the turned picture. -/
def turnedH (v : Vertex) : Int := v.coeff 0 + v.coeff 2

/-- The turned coordinates are those of the position multiplied by `ζ = (1 + i) √2/2`. In the turned
picture no position is marked, and the counter runs from `-2` to `6`, between the walls `-36` and
`63`, the nearest ones on the floors `-70, …, 70`. -/
theorem turned_spec :
    walk.all (fun v => cmul (v.side, v.height) (slant, slant) ==
        (turnedSide v, turnedHeight v)) = true ∧
      walk.all (fun v => markAt (turnedHeight v) (turnedSide v) == 0) = true ∧
      (walk.map turnedH).min? = some (-2) ∧ (walk.map turnedH).max? = some 6 ∧
      (intsFrom (-70) 141).filter (isWall (slant * rat2 startHeight)) = [-36, 63] := by
  decide +kernel

/-- **Two directions fix the place**: the counters of both directions, `(h, k)` and `(h', k')`,
determine the four coefficients of a position. -/
theorem coefficients_of_counters (v : Vertex) :
    v.coeff 2 = v.k ∧ v.coeff 0 = turnedH v - v.k ∧ v.coeff 3 = v.h - v.coeff 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [turnedH, Vertex.k, Int.add_sub_cancel]
  · rw [Vertex.h, Int.add_comm, Int.add_sub_cancel]

/-! ### A long path -/

/-- The numbers of the steps of a shortest path from the start to the last layer. -/
def farSteps : List Nat := [5, 3, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 5, 3, 2]

/-- The path from the start to the last layer. -/
def farPath : List Vertex := farSteps.scanl Vertex.step start

/-- The path has 15 steps, all in the disk, and ends in the last layer. The counter `h` goes down
from `0` to `-8` along it, never up; the corrected counter differs from it at the start only. -/
theorem farPath_spec :
    (farPath.zip farPath.tail).all (fun (v, w) => v.neighbours.contains w) = true ∧
      farPath.length = 16 ∧ (layers.getLast?.any fun l => l == farPath.drop 15) = true ∧
      farPath.map (·.h) = [0, -1, -2, -2, -3, -3, -3, -4, -5, -5, -5, -6, -6, -7, -8, -8] ∧
      farPath.map corrected = -1 :: (farPath.map (·.h)).tail := by
  decide +kernel

/-! ### The forbidden step and the three caps -/

/-- The corner `(X, Y)` of the cap of order 8 at the critical radius, height first:
`X = 1/2 + √2/4 ≈ 0.854`, `Y = 3√2/4 - 1 ≈ 0.061`. -/
def cornerEight : Q2 × Q2 := (⟨1 / 2, 1 / 4⟩, capHalf)

/-- The dotted step of step 8: from the corner of the lower copy of the cap, one slanted step up. -/
def forbidden : (Q2 × Q2) × (Q2 × Q2) :=
  let (x, y) := cornerEight
  ((x - rat2 1, y), (x - rat2 1 + slant, y - slant))

/-- **The forbidden step** ends at the squared distance `(10 - 5√2)/4` from the center, exactly half
the critical radius, as does the corner of the cap. At `r = 1.70` this end is outside the rim, which
is at `0.85`, by between `0.0057` and `0.0058`. -/
theorem forbidden_spec :
    distSq forbidden.2 (rat2 0, rat2 0) = ⟨5 / 2, -5 / 4⟩ ∧
      distSq cornerEight (rat2 0, rat2 0) = ⟨5 / 2, -5 / 4⟩ ∧
      isBetween ((8557 / 10000) * (8557 / 10000)) ((8558 / 10000) * (8558 / 10000))
        (⟨5 / 2, -5 / 4⟩ : Q2) = true ∧ radius / 2 = 85 / 100 := by
  decide +kernel

/-- The true size of the cap at `r = 1.70` above the threshold: `0.002` deep and between `0.116` and
`0.117` wide. The film draws it deeper. -/
theorem cap_width :
    radius / 2 - threshold = 2 / 1000 ∧
      (58 / 1000 : Rat) * (58 / 1000) < radius * radius / 4 - threshold * threshold ∧
      radius * radius / 4 - threshold * threshold < (585 / 10000) * (585 / 10000) := by
  decide +kernel

/-- *Illustration.* The height at which the film cuts off the caps it draws, instead of
`T = 0.848`. -/
def drawnThreshold : Rat := 4 / 5

/-- The corner of the cap of order 10: `X = (sin 72° + sin 36°)/2 = √(5/16 + √5/8)` and
`Y = φ/2 - 3/4`. -/
def cornerTen : SqrtOf QSqrt5 × QSqrt5 := (⟨⟨5 / 16, 1 / 8⟩⟩, ⟨-1 / 2, 1 / 4⟩)

/-- The corner of the cap of order 12: `X = (√3 + 1)/4` and `Y = (9 - 5√3)/4`. -/
def cornerTwelve : QSqrt 3 × QSqrt 3 := (⟨1 / 4, 1 / 4⟩, ⟨9 / 4, -5 / 4⟩)

/-- **The three caps.** Each corner lies on the circle of half the critical radius, `X² + Y² = R²`
with `4 R² = 10 - 5√2`, `4 - φ`, `40 - 22√3`. The corners are, to a unit of the third place,
`(0.854, 0.061)`, `(0.769, 0.059)` and `(0.683, 0.085)`. -/
theorem corners :
    distSq cornerEight (rat2 0, rat2 0) * rat2 4 = ⟨10, -5⟩ ∧
      (cornerTen.1.radicand + cornerTen.2 * cornerTen.2) * rat 4 = fourMinusPhi ∧
      distSq cornerTwelve (⟨0, 0⟩, ⟨0, 0⟩) * ⟨4, 0⟩ = ⟨40, -22⟩ ∧
      isBetween (853 / 1000) (854 / 1000) cornerEight.1 = true ∧
      isBetween (60 / 1000) (61 / 1000) cornerEight.2 = true ∧
      isBetween (769 / 1000 * (769 / 1000)) (770 / 1000 * (770 / 1000)) cornerTen.1.radicand =
        true ∧
      isBetween (59 / 1000) (591 / 10000) cornerTen.2 = true ∧
      isBetween (683 / 1000) (6831 / 10000) cornerTwelve.1 = true ∧
      isBetween (84 / 1000) (85 / 1000) cornerTwelve.2 = true := by
  decide +kernel

end TDCSGFigures.Films.OtherWalls
