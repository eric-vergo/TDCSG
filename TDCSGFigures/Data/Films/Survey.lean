/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Data.Films.Front
import Lean.Data.Name

/-!
# Data of the films of the chapter on what else is known

* *The map of critical radii*: `exactRadii` for the orders 5, 8, 10 and 12, `sevenInterval` for the
  order 7, `numericalRadii` for the others, and the curve `g(n) = |2 - e^{2πi/n}|` below them all
  (`curveSq`, `curveSqBounds`), with the bound above it for large orders (`curveBounds`). Each entry
  has a `Status`.
* *Infinite order*: `segment`, `rounds`, `returnRounds`: the word `a b⁻¹` played again and again
  at the critical radius on a piece of the chord.
* *Percolation*: `clusterLayers`: the cluster of the point `1/2` when `z` and `w` are joined if
  `(z + w)⁵ = 1`.
* *A second threshold*: `secondThresholdSq`. *Two different disks*: `halfTurnRadiusSq`.
-/

namespace TDCSGFigures.Films.Survey

open PILean.Exact TDCSGFigures TDCSGFigures.Early TDCSGFigures.Examples TDCSGFigures.Films

/-! ### The map of critical radii -/

/-- What is known about an entry of the map. -/
inductive Status where
  /-- Proved in Lean; the theorem has the given name. -/
  | proved (theoremName : Lean.Name)
  /-- A number found by computation; the source is given. -/
  | numerical (source : String)
  /-- Proved on paper, not in Lean; the source is given. -/
  | written (source : String)
  deriving Repr, Inhabited

/-- An exact critical radius: the order, its square as `a + b √d`, and its status. -/
structure ExactRadius where
  /-- The order `n`. -/
  order : Nat
  /-- The rational part `a` of the square. -/
  a : Int
  /-- The coefficient `b` of `√d` in the square, doubled if `halves`. -/
  b : Int
  /-- The number `d` under the root. -/
  d : Nat
  /-- Whether `a` and `b` have to be halved. -/
  halves : Bool
  /-- The theorem. -/
  status : Status

/-- **The four exact values**: `√(3 + φ)`, `√(10 - 5√2)`, `√(4 - φ)`, `√(40 - 22√3)`. -/
def exactRadii : List ExactRadius :=
  [⟨5, 7, 1, 5, true, .proved `TDCSG.CriticalRadius.criticalRadius_five⟩,
    ⟨8, 10, -5, 2, false, .proved `TDCSG.CriticalRadius.criticalRadius_eight⟩,
    ⟨10, 7, -1, 5, true, .proved `TDCSG.CriticalRadius.criticalRadius_ten⟩,
    ⟨12, 40, -22, 3, false, .proved `TDCSG.CriticalRadius.criticalRadius_twelve⟩]

/-- Whether `lo² < (a + b √d) / h < hi²` for `0 < lo`, `0 < hi`, with `h = 2` if `halves` and
`h = 1` otherwise. -/
def ExactRadius.isBetween (x : ExactRadius) (lo hi : Rat) : Bool :=
  let h : Rat := if x.halves then 2 else 1
  match x.d with
  | 2 => Films.isBetween (lo * lo) (hi * hi) (⟨x.a / h, x.b / h⟩ : QSqrt 2)
  | 3 => Films.isBetween (lo * lo) (hi * hi) (⟨x.a / h, x.b / h⟩ : QSqrt 3)
  | 5 => Films.isBetween (lo * lo) (hi * hi) (⟨x.a / h, x.b / h⟩ : QSqrt5)
  | _ => false

/-- The heights of the four points, to a unit of the sixth place: `2.148961`, `1.711412`,
`1.543362` and `1.376547`. -/
theorem exactRadii_heights :
    (exactRadii.zip [2148961, 1711412, 1543362, 1376547]).all (fun (x, m) =>
      x.isBetween (((m : Nat) : Rat) / 1000000 - 1 / 1000000) ((m : Rat) / 1000000 + 1 / 1000000)) =
        true := by
  decide +kernel

/-- The bounds for the critical radius of the order 7, the first excluded and the second included,
with the theorem for each. The interval is shorter than `0.00258`. -/
def sevenInterval : (Rat × Status) × (Rat × Status) :=
  ((1621 / 1000, .proved `TDCSG.Seven.frontier_lt_criticalRadius),
    (1623576155884372 / 1000000000000000,
      .proved `TDCSG.CriticalRadius.RotationCentres.seven_upper))

/-- The bounds in the captions: the upper bound is at most `1.62358`. -/
theorem sevenInterval_bounds :
    sevenInterval.1.1 = 1621 / 1000 ∧ sevenInterval.2.1 < 162358 / 100000 ∧
      sevenInterval.2.1 - sevenInterval.1.1 < 258 / 100000 := by
  decide +kernel

/-- *Illustration.* Numerical values of the critical radii for the orders from `9` on whose value is
not known exactly, in millionths, from the table of arXiv:2302.12950. No theorem stands behind them.
From the order `33` on some of them are below the curve `g`, by less than the rounding of the
table. -/
def numericalRadii : List (Nat × Nat) :=
  [(9, 1408482), (11, 1290582), (13, 1213594), (14, 1196554), (15, 1163276), (16, 1148470), (17,
    1127509), (18, 1121505), (19, 1104246), (20, 1100581), (21, 1086016), (22, 1078162), (23,
    1072011), (24, 1071404), (25, 1061321), (26, 1056958), (27, 1052668), (28, 1049731), (29,
    1045731), (30, 1043758), (31, 1040158), (32, 1037741), (33, 1035512), (34, 1033498), (35,
    1031647), (36, 1030127), (37, 1028368), (38, 1026958), (39, 1025591), (40, 1024352), (41,
    1023174), (42, 1022142), (43, 1021105), (44, 1020197), (45, 1019279), (46, 1018459), (47,
    1017692), (48, 1016968), (49, 1016287), (50, 1015651), (51, 1015053), (52, 1014492), (53,
    1013942), (54, 1013437), (55, 1012954), (56, 1012498), (57, 1012067), (58, 1011657), (59,
    1011267), (60, 1010908), (61, 1010545), (62, 1010210), (63, 1009890), (64, 1009585), (65,
    1009294), (66, 1009018), (67, 1008750), (68, 1008499), (69, 1008253), (70, 1008020), (71,
    1007797), (72, 1007582), (73, 1007377), (74, 1007180), (75, 1006990), (76, 1006809), (77,
    1006633), (78, 1006465), (79, 1006302), (80, 1006146), (81, 1005996), (82, 1005851), (83,
    1005712), (84, 1005578), (85, 1005447), (86, 1005321), (87, 1005200), (88, 1005083), (89,
    1004970), (90, 1004860), (91, 1004754), (92, 1004652), (93, 1004552), (94, 1004456), (95,
    1004363), (96, 1004273), (97, 1004186), (98, 1004101), (99, 1004019), (100, 1003939)]

/-- The status of the entries of `numericalRadii`. -/
def numericalStatus : Status := .numerical "arXiv:2302.12950"

/-- `g(n)² = 5 - 4 cos(2π/n)` for the four orders with an exact radius, as `a + b √d`, in the form
of `exactRadii`. -/
def curveSq : List ExactRadius :=
  let low : Status := .proved `TDCSG.norm_two_sub_exp_le_criticalRadius
  [⟨5, 6, -1, 5, false, low⟩, ⟨8, 5, -2, 2, false, low⟩, ⟨10, 4, -1, 5, false, low⟩,
    ⟨12, 5, -2, 3, false, low⟩]

/-- Whether the square of `y` is less than the square of `x`, for entries with the same root. -/
def ExactRadius.isAbove (x y : ExactRadius) : Bool :=
  let h : Rat := if x.halves then 2 else 1
  match x.d with
  | 2 => QSqrt.lt (⟨y.a, y.b⟩ : QSqrt 2) ⟨x.a / h, x.b / h⟩
  | 3 => QSqrt.lt (⟨y.a, y.b⟩ : QSqrt 3) ⟨x.a / h, x.b / h⟩
  | 5 => QSqrt.lt (⟨y.a, y.b⟩ : QSqrt5) ⟨x.a / h, x.b / h⟩
  | _ => false

/-- The four entries of `curveSq` are `|2 - ζ|²` for the root `ζ` of unity of the order, and the
four exact points lie strictly above the curve. -/
theorem exact_above_curve :
    (Zeta5.ofInt 2 - zeta 1).normSq = ⟨6, -1⟩ ∧
      distSq (d := 2) (⟨2, 0⟩, ⟨0, 0⟩) (⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩) = ⟨5, -2⟩ ∧
      (Zeta5.ofInt 2 + zeta 3).normSq = ⟨4, -1⟩ ∧
      distSq (d := 3) (⟨2, 0⟩, ⟨0, 0⟩) (⟨0, 1 / 2⟩, ⟨1 / 2, 0⟩) = ⟨5, -2⟩ ∧
      (exactRadii.zip curveSq).all (fun (x, y) => x.order == y.order && x.isAbove y) = true := by
  decide +kernel

/-- For the orders 7, 9 and 11: an integer polynomial, by its coefficients from the constant one on,
whose greatest root is `c = cos(2π/n)`, and rational bounds for `c`. The polynomials are
`8c³ + 4c² - 4c - 1`, `8c³ - 6c + 1` and `32c⁵ + 16c⁴ - 32c³ - 12c² + 6c + 1`; the other roots are
`cos(2πk/n)` for the other `k < n/2` without a common factor with `n`, all less than `1/2`. -/
def curveSqBounds : List (Nat × List Int × Rat × Rat) :=
  [(7, [-1, -4, 4, 8], 6234898 / 10000000, 6234899 / 10000000),
    (9, [1, -6, 0, 8], 7660444 / 10000000, 7660445 / 10000000),
    (11, [1, 6, -12, -32, 16, 32], 8412535 / 10000000, 8412536 / 10000000)]

/-- The value of the polynomial with the given coefficients. -/
def evalPoly (p : List Int) (c : Rat) : Rat := p.foldr (fun (a : Int) s => a + c * s) 0

/-- Between the bounds the polynomial changes its sign, so a root lies there. With it `g(n)²` is
known to less than a millionth: `g(7)`, `g(9)` and `g(11)` are `1.583048`, `1.391338` and
`1.278666`, to a unit of the last place. -/
theorem curveSqBounds_spec :
    curveSqBounds.all (fun (_, p, lo, hi) =>
        decide (evalPoly p lo < 0) && decide (0 < evalPoly p hi)) = true ∧
      (curveSqBounds.zip [1583048, 1391338, 1278666]).all (fun ((_, _, lo, hi), m) =>
        let g : Rat := ((m : Nat) : Rat) / 1000000
        decide ((g - 1 / 1000000) * (g - 1 / 1000000) < 5 - 4 * hi) &&
          decide (5 - 4 * lo < (g + 1 / 1000000) * (g + 1 / 1000000))) = true := by
  decide +kernel

/-- What is known about the critical radius for large orders, for step 5 of the film, with
`θ = 2π/n` and `q = e^{-iθ}`: it is at least `g(n) = |2 - q|`, at most `g(n) + 272 |1 - q|⁴` for
`n ≥ 25`, and equal to `1 + θ² - (7/12) θ⁴ + O(θ⁶)`. -/
def curveBounds : List (String × Status) :=
  [("g(n) ≤ r_c(n)", .proved `TDCSG.norm_two_sub_exp_le_criticalRadius),
    ("r_c(n) ≤ g(n) + 272 |1 - q|⁴ for n ≥ 25",
      .proved `TDCSG.CriticalRadius.criticalRadius_le_norm_two_sub_exp_add),
    ("r_c(n) = 1 + θ² - (7/12) θ⁴ + O(θ⁶)", .written "paper/critical-radii/critical-radii.tex")]

/-- *Illustration.* The height of the curve `g` at the order `n`, for drawing. -/
def curve (n : Float) : Float := Float.sqrt (5 - 4 * Float.cos (6.283185307179586 / n))

/-! ### Infinite order -/

/-- The word that is played again and again: first `a`, then `b⁻¹`
(`TDCSG.InfiniteOrder.Statements.orderOf_five`). -/
def turnWord : List Letter := [.a, .bInv]

/-- The piece of the chord from `t = 13/50` to `t = 17/50`; its ends are `p/50` for the entries `p`.
With `E = ζ - ζ²` they are `13 E` and `17 E`. -/
def segment : Zeta5 × Zeta5 := (⟨#[0, 13, -13, 0]⟩, ⟨#[0, 17, -17, 0]⟩)

/-- The turn of the plane by a fifth about the point `o`, clockwise for `a` and `b` and
counterclockwise for their inverses, on a point given by four coefficients. -/
def turnAbout (l : Letter) (o : Int) (z : Zeta5) : Zeta5 :=
  match z, l with
  | ⟨⟨[a, b, c, d]⟩⟩, .a | ⟨⟨[a, b, c, d]⟩⟩, .b => ⟨#[b - a + o + o, c - a + o, d - a + o, o - a]⟩
  | ⟨⟨[a, b, c, d]⟩⟩, _ => ⟨#[o - d, a - o - d, b - d, c - d]⟩
  | z, l => Zeta5.ofInt o + (z - Zeta5.ofInt o) * l.turn

/-- A letter on the segment with the ends `p/50`, `q/50` at the critical radius: the turned segment
if both ends lie in the disk, the same segment if it lies outside the disk altogether, and `none` if
the rim cuts it. The segment, whose length does not change, is outside when both squared distances
of the ends from the center exceed `r²` by more than a quarter of its squared length; multiplied by
`2 · 50²` the two bounds are `2500 (7 + √5)` and `17520 + 2496 √5`. -/
def segmentStep (l : Letter) (s : Zeta5 × Zeta5) : Option (Zeta5 × Zeta5) :=
  let o : Int := match l with
    | .a | .aInv => -50
    | .b | .bInv => 50
  let move := fun (z : Zeta5) => match z with
    | ⟨⟨[a, b, c, d]⟩⟩ => ⟨#[a - o, b, c, d]⟩
    | z => z - Zeta5.ofInt o
  let p := move s.1
  let q := move s.2
  if normLe 1 17500 2500 p && normLe 1 17500 2500 q then
    some (turnAbout l o s.1, turnAbout l o s.2)
  else if normLe 1 17520 2496 p || normLe 1 17520 2496 q then none
  else some s

/-- The segment after `0, 1, …, k` rounds of the word, up to the first round in which the rim cuts
it. -/
def rounds : (k : Nat) → (s : Zeta5 × Zeta5) → List (Zeta5 × Zeta5)
  | 0, s => [s]
  | k + 1, s => match turnWord.foldlM (fun s l => segmentStep l s) s with
    | some s' => s :: rounds k s'
    | none => [s]

/-- The rounds up to 116 after which the segment lies on the chord again, each with `(m, n)`: it has
moved along the chord by `m + n φ` in the parameter `t`. -/
def returnRounds : List (Nat × Int × Int) :=
  [(9, -4, 2), (16, -6, 4), (25, -10, 6), (34, -14, 8), (41, -16, 10), (50, -20, 12),
    (57, -22, 14), (66, -26, 16), (75, -30, 18), (82, -32, 20), (91, -36, 22), (100, -40, 24),
    (107, -42, 26), (116, -46, 28)]

/-- Whether the point `p/50` lies on the chord: a point `a + b ζ + c ζ² + d ζ³` lies on the line of
the chord exactly when `a + d = 0` and `b + c = 0`, and between the ends `±E` when
`|p|² ≤ 50² |E|²`. -/
def onChord (p : Zeta5) : Bool :=
  p.coeff 0 + p.coeff 3 == 0 && p.coeff 1 + p.coeff 2 == 0 && normLe 1 12500 (-2500) p

/-- **A word played again and again.** For 116 rounds of `a b⁻¹` at the critical radius the rim of
no disk cuts the segment: it travels as one piece. It lies on the chord after the rounds of
`returnRounds` and no others. -/
theorem rounds_onChord :
    (rounds 116 segment).map (fun (p, q) => (onChord p, onChord q)) =
      (List.range 117).map (fun k =>
        let on := k == 0 || (returnRounds.map (·.1)).contains k
        (on, on)) := by
  decide +kernel

/-- In the rounds of `returnRounds` the segment has moved along the chord by the listed shift, and
these shifts are all different. -/
theorem rounds_shifts :
    returnRounds.all (fun (k, m, n) =>
      let v := (Zeta5.ofInt (50 * m) + Zeta5.ofInt (50 * n) * (Zeta5.ofInt 1 + phiInv)) * chordEnd
      (rounds 116 segment)[k]? == some (segment.1 + v, segment.2 + v)) = true ∧
      allDistinct (returnRounds.map (·.2)) = true := by
  decide +kernel

/-! ### Percolation -/

/-- The five points that the rule joins to `y/2`: `ζʲ - y/2`, doubled. -/
def partners (y : Zeta5) : List Zeta5 :=
  match y with
  | ⟨⟨[a, b, c, d]⟩⟩ => [⟨#[2 - a, -b, -c, -d]⟩, ⟨#[-a, 2 - b, -c, -d]⟩, ⟨#[-a, -b, 2 - c, -d]⟩,
      ⟨#[-a, -b, -c, 2 - d]⟩, ⟨#[-2 - a, -2 - b, -2 - c, -2 - d]⟩]
  | y => (List.range 5).map fun j => Zeta5.ofInt 2 * zeta j - y

/-- The first layers, at most `fuel`, of the cluster of the point `1/2` in the disk of radius `r/2`:
the points that a chain of partners in the disk joins to it, doubled, by the length of the shortest
chain. The test `inDisk y` decides whether `|y| ≤ r`; the call with the empty lists `previous` and
`[1]` begins at the point `1/2`. -/
def clusterLayers (inDisk : Zeta5 → Bool) :
    (fuel : Nat) → (previous current : List Zeta5) → List (List Zeta5)
  | 0, _, _ => []
  | fuel + 1, previous, current =>
    if current.isEmpty then [] else
      current :: clusterLayers inDisk fuel current
        (newPoints (keySet (previous ++ current)) ((current.flatMap partners).filter inDisk))

/-- The point `1/2`, doubled. -/
def clusterStart : Zeta5 := ⟨#[1, 0, 0, 0]⟩

/-- The layers of the cluster at a rational radius `r` below the critical one. -/
def clusterBelow (r : Rat) : List (List Zeta5) :=
  clusterLayers (normLe (r.den * r.den : Nat) (2 * r.num * r.num) 0) 64 [] [clusterStart]

/-- The first 24 layers of the cluster at the critical radius. -/
def clusterCritical : List (List Zeta5) :=
  clusterLayers (normLe 1 7 1) 24 [] [clusterStart]

/-- **Below the critical radius the cluster ends**: with 9, 19 and 103 points at `r = 1.95`, `2.05`
and `2.1`, after fewer than 64 layers. -/
theorem cluster_below :
    [39 / 20, 41 / 20, 21 / 10].map (fun r : Rat =>
        ((clusterBelow r).map List.length, pointCount (clusterBelow r).flatten)) =
      [([1, 2, 2, 2, 2], some 9), ([1, 2, 2, 2, 4, 2, 2, 4], some 19),
        ([1, 2, 2, 2, 4, 2, 2, 4, 2, 2, 4, 4, 4, 8, 10, 8, 12, 10, 6, 8, 6], some 103)] := by
  decide +kernel

/-- **From the critical radius on it does not end**: at `r = √(3 + φ)` each of the first 24 layers
has new points, 147 together. The cluster is infinite, as the orbit of the point `0` is
(`TDCSG.CriticalRadius.infinite_orbit_zero_five`). -/
theorem cluster_critical :
    clusterCritical.map List.length = [1, 2, 2, 2, 4, 2, 2, 4, 4, 4, 8, 7, 5, 8, 10, 8, 16, 12, 8,
        12, 8, 4, 6, 8] ∧
      pointCount clusterCritical.flatten = some 147 := by
  decide +kernel

/-! ### The two stills -/

/-- The squares of the two radii marked for the order 5: from the critical radius on some points
have infinite orbits, and from `2√(4 - √5)` on all points of the disks have
(`TDCSG.Supercritical.superRadius_eq_of_admissible_equal`). For the orders `n ≥ 8` the second number
is `2`. -/
def secondThresholdSq : QSqrt5 × QSqrt5 := (threePlusPhi, ⟨16, -4⟩)

/-- The two radii are `2.149` and `2.656`, to a unit of the third place; the second square is
`4 (4 - √5)`. -/
theorem secondThreshold_spec :
    secondThresholdSq.2 = rat 4 * ⟨4, -1⟩ ∧
      isBetween (2148 / 1000 * (2148 / 1000)) (2149 / 1000 * (2149 / 1000)) secondThresholdSq.1 =
        true ∧
      isBetween (2656 / 1000 * (2656 / 1000)) (2657 / 1000 * (2657 / 1000)) secondThresholdSq.2 =
        true := by
  decide +kernel

/-- The squared critical radius when one disk makes half turns and the other fifths of a turn: twice
the radius of two disks with fifths
(`TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.first_halfTurn`). -/
def halfTurnRadiusSq : QSqrt5 := rat 4 * threePlusPhi

/-- That radius is between `4.297` and `4.298`. -/
theorem halfTurnRadius_bounds :
    isBetween (4297 / 1000 * (4297 / 1000)) (4298 / 1000 * (4298 / 1000)) halfTurnRadiusSq =
      true := by
  decide +kernel

end TDCSGFigures.Films.Survey
