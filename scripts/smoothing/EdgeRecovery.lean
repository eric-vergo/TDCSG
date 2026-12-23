/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Init

/-! Finite replay of the unordered radial envelope decoder on signed logistic twists. -/

namespace EdgeReplay

def pi : Float := 3.141592653589793

structure Point where
  x : Float
  y : Float
  deriving Inhabited

def Point.sub (p q : Point) : Point := ⟨p.x - q.x, p.y - q.y⟩
def Point.sq (p : Point) : Float := p.x * p.x + p.y * p.y

def origin : Point := ⟨0, 0⟩

structure Profile where
  center : Point
  turn : Float
  rate : Float
  radiusSq : Float := 2.25

def Profile.amplitude (P : Profile) : Float :=
  P.turn * Float.exp (P.rate * P.radiusSq)

def Profile.tail (P : Profile) (z : Point) : Float :=
  let e := Float.exp (P.rate * (P.radiusSq - (z.sub P.center).sq))
  let log := if e < 0.00001 then e * (1 - e / 2 + e * e / 3) else Float.log (1 + e)
  P.turn / P.rate * log

def Profile.twist (P : Profile) (z : Point) : Point :=
  let w := z.sub P.center
  let a := P.turn / (1 + Float.exp (P.rate * (w.sq - P.radiusSq)))
  let c := Float.cos a
  let s := Float.sin a
  ⟨P.center.x + c * w.x - s * w.y, P.center.y + s * w.x + c * w.y⟩

def next (state : UInt64) : UInt64 :=
  let state := state ^^^ (state >>> 12)
  let state := state ^^^ (state <<< 25)
  state ^^^ (state >>> 27)

def fairLetter (state : UInt64) : Bool :=
  (state * 2685821657736338717) >>> 63 == 0

def picture (slow fast : Profile) (start : Point) (n : Nat) : Array Point := Id.run do
  let mut state := 11400714819323198485 + 6174517289280456
  let mut z := start
  let mut points := #[z]
  for _ in [:n] do
    state := next state
    z := (if fairLetter state then slow else fast).twist z
    points := points.push z
  return points

def boxCenter (points : Array Point) : Point := Id.run do
  let mut minX := points[0]!.x
  let mut maxX := minX
  let mut minY := points[0]!.y
  let mut maxY := minY
  for z in points do
    minX := min minX z.x
    maxX := max maxX z.x
    minY := min minY z.y
    maxY := max maxY z.y
  return ⟨(minX + maxX) / 2, (minY + maxY) / 2⟩

def angle (z : Point) : Float :=
  let a := Float.atan2 z.y z.x
  if a < 0 then a + 2 * pi else a

def quantize (h : Float) (z : Point) : Point :=
  if h > 0 then ⟨h * Float.round (z.x / h), h * Float.round (z.y / h)⟩ else z

def envelope (points : Array Point) (bins : Array Nat) (k : Nat) (c : Point) : Array Float :=
  (points.zip bins).foldl
    (fun acc (z, i) =>
      if i < k then acc.set! i (max acc[i]! (z.sub c).sq) else acc)
    (Array.replicate k (-1))

structure Fit where
  center : Point
  base : Float
  peak : Float
  direction : Float
  deriving Inhabited

/-- All reductions over the original points are minima or maxima. Reversing the list of
points leaves the fit unchanged. The truth used for scoring is passed separately. -/
def fit (points : Array Point) (n : Nat) : Option Fit := Id.run do
  let k := max 4 (Float.ceil (Float.log n.toFloat)).toUInt64.toNat
  let step := 2 * pi / k.toFloat
  let c := boxCenter points
  let bins := points.map fun z =>
    let w := z.sub c
    if w.sq == 0 then k else min (k - 1) (angle w / step).toUInt64.toNat
  let dirs := (Array.range k).map fun i =>
    let a := (i.toFloat + 0.5) * step
    (⟨Float.cos a, Float.sin a⟩ : Point)
  let initial := envelope points bins k c
  if initial.any (· < 0) then return none
  let reference := Float.sqrt (initial.foldl (· + ·) 0 / k.toFloat)
  if reference == 0 then return none
  let mut w := c
  for _ in [:2*k] do
    let values := envelope points bins k w
    let moment := (values.zip dirs).foldl (fun p (v, d) =>
      ⟨p.x + v * d.x, p.y + v * d.y⟩) origin
    w := ⟨w.x + moment.x / (k.toFloat * reference),
      w.y + moment.y / (k.toFloat * reference)⟩
  let values := envelope points bins k w
  let base := values.foldl (· + ·) 0 / k.toFloat
  let mut hit := 0
  for i in [:k] do
    if Float.abs (values[i]! - base) > Float.abs (values[hit]! - base) then
      hit := i
  return some ⟨w, base, values[hit]! - base, (hit.toFloat + 0.5) * step⟩

def wrapDistance (a b : Float) : Float :=
  let δ := Float.abs (a - b)
  min δ (2 * pi - δ)

def slowInverse (slow : Profile) (sumOfTails : Float) : Float :=
  let v := slow.rate * sumOfTails / slow.turn
  let e := if v < 0.00001 then v * (1 + v / 2 + v * v / 6) else Float.exp v - 1
  slow.radiusSq - Float.log e / slow.rate

def score (label : String) (slow fast : Profile) (start : Point) (n : Nat)
    (grids : Array Float) : IO Unit := do
  let points := picture slow fast start n
  let minV := points.foldl (fun v z ↦ min v (slow.tail z + fast.tail z)) (1.0 / 0.0)
  let baseline := slowInverse slow minV
  let r := Float.sqrt baseline
  let d := Float.sqrt (fast.center.sub slow.center).sq
  let a := Float.abs fast.amplitude / (fast.rate * slow.amplitude) *
    Float.exp (-(fast.rate - slow.rate) * baseline + 2 * fast.rate * d * r - fast.rate * d * d)
  let tol := a / (2*r)
  let φ := angle (fast.center.sub slow.center)
  IO.println s!"{label} n={n} t={baseline} A={a} physicalScale={tol} logA={Float.log a}"
  for grid in grids do
    let observed := points.map (quantize grid)
    match fit observed n with
    | none => IO.println s!"  grid={grid} missing sector"
    | some f =>
      let err := Float.sqrt (f.center.sub slow.center).sq
      let angleErr := wrapDistance f.direction φ * 180 / pi
      IO.println s!"  grid={grid} centerError={err} base={f.base} peak={f.peak} logAbsPeak={Float.log (Float.abs f.peak)} angleError={angleErr}"
      if grid == 0 then
        match fit observed.reverse n with
        | none => throw (IO.userError "reverse replay lost a sector")
        | some g =>
          if g.center.x != f.center.x || g.center.y != f.center.y ||
             g.base != f.base || g.peak != f.peak || g.direction != f.direction then
            throw (IO.userError "fit changed under reversal")

end EdgeReplay

open EdgeReplay

def main : IO Unit := do
  let slow : Profile := ⟨origin, 2*pi/3, 0.5, 2.25⟩
  let fast : Profile := ⟨⟨1, 0⟩, pi/2, 0.75, 2.25⟩
  score "plate-16 word" slow fast ⟨0.41, 0.36⟩ 39611 #[0]
  score "plate-16 word" slow fast ⟨0.41, 0.36⟩ 120000 #[0, 0.01, 0.1]
  let slow : Profile := ⟨origin, 2*pi/3, 0.25, 2.25⟩
  let fast : Profile := ⟨⟨0.6, 0.8⟩, pi/2, 0.9, 2.25⟩
  for turn in #[fast.turn, -fast.turn] do
    let fast := {fast with turn}
    score (if turn > 0 then "outward replay" else "inward replay") slow fast ⟨-4.1, 3⟩
      18000 #[0, 0.00001, 0.0001, 0.001]
  let slow := {slow with rate := 0.08}
  let fast := {fast with rate := 1.2}
  score "below float resolution" slow fast ⟨-8.1, 3⟩ 18000 #[0]
