/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Init

/-! Independent log-odds quadrature for the parameters of plate 16. -/

namespace TwistCrossover

def pi : Float := 3.141592653589793

/-- Squared radius and ratio of speed to tail at a specified weighted tail.
The fraction is supplied through its logarithm. Both letter weights are 1/2. -/
def invert (rate turn u logFraction : Float) (logistic : Bool) : Float × Float :=
  let logZ := Float.log (2*rate/turn) - 0.5*u + logFraction
  let z := if logistic then Float.exp logZ else 0
  let c := if z < 0.0001 then 1 + z*(0.5 + z*(1/6 + z/24)) else (Float.exp z - 1)/z
  (2.25 - (logZ + Float.log c)/rate, rate*c/(1+z*c))

structure Point where
  t : Float
  s : Float
  slow : Float
  fast : Float
  h : Float
  g : Float

def point (β u l : Float) (logistic : Bool) : Point :=
  let n := Float.log (1 + Float.exp (-l.abs))
  let a := min 0 (-l) - n
  let b := min 0 l - n
  let (t, slow) := invert 0.5 (2*pi/3) u a logistic
  let (s, fast) := invert β (pi/2) u b logistic
  ⟨t, s, slow, fast, Float.exp b, Float.exp a⟩

/-- Solve for the odds on the real axis. Use sign +1 for the near ray. -/
def limit (β u sign : Float) (logistic : Bool) : Float := Id.run do
  let mut a := -2*u - 128
  let mut b := 2*u + 128
  for _ in [:60] do
    let l := (a+b)/2
    let P := point β u l logistic
    let r := Float.sqrt P.t - sign
    if P.s > r*r then a := l else b := l
  return (a+b)/2

/-- Energy in units of 2βV²/(pq), and doubled enclosed area.
The cosine map softens both square root endpoints in log odds. -/
def level (β u : Float) (n : Nat) (logistic : Bool := true) : Float × Float := Id.run do
  let lo := limit β u (-1) logistic
  let hi := limit β u 1 logistic
  let step := pi/n.toFloat
  let r := (hi-lo)/2
  let mut energy := 0
  let mut area := pi*(point β u lo logistic).t
  for i in [:n] do
    let θ := (i.toFloat + 0.5)*step
    let dl := step*r*1.5*Float.sin θ*Float.sin θ*Float.sin θ
    let P := point β u ((hi+lo)/2 + r*Float.cos θ*(1+0.5*Float.sin θ*Float.sin θ)) logistic
    let x := (1+P.t-P.s)/2
    let y := Float.sqrt (max 0 (P.t-x*x))
    let w := P.h*P.g
    energy := energy + dl*P.slow*P.fast/(0.5*β)*w*w*y
    area := area + dl*Float.atan2 y x*P.h/P.slow
  return (energy, 2*area)

/-- Simpson quadrature from level 3, now using the two-radii formula throughout. -/
def clock (β u : Float) (n : Nat) : Float := Id.run do
  let step := (u-3)/(2*n.toFloat)
  let mut total := 0
  for j in [:2*n+1] do
    let v := 3+j.toFloat*step
    let (energy, area) := level β v 128
    let weight : Float := if j == 0 || j == 2*n then 1 else if j%2 == 0 then 2 else 4
    total := total + weight*area*Float.exp v/(8*β*energy)
  return total*step/3

def radius (u : Float) : Float := Float.sqrt (invert 0.5 (2*pi/3) u 0 false).1

/-- Two linearized factors of squared height. -/
def factors (β u l : Float) : Float × Float × Float :=
  let P := point β u l false
  let r := radius u
  let x := P.t-r*r
  let z := P.s - (r-1)*(r-1) - (1-1/r)*x
  (z, 4*r + 2*x/r - z, P.h*P.g)

def correctedLimit (β u : Float) (upper : Bool) : Float := Id.run do
  let mut a := -2*u - 128
  let mut b := 2*u + 128
  for _ in [:60] do
    let l := (a+b)/2
    let (z,g,_) := factors β u l
    if (if upper then z else -g) > 0 then a := l else b := l
  return (a+b)/2

def corrected (β u : Float) (n : Nat) : Float := Id.run do
  let lo := correctedLimit β u false
  let hi := correctedLimit β u true
  let step := pi/n.toFloat
  let r := (hi-lo)/2
  let mut total := 0
  for j in [:n] do
    let θ := (j.toFloat+0.5)*step
    let (z,g,w) := factors β u ((hi+lo)/2 + r*Float.cos θ)
    total := total + step*r*Float.sin θ*w*w*Float.sqrt (max 0 (z*g))/2
  return total

def gap (β u : Float) : Float :=
  let r := radius u - 1
  (invert β (pi/2) u 0 false).1 - r*r

def rateAtGap (d u : Float) : Float := Id.run do
  let mut a := 0.5
  let mut b := 2
  for _ in [:55] do
    let β := (a+b)/2
    if gap β u > d then a := β else b := β
  return (a+b)/2

def approximation (β u : Float) (n : Nat) : Float := Id.run do
  let d := gap β u
  let step := Float.sqrt (max 0 d + 32/β) / n.toFloat
  let mut total := 0
  for j in [:n] do
    let r := (j.toFloat+0.5)*step
    let w := Float.exp (β*(d-r*r))
    let h := w/(1+w)
    total := total + h*h*(3+w)/(6*(1+w))
  return Float.sqrt (radius u - max 0 d/4)*step*total

def gaussian (β d : Float) : Float :=
  Float.exp (2*β*d)*Float.sqrt (pi/(2*β))/4

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def testRow (β u : Float) : IO Float := do
  let (energy, area) := level β u 512
  let (e, a) := level β u 256
  let tail := (level β u 512 false).1
  let approx := approximation β u 512
  let refined := corrected β u 512
  check ((refined / corrected β u 256 - 1).abs < 1e-8) "unstable corrected flux"
  let d := gap β u
  let r := radius u
  let old := if β == 0.5 then Float.sqrt u / 6 else
    Float.sqrt (Float.sqrt u)*gaussian β (d + 2*(Float.sqrt u - r))
  let shifted := if β == 0.5 then r/6 else Float.sqrt r*gaussian β d
  check (energy > 0 && (energy/e-1).abs < 1e-8 && (area/a-1).abs < 1e-8)
    s!"unstable two-circle integral at {u}, {β}, {energy/e}, {area/a}"
  check ((approx / approximation β u 256 - 1).abs < 1e-8) "unstable kernel"
  let row := s!"{u}  {β}  {d}  {energy/old}  {energy/shifted}"
  IO.println s!"{row}  {energy/approx}  {energy/refined}  {energy/tail}"
  return energy/old

/-- At high levels, compute the logistic tail divided by its leading exponential. -/
def relativeTail (a v : Float) : Float :=
  let e := Float.exp (a*(2.25-v))
  if e < 0.0001 then 1-e/2+e*e/3 else Float.log (1+e)/e

/-- Solve the radial equation on a high contour in units of its potential. -/
def ray (β u c : Float) : Float := Id.run do
  let r := radius u
  let S := (invert β (pi/2) u 0 false).1
  let mut lo := r*r - 1
  let mut hi := (r+2)*(r+2)
  for _ in [:50] do
    let t := (lo+hi)/2
    let s := t+1-2*Float.sqrt t*c
    let slow := Float.exp (0.5*(r*r-t))*relativeTail 0.5 t
    let fast := Float.exp (β*(S-s))*relativeTail β s
    if slow + fast > 1 then lo := t else hi := t
  return Float.sqrt ((lo+hi)/2)

/-- Sample an entire upper contour, keeping the support in three directions. -/
def cap (β u : Float) (n : Nat) : Array Float := Id.run do
  let r := radius u
  let opposite := ray β u (-1)
  let mut values := #[0.0, 0.0, 0.0]
  for j in [:n+1] do
    let θ := pi*j.toFloat/n.toFloat
    let v := ray β u (Float.cos θ)
    for i in [:3] do
      let x := v*Float.cos (θ - i.toFloat/Float.sqrt r)
      values := values.set! i (max values[i]! (2*r*(x-opposite)))
  return values

def testCap (u : Float) : IO Unit := do
  let β := rateAtGap 0 u
  let values := cap β u 8192
  for a in values, b in cap β u 4096 do
    check ((a-b).abs < 0.001) "unstable cap support"
  IO.println s!"{u}  {values}"
  -- The signed potential at the reference radius, in units of the slow leading tail.
  for γ in #[0.5, rateAtGap 4 u, rateAtGap (-4) u] do
    let r := radius u
    let S := (invert γ (pi/2) u 0 false).1
    let signed := fun s ↦ relativeTail 0.5 (r*r) - Float.exp (γ*(S-s))*relativeTail γ s
    let near := signed ((r-1)*(r-1))
    let far := signed ((r+1)*(r+1))
    check (far > 0 && (if gap γ u > 0 then near < 0 else near > 0))
      "signed-ray control failed"

end TwistCrossover

open TwistCrossover

def main : IO Unit := do
  IO.println "level  rate  gap  flux divided by old, shifted, uniform, corrected, exponential contour"
  let levels : Array Float := #[8, 32, 64, 256]
  for (β, ref) in #[(0.5, #[1.18640,1.05265,1.02677,1.00678]),
                    (0.75, #[0.23282,1.11208,1.96693,1.41067])] do
    for u in levels, t in ref do
      check (((← testRow β u)-t).abs < 0.000006) "angular benchmark mismatch"
  for u in #[64, 256, 1024] do
    for d in #[-4, 0, 4] do
      let β := rateAtGap d u
      check ((gap β u - d).abs < 1e-9) "gap solve failed"
      let _ ← testRow β u
  IO.println "level  rate  integral from 3  ratio to midpoint estimate of plate 16"
  for (β, ref) in #[(0.5, #[13707.9,39611.3,112276.4]),
                    (0.75, #[12286.8,36637.1,107525.3])] do
    for u in #[6, 7, 8], t in ref do
      let c := clock β u 64
      check ((c/t-1).abs < 0.00008 && (c/clock β u 32-1).abs < 0.000001)
        "drift quadrature mismatch"
      IO.println s!"{u}  {β}  {c}  {c/t}"
  IO.println "level  scaled forward support above the opposite ray, offsets 0, 1, 2"
  for u in #[64, 256, 1024] do testCap u
