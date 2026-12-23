/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Init

/-! Scaled exponential contours with center separation one and fast rate one.
These tests use deterministic support samples. They do not simulate a passage law. -/

namespace SignedCap

/-- The quotient log(1+x)/x, continued through zero. -/
def quotient (x : Float) : Float :=
  if x.abs < 0.0001 then 1 + x * (-0.5 + x * (1/3 + x * (-0.25 + x/5)))
  else (1+x).log/x

def logOne (x : Float) := x * quotient x

def square (x : Float) := x*x

/-- Solve for (squared radius - R²)/E, keeping the small scale separate. -/
def offset (R α E sign φ : Float) : Float := Id.run do
  let mut lo := -4.0
  let mut hi := 4.0
  let loss := 4*R*square (φ/2).sin
  for _ in [:50] do
    let v := (lo+hi)/2
    let r := (R*R+E*v).sqrt
    let m := sign * Float.exp (E*v*(2*φ.cos/(R+r)-1) - loss)
    if α*v < m*quotient (-E*m) then lo := v else hi := v
  return (lo+hi)/2

/-- Grid search near the test ray. The own ray is included for either sign. -/
def cap (R d sign : Float) : Float × Float := Id.run do
  let E := d.exp
  let α := (square (R-1)+d)/(R*R)
  let mut top := 0.0
  let mut err := 0.0
  for i in [:65] do
    let w := i.toFloat/16
    let θ := w/R.sqrt
    let mut best := -100.0
    for j in [:33] do
      let u := (j.toFloat-16)/(8*R*R.sqrt)
      let v := offset R α E sign (θ+E*u)
      let r := (R*R+E*v).sqrt
      let height := 2*R*v/(r+R) - 4*R*r*square (E*u/2).sin/E
      best := max best height
    if i == 0 then top := best
    err := max err (best - sign * Float.exp (-w*w)).abs
  return (top, err)

/-- The bounded offset in R²(1-α)-2R is one. -/
def rate (R : Float) := 1 - (2+1/R)/R

def radius (R c : Float) := (R*R - (R/c).log / rate R).sqrt

/-- Exact scaled collinear gap, rationalizing the radius difference. -/
def axis (R c : Float) : Float :=
  let L := (R/c).log
  L/R - c.log - rate R * R * logOne (-c/R) - square (L/(R+radius R c))/rate R

def bisect (lo hi : Float) (f : Float → Float) : Float := Id.run do
  let mut a := lo
  let mut b := hi
  for _ in [:60] do
    let c := (a+b)/2
    if f c < 0 then a := c else b := c
  return (a+b)/2

def foldRatio (R : Float) := bisect 0.5 1.8 fun c =>
  c - (2+1/R) + (R-c)/radius R c

/-- First contact on the outer axis branch or the two symmetric maximizers. -/
def support (R D : Float) : Float × Float := Id.run do
  let k := 2+1/R
  let c := if D ≤ axis R k then k else bisect k 8 fun z => axis R z - D
  let r := radius R c
  let dx := (D-axis R c)/(2*rate R*R)
  return (c, Float.sqrt (max 0 (-dx*(2*r+dx))))

/-- At the exact finite transition, sample the tilted support relative to its value
on axis. The grid spacing is proportional to the predicted change in the ratio. -/
def cusp (R w : Float) : Float := Id.run do
  let k := 2+1/R
  let r := radius R k
  let mut best := 0.0
  for i in [:1001] do
    let u := i.toFloat * w.pow (2/3) / 250
    let loss := -k*logOne (u/k) - (R-k)*logOne (-u/(R-k))
    let dx := loss/(2*rate R*R)
    let y := Float.sqrt (logOne (u/k)/rate R + dx*(2*r-dx))
    let v := -dx*(w/R).cos + y*(w/R).sin - 2*r*square (w/(2*R)).sin
    best := max best (2*R*v)
  return best/w.pow (4/3)

/-- Independent check. At fixed Cartesian abscissa, maximize the original
difference of exponentials over the squared ordinate by equating the two slopes. -/
def transverse (R D x : Float) : Float × Float :=
  let α := rate R
  let d := -(D+R.log)/(α*R)
  let a := α * ((R-x)*(R+x))
  let b := d + (R-x)*(R+x-2)
  let v := max 0 ((b-a-α.log)/(1-α))
  (Float.exp (a-α*v) - Float.exp (b-v), v.sqrt)

def checkSupport (R D c y : Float) : IO Unit := do
  let x := radius R c + (D-axis R c)/(2*rate R*R)
  let (m, z) := transverse R D x
  let (below, _) := transverse R D (x-0.001/R)
  let (above, _) := transverse R D (x+0.001/R)
  unless (m-1).abs < 0.00001 && (z-y).abs < 0.00001 && below > 1 && above < 1 do
    throw (IO.userError s!"Cartesian check failed at {x}, {m}, {z}")

def run : IO Unit := do
  IO.println "R  d  sign  scaled axis height  max grid error"
  for R in [16.0, 64.0, 256.0, 512.0] do
    for d in [-R, -((R*R).log).log] do
      for sign in [1.0, -1.0] do
        let (v, err) := cap R d sign
        IO.println s!"{R} {d} {sign} {v} {err}"
        unless err < 1 && sign*v > 0 do throw (IO.userError "cap check failed")
  IO.println "R  fold D  split D  corrected errors  cusp ratios at 1e-3,1e-6  prediction"
  for R in [32.0, 128.0, 512.0, 2048.0] do
    let k := 2+1/R
    let f := axis R (foldRatio R)
    let s := axis R k
    let ef := f - 1 - (R.log-1.5)/R
    let es := s - (2-Float.log 2) - ((R/2).log-1.5)/R
    let A := rate R*R*k/(2*(R-k))
    let pred := 3/(16*A).pow (1/3)
    let cv := cusp R 0.000001
    IO.println s!"{R} {f} {s} {ef} {es} {cusp R 0.001} {cv} {pred}"
    unless f < s && ef.abs < 0.02 && es.abs < 0.02 && (cv-pred).abs < 0.001 do
      throw (IO.userError "threshold check failed")
    for D in [0.85, 1.12, 1.5] do
      let (c, y) := support R D
      checkSupport R D c y
      IO.println s!"  D={D} outer axis={decide (f ≤ D)} c={c} |y|={y}"
      unless (decide (y > 0.00001)) == (decide (D < s)) do
        throw (IO.userError "support check failed")

end SignedCap

def main : IO Unit := SignedCap.run
