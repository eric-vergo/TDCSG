/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Init

/-!
# First outer entry and clipped support for a logistic walk

Replay two genuinely rotating sigmoid letters. The deterministic contours use
the exact logarithm-to-exponential change of level. The Fourier control uses
the endpoint-normalized ordinary partial sum and then clips it.
-/

namespace OuterEntry

def sq (x : Float) := x * x

def pi : Float := 3.141592653589793

def R : Float := 6

def alpha : Float := 1 - 2/R

def eps : Float := 0.004

def amplitude : Float := 0.004

def target := (1 + eps).log

def guard := (sq R - R.log/alpha).sqrt

def gap (D : Float) := -(D + R.log)/(alpha*R)

def polar (r θ : Float) : Float × Float := (r*θ.cos, r*θ.sin)

def t (z : Float × Float) := sq z.1 + sq z.2

def exponents (D : Float) (z : Float × Float) : Float × Float :=
  (alpha * (sq R - t z), sq (R-1) + gap D - (sq (z.1-1) + sq z.2))

def exponential (D : Float) (z : Float × Float) : Float :=
  let (a, b) := exponents D z
  a.exp - b.exp

def logistic (D : Float) (z : Float × Float) : Float :=
  let (a, b) := exponents D z
  ((1 + eps*a.exp).log - (1 + eps*b.exp/(1+eps)).log)/target

def bisect (lo hi : Float) (positiveAtLo : Float → Bool) : Float := Id.run do
  let mut l := lo
  let mut r := hi
  for _ in [:55] do
    let m := (l+r)/2
    if positiveAtLo m then l := m else r := m
  return (l+r)/2

def contour (D θ : Float) : Float × Float :=
  polar (bisect guard R fun r => exponential D (polar r θ) > 1) θ

def rotate (center angle : Float) (z : Float × Float) : Float × Float :=
  let x := z.1 - center
  (center + x*angle.cos - z.2*angle.sin, x*angle.sin + z.2*angle.cos)

def turn (D : Float) (fast : Bool) (z : Float × Float) : Float :=
  let (a, b) := exponents D z
  if fast then
    let e := eps*b.exp/(1+eps)
    (-2)*amplitude*e/(1+e)
  else
    let e := eps*a.exp
    2*amplitude*alpha*e/(1+e)

def step (D : Float) (fast : Bool) (z : Float × Float) : Float × Float :=
  rotate (if fast then (1 : Float) else 0) (turn D fast z) z

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def principal (x : Float) : Float :=
  if x > pi then x - 2*pi else if x < (-pi) then x + 2*pi else x

def find (D : Float) (start : Float × Float) (seed : UInt64) (N : Nat) :
    Option Nat × Option (Nat × (Float × Float) × UInt64) := Id.run do
  let mut z := start
  let mut state := seed
  let mut first := none
  for i in [:N+1] do
    let v := logistic D z
    if 0 < v && v ≤ 1 then
      if first.isNone then first := some i
      if t z ≥ sq guard then return (first, some (i, z, state))
    state := next state
    z := step D (state &&& 1 == 1) z
  return (first, none)

structure Scan where
  x : Float := -100
  w : Float := 0
  deriving Inhabited

def Scan.update (s : Scan) (x w : Float) : Scan :=
  if s.x < x then ⟨x, w⟩ else s

def scan (D : Float) (start : Float × Float) (seed : UInt64) : Nat × Float × Array Scan := Id.run do
  let mut z := start
  let mut state := seed
  let mut old := Float.atan2 z.2 z.1
  let mut advance := 0.0
  let mut error := 0.0
  let mut best := #[default, default, default, default, default]
  for i in [:1400000] do
    let θ := Float.atan2 z.2 z.1
    let w := R*θ
    if w < -0.15 then best := best.modify 0 fun s => s.update z.1 w
    if w.abs ≤ 0.09 then best := best.modify 1 fun s => s.update z.1 w
    if w > 0.15 then best := best.modify 2 fun s => s.update z.1 w
    if 0.25 ≤ w && w ≤ 0.75 then best := best.modify 3 fun s => s.update z.1 w
    if w.abs ≤ 0.20 then best := best.modify 4 fun s => s.update z.1 w
    error := max error (logistic D z - 1).abs
    advance := advance + principal (θ-old)
    if advance > 2*pi+0.07 then return (i, error, best)
    old := θ
    state := next state
    z := step D (state &&& 1 == 1) z
  return (0, error, best)

def peaks (D : Float) : Float × Float :=
  let u := sq R + (1-alpha).log/alpha
  let x := R - gap D/2 + ((1-alpha)*(1-alpha).log + alpha*alpha.log)/(2*alpha)
  if u > sq x then (x, R*Float.atan2 (u-sq x).sqrt x) else ((contour D 0).1, 0)

def ordinary (N : Nat) (θ : Float) : Float := Id.run do
  let mut sum := 0.0
  let mut normalization := 0.0
  for j in [:N] do
    let a := (2*j+1).toFloat
    let term := if j % 2 == 0 then 1/a else -1/a
    sum := sum + term*(1-(a*θ).cos)
    normalization := normalization + term
  return sum/(2*normalization)

def run : IO Unit := do
  let D : Float := 0.74
  let inside := bisect 0 1 fun x => logistic D (x, 0) > 0.5
  for x in [inside, inside-0.0002, 0.0] do
    let start : Float × Float := (x, 0)
    let (small, outer) := find D start 20261214 120000
    IO.println s!"core x={x} value={logistic D start} small={small} outer={outer.map (·.1)}"
    unless outer.isNone do throw (IO.userError "expected a censored core run")
    if x == inside && small != some 0 then throw (IO.userError "lost the cancellation hit")
  for D in [0.74, 1.16] do
    let (x, w) := peaks D
    IO.println s!"D={D} guard={logistic D (guard, 0)} exact x={x} |w|={w}"
    for (θ, seed) in [(0.4, (10037 : UInt64)), (0.63, 20261214)] do
      let p := contour D θ
      let start := rotate 1 (-turn D true p/2) p
      let (small, outer) := find D start seed 100000
      let some (j, z, state) := outer | throw (IO.userError "outer entry not observed")
      unless j > 0 && small == some j do throw (IO.userError "first entry check failed")
      let (steps, err, best) := scan D z state
      IO.println (s!"  entry={j} scan={steps} max level error={err} " ++
        s!"peaks(x,w)={best.toList.map fun s => (s.x, s.w)}")
      unless steps > 0 && err < 0.08 do throw (IO.userError "scan left the contour tube")
      if D < 1 then
        unless best[0]!.x > best[1]!.x && best[2]!.x > best[1]!.x &&
            (best[3]!.w-w).abs < 0.18 && (best[4]!.w.abs-0.20).abs < 0.06 do
          throw (IO.userError "split or clipped scan check failed")
      else
        unless best[1]!.x > max best[0]!.x best[2]!.x do
          throw (IO.userError "single maximum check failed")
  let θbad := pi/9
  let θgood := 17*pi/162
  let bad := ordinary 81 θbad
  let good := ordinary 81 θgood
  let frozen := rotate 0 (max 0 bad) (0.5, 0)
  let moving := rotate 0 (max 0 good) (0.5, 0)
  IO.println s!"Fourier N=81 negative={bad} positive={good} frozen={frozen} moved={moving}"
  unless bad < 0 && good > 0 && frozen.2 == 0 && moving.2 > 0 do
    throw (IO.userError "Fourier freezing check failed")

end OuterEntry

def main : IO Unit := OuterEntry.run
