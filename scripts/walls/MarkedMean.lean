/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Lean

/-!
# Cyclic observations from the second disk

Run with `lake env lean --run scripts/walls/MarkedMean.lean`. Interval checks use integers.
The geometry, cotangent and probability checks use Float, including the order-twelve
exception. See `notes/proofs/walls-marked-mean.md` for the proofs.
-/

namespace MarkedMean

private def verify (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

/-- Increment the interval by one site and count each new pair in both directions. -/
private def intervals (n : Nat) : IO Unit := do
  let mut counts := Array.replicate n 0
  for k in [1:n] do
    counts := counts.modify 0 (· + 1)
    for d in [1:k] do
      counts := counts.modify d (· + 1)
      counts := counts.modify (n - d) (· + 1)
    let w := min k (n - k)
    for d in [:n] do
      let loss := min w (min d (n - d))
      if counts[d]! + loss != k then
        throw (IO.userError s!"overlap {n} {k} {d}")
      let hit := d < w && (d + w - 1) % n < w
      if hit != (d == 0) then throw (IO.userError s!"joint flag {n} {k} {d}")
  for a in [2:n] do
    if a.gcd n != 1 then continue
    -- For a singleton or omitted singleton at one, simply check its image.
    verify (a % n != 1) s!"singleton {n} {a}"
    let mut largest := 0
    for k in [2:n-1] do
      largest := max largest ((a * (k - 1)) % n)
      if largest < k then throw (IO.userError s!"unit stabilizer {n} {k} {a}")

/-- The width and first counterclockwise site of the one-flag experiment at radius two. -/
private def design (n : Nat) : Nat × Nat := Id.run do
  if n == 12 then return (4, 1)
  let q := n / 4
  let m := if n == 4 then 1 else if n % 2 == 1 then (n + 1) / 4
    else if n % 4 == 2 then (if q % 2 == 1 then q else q + 1)
    else if q % 2 == 0 then q - 1 else q - 2
  return (2 * m, n + 1 - m)

private def pi : Float := 3.141592653589793

private def cot (x : Float) : Float := x.cos / x.sin

private def minGap (xs : Array Float) : Float := Id.run do
  let ys := xs.qsort (· < ·)
  let mut gap := 1.0e30
  for i in [1:ys.size] do
    gap := min gap (ys[i]! - ys[i-1]!)
  return gap

/-- Test actual squared right distances, the small-time one-flag bound and the half-time
two-flag bound. The ratios are dimensionless multiples of their respective lower bounds. -/
private def testOrder (n : Nat) : IO (Float × Float) := do
  let (k, h) := design n
  let w := min k (n - k)
  verify (n / 3 ≤ w && (n == 12 || (k / 2).gcd n == 1)) s!"width {n} {k}"
  let m := n.toFloat
  let length := (max (w.toFloat - 1) (m / 3) + min (w.toFloat + 1) (m / 2)) / 2
  let radius := 4 * (pi * length / m).cos
  verify (0 < radius && radius < 2) s!"radius {n}"
  let mut accepted := #[]
  for j in [:n] do
    let i := (j + n - h) % n
    let θ := pi * (2 * i.toFloat + 1 - k.toFloat) / m + (if k == w then 0 else pi)
    let d := (radius * θ.cos - 2) ^ 2 + (radius * θ.sin) ^ 2
    let hit := (d < 4) == (k == w)
    verify ((d - 4).abs > 1.0e-12 && hit == (i < k)) s!"physical flag {n} {j}"
    if hit then accepted := accepted.push j
  let t := 1 / (16 * m * m)
  let ε := 1 / (2 * m)
  let weights := (Array.range n).map fun j ↦
    (1 - ε * (pi * t).cos + ε * (pi * t).sin * cot (pi * (j.toFloat + t) / m)) / m
  verify (((weights.foldl (· + ·) 0) - 1).abs < 1.0e-11) s!"mass {n}"
  let mut means := #[]
  let mut reduced := #[]
  let mut halves := #[]
  for b in [1:n] do
    if b.gcd n != 1 then continue
    let mut s := 0.0
    let mut zero := 0.0
    let mut score := 0.0
    for j in accepted do
      let i := b * j % n
      s := s + weights[i]!
      -- Remove the common background and site zero before differencing close probabilities.
      -- Use the nearest representative so the angle stays away from ±π.
      if i != 0 then
        let r := if 2 * i < n then i.toFloat else -(n - i).toFloat
        score := score + cot (pi * (r + t) / m)
      if n == 12 then zero := zero + cot (pi * i.toFloat / m)
    if n == 12 then
      let v := 7 * Float.sqrt 3 / 3
      let expected := match b with
        | 1 => 3 + v
        | 5 => 3 - v
        | 7 => v - 3
        | _ => -3 - v
      verify ((zero - expected).abs < 1.0e-12) s!"twelve {b}"
    means := means.push s
    reduced := reduced.push score
    halves := halves.push ((1 + ε * cot (pi * (b.toFloat + 0.5) / m)) / m)
  let raw := minGap means * 8 * m ^ 4 / ε
  let single := minGap reduced * (pi * t).sin * 8 * m ^ 3
  let joint := minGap halves * m ^ 3
  verify (raw ≥ 1 && single ≥ 1 && joint ≥ 1) s!"gap {n}"
  -- Compare with 60-digit sums. The tolerance leaves room for Float rounding
  -- while staying well below the separation between the first two sampled minima.
  if n == 305 then verify ((single - 4.867086794938).abs < 2.0e-7) "reduced gap at 305"
  if n == 319 then verify ((single - 4.871481176120).abs < 2.0e-7) "reduced gap at 319"
  return (single, joint)

/-- Enumerate feasible widths directly by the strict arc-length inequalities. -/
private def leastCost (n : Nat) : Option Nat := Id.run do
  let mut best := n
  for k in [1:n] do
    if n < 3 * (k + 1) && 2 * (k - 1) < n && k.gcd n == 1 then
      for r in [1:n] do
        if r * k % n == 1 then best := min best (min r (n - r))
  return if best == n then none else some best

end MarkedMean

open MarkedMean

def main : IO Unit := do
  let mut pairs := 0
  let mut single := (1.0e30, 0)
  let mut joint := (1.0e30, 0)
  let mut largest := (0, 0)
  for n in [3:321] do
    if n ≤ 160 then
      intervals n
      pairs := pairs + n - 1
    let (a, b) ← testOrder n
    if a < single.1 then single := (a, n)
    if b < joint.1 then joint := (b, n)
    match leastCost n with
    | none => verify (n == 6) s!"no inverse {n}"
    | some r =>
      verify (n != 6) s!"unexpected inverse {n}"
      if r > largest.1 then largest := (r, n)
    if n ≤ 12 then IO.println s!"N={n}, design={design n}, best inverse={leastCost n}"
  verify (single.2 == 305 && joint.2 == 319) "orders attaining the sampled minima"
  IO.println s!"{pairs} interval pairs through N=160. Orders 3 to 320 passed."
  IO.println s!"Smallest gap ratios (ratio, N): one {single}, two {joint}."
  IO.println s!"Largest minimum inverse cost (cost, N): {largest}."
