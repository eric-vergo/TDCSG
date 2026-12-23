/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

/-!
# Exact square gate comparisons

Run `lake env lean --run scripts/physics/SquareGate.lean` at the project root.
All counts and inverse row norms are exact. Only the display is rounded.
-/

namespace SquareGate

abbrev Counts := Array (Array Int)
abbrev Row := Array Rat

private def mul (a b : Counts) : Counts :=
  a.map fun row ↦ (Array.range b.size).map fun j ↦
    (Array.range b.size).foldl (fun s k ↦ s + row[k]! * b[k]![j]!) 0

/-- Accumulate successive gate widths before inverting, including the closing edge. -/
private def gates (edge power : Counts) : Array Row := Id.run do
  let mut row := Array.replicate edge.size (0 : Rat)
  let mut out := #[]
  for x in [:edge.size] do
    row := (Array.range edge.size).map fun j ↦ row[j]! + (edge[x]![j]! * power[j]![x]! : Int)
    out := out.push row
  return out

private def inverseNorm (rows : Array Row) : IO Rat := do
  let idx := Array.range rows.size
  let mut a := idx.map fun i ↦ rows[i]! ++ idx.map fun j ↦ if i == j then 1 else 0
  for j in idx do
    let some k := idx.find? (fun k ↦ k ≥ j && a[k]![j]! != 0)
      | throw (IO.userError s!"singular at size {rows.size}, column {j}")
    a := a.swapIfInBounds j k
    let pivot := a[j]![j]!
    let r := a[j]!.map (· / pivot)
    a := a.set! j r
    for i in idx do
      let c := a[i]![j]!
      if i != j && c != 0 then
        a := a.set! i (a[i]!.zipWith (fun x y ↦ x - c * y) r)
  return a.foldl (fun s r ↦ max s (((r.drop rows.size).map Rat.abs).sum)) 0

/-- The quintic formula multiplied by twelve to clear denominators. -/
private def quintic (m i j : Int) : Int :=
  let x := 2 * i + 1
  let y := 2 * j + 1
  x^4 + y^4 + 6*x^2*y^2 + 80*m^4 - 24*m^2*(x^2+y^2) +
    20*(x^2+y^2-4*m^2) + 24 - (if i+j+1 == m then 12 else 0)

private def compareAt (m : Nat) : IO Unit := do
  let idx := Array.range m
  let edge : Counts := idx.map fun i ↦ idx.map fun j ↦
    if i+j+1 < m then 2 else if i+j+1 == m then 1 else 0
  let sq := mul edge edge
  let cube := mul sq edge
  let fifth := mul sq cube
  for i in idx do
    for j in [:m-i] do
      unless 12 * fifth[i]![j]! == quintic m i j do
        throw (IO.userError s!"quintic mismatch at {m}, {i}, {j}")
  let first := gates edge edge
  let mixed := (first.take (m-1)).push (gates edge cube)[0]!
  let control ← inverseNorm first
  let anchor ← inverseNorm mixed
  let late ← inverseNorm (gates edge fifth)
  unless control == 4 * 3^(m-1) - 3 do
    throw (IO.userError s!"first-period loss mismatch at {m}")
  let t : Rat := (-1/3)^(m-2)
  unless anchor == 1 + 4 * (4*(m : Rat)-2)/(4*(m : Rat)-5+t) do
    throw (IO.userError s!"anchor loss mismatch at {m}")
  if [4, 10, 20, 40].contains m then
    let scaled := (2 * 10^9 * late.num + late.den) / (2 * late.den : Int)
    IO.println s!"{m} {control} {anchor} {scaled}"

end SquareGate

def main : IO Unit := do
  IO.println "M first mixed third_times_1e9"
  for m in [2:41] do SquareGate.compareAt m
  IO.println "Checked sizes 2 through 40."
