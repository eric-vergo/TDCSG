/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.TriangleMemory
import Std.Data.HashSet

/-!
# Positive spin words on the triangle

Run `lake env lean --run scripts/physics/TriangleMemory.lean`.
Count the marks of actual chronological words and combine them in pairs.
The checks use integer exponents and cardinalities, without evaluating
the complex center phase.
-/

open TDCSG.Physics.TriangleMemory

example {k D : ℕ} [NeZero k] [NeZero D] (J : Columns k D)
    (h : Encoding J) (h' : KL J (fun w ↦ w.length ≤ (k + 6) / 2)) :
    ∃ J' : Columns k D, Reads J' :=
  readout_iff.mpr (capacity_bound h ((short_iff (by omega)).mp h'))

namespace TriangleCheck

abbrev Mark := Int × Int × Int
abbrev Grid := Std.HashSet (Int × Int)

/-- Compute the marks directly in execution order. -/
def marks (w : Word) : Mark := Id.run do
  let mut s : Site := 0
  let mut a : Int := 0
  let mut b : Int := 0
  let mut c : Int := 0
  for right in w do
    if !right then s := s + 1
    else if s == 0 then a := a + 1
    else if s == 1 then b := b + 1
    else c := c + 1
  return (a, b, c)

def words : Nat → List Word
  | 0 => [[]]
  | n + 1 => [] :: (words n).flatMap fun w ↦ [false :: w, true :: w]

/-- Relative shift one uses the first word's marked letters at their shifted inputs.
The final translation puts the reference hexagon at the origin. -/
def grids (L : Nat) : Grid × Grid := Id.run do
  let states := ((words L).map fun w ↦ ((shift w).val, marks w)).eraseDups
  let mut diag : Grid := {}
  let mut adj : Grid := {}
  for (t, a, b, c) in states do
    for (u, x, y, z) in states do
      if u == t then
        diag := diag.insert (x - a - (z - c), y - b - (z - c))
      if u == (t + 1) % 3 then
        adj := adj.insert (x - c - (z - b) - 1, y - a - (z - b) - 1)
  return (diag, adj)

def rows (g : Grid) (f : Int × Int → Int) : List Nat :=
  let vals := g.toList.map f
  (vals.eraseDups.mergeSort (· ≤ ·)).map fun i ↦ vals.count i

def check (h : Bool) (msg : String) : IO Unit :=
  unless h do throw (IO.userError msg)

def checkGrids (L : Nat) : IO Unit := do
  let (a, b) := grids L
  if L == 2 then
    check (rows a Prod.snd == [2, 5, 2] && rows b Prod.fst == [4, 4, 1]) "two letters"
    check (a.toList.all fun (x, y) ↦ x == 0 || y == 0 || (x == -y && x.natAbs == 1))
      "two-letter relation"
  if L == 3 then
    check (rows a Prod.snd == [4, 5, 7, 5, 4] && rows b Prod.fst == [4, 6, 6, 7, 4, 1])
      "three letters"
  if L < 4 then return
  let d : Int := L - 2
  for i in [0:4 * L + 1] do
    for j in [0:4 * L + 1] do
      let x := (i : Int) - 2 * L
      let y := (j : Int) - 2 * L
      if (2*x-y).natAbs ≤ 3*d ∧ (2*y-x).natAbs ≤ 3*d ∧ (x+y).natAbs ≤ 3*d then
        check (a.contains (x, y) && b.contains (x, y)) s!"missing {x},{y} at {L}"
  for (x, y) in a do
    check (y.natAbs < 2*d || (y.natAbs == 2*d && 2*x == y)) "diagonal relation"
  check (a.contains (2*d, d-1) && a.contains (d+1, 1-d)) "diagonal witnesses"
  check (b.contains (1-d, -2*d) && b.contains (2*d, d-1) && b.contains (d-1, -d-1))
    "relative shift one witnesses"

/-- Count strings directly, grouping by occupation and restricting balanced
occupations to representatives whose first letter is zero. -/
def sizes (k : Nat) : Nat := Id.run do
  let mut sectors : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for i in [0:3^k] do
    let mut n := i
    let mut a := 0
    let mut b := 0
    let mut c := 0
    for _ in [0:k] do
      if n % 3 == 0 then a := a + 1
      else if n % 3 == 1 then b := b + 1
      else c := c + 1
      n := n / 3
    if a != b || a != c || i % 3 == 0 then
      let p := (a, b, c)
      sectors := sectors.insert p (sectors.getD p 0 + 1)
  return sectors.toList.foldl (fun m item ↦ max m item.2) 0

end TriangleCheck

open TriangleCheck in
def main : IO Unit := do
  for L in [2:10] do checkGrids L
  check (((List.range 9).map fun n ↦ sizes (n+1)) == [1, 2, 3, 12, 30, 60, 210, 560, 1260])
    "capacity"
  IO.println "Triangle checks passed for word caps 2–9 and registers 1–9."
