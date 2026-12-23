/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.ActionReadout

/-!
# Joint action diagnostics

Run with lake env lean --run scripts/physics/ActionReadout.lean. The recursion
places each site's occurrences among the remaining positions, keeping
total and free counts separate. These computations are independent of
the kernel proofs checked through the public import.
-/

open TDCSG.Physics.ActionReadout
open TDCSG.Physics.ActionReadout.Square

#print axioms Joint.decode
#print axioms Joint.logical
#print axioms Joint.complement
#print axioms card_planar
#print axioms card_diagonal
#print axioms card_projective
#print axioms same_projective
#print axioms Pure.readout_iff
#print axioms Readout.restrict
#print axioms lower
#print axioms upper
#print axioms planar_impossible
#print axioms planar_identification
#print axioms planar_six
#print axioms Eight.impossible
#print axioms Nine.cover
#print axioms projective_cap
#print axioms projective_optimum

namespace ReadoutExperiment

/-- In one residue representative the multiplicity at a site can increase
by any multiple of four. Keep track of whether at least three sites occur. -/
def count (n occupied : Nat) : List Nat → Nat × Nat
  | [] => if n = 0 then (1, if occupied ≥ 3 then 1 else 0) else (0, 0)
  | a :: t => Id.run do
    let mut all := 0
    let mut free := 0
    for j in [0:n+1] do
      if j % 4 != a then continue
      let (p, q) := count (n-j) (occupied + if j = 0 then 0 else 1) t
      all := all + n.choose j * p
      free := free + n.choose j * q
    return (all, free)

def ranks (k : Nat) (c : List Nat) : Nat × Nat := Id.run do
  let mut total := 0
  let mut free := 0
  for offset in [0:4] do
    let (p, q) := count k 0 (c.map fun a ↦ (a + offset) % 4)
    total := total + p
    free := free + q
  return (total, free)

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def run : IO Unit := do
  for k in [1:10] do
    let mut upper := Array.replicate 32 (6 ^ k)
    let mut lower := upper
    let mut sizes := Array.replicate 32 0
    let mut total := 0
    let mut missing := 0
    let mut minFree := 6 ^ k
    let mut bottlenecks := 0
    for j in [0:1024] do
      let c := 0 :: ((List.range 5).map fun i ↦ j / 4 ^ i % 4)
      if c.sum % 2 != k % 2 then continue
      let (q, f) := ranks k c
      total := total + q
      if q == 0 then missing := missing + 1
      if k == 9 && f == 6300 then bottlenecks := bottlenecks + 1
      minFree := min minFree f
      let m := (c.filter fun a ↦ a % 2 == 1).length
      let orbit := #[1, 6, 15, 10][min m (6-m)]!
      let subgroup := 120 / orbit
      let i := c.tail.foldl (fun a r ↦ 2 * a + r % 2) 0
      sizes := sizes.modify i (· + 1)
      upper := upper.modify i (min (q / subgroup))
      lower := lower.modify i (min (f / subgroup))
    check (total == 6 ^ k) s!"all strings, k={k}"
    check (sizes.all fun n ↦ n == 0 || n == 32) "extension multiplicity"
    let mut bestLower := 0
    let mut bestUpper := 0
    for i in [0:32] do
      if sizes[i]! == 0 then continue
      bestLower := max bestLower lower[i]!
      bestUpper := max bestUpper upper[i]!
    if k ≤ 9 then
      let expected := if k ≤ 6 then 0 else if k == 7 then 11 else if k == 8 then 140 else 720
      check (bestLower == expected && bestUpper == expected) s!"sign quotient, k={k}"
    if k == 8 then check (missing == 10) "ten missing frequencies"
    if k == 9 then
      check (minFree == 6300 && bottlenecks == 6) "nine-use bottlenecks"
      check (ranks k [1, 0, 0, 0, 0, 0] == (6976, 6300)) "singleton sector"
    IO.println s!"k={k} missing={missing} minFree={minFree} sign=[{bestLower},{bestUpper}]"

end ReadoutExperiment

def main : IO Unit := ReadoutExperiment.run
