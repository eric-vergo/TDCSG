/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.HexagonTensorFive
import TDCSG.Physics.HexagonTensorLift

open TDCSG.Physics.Tetrahedron
open TDCSG.Physics.HexagonTensor

#print axioms TDCSG.Physics.HexagonTensor.contraction_eq
#print axioms cubic_eq
#print axioms TDCSG.Physics.HexagonTensor.separation
#print axioms Relation.lift
#print axioms TDCSG.Physics.HexagonTensor.sharp
#print axioms ladder_eq
#print axioms cubicLadder_eq
#print axioms ladder_separation

example : cubic (projection (ZMod 9) (Fin 17)) = 3 := by
  rw [cubic_eq]
  exact (TDCSG.Physics.HexagonTensor.separation _).1

example : cubic (projection (ZMod 3 × ZMod 3) (Fin 17)) = 9 := by
  rw [cubic_eq]
  exact (TDCSG.Physics.HexagonTensor.separation _).2

example : ladder (projection (ZMod 25) (Fin 11)) = 5 :=
  (ladder_separation _).1

example : ladder (projection (ZMod 5 × ZMod 5) (Fin 11)) = 25 :=
  (ladder_separation _).2

example : cubicLadder (projection (ZMod 25) (Fin 7)) = 5 := by
  rw [cubicLadder_eq]
  exact (ladder_separation _).1

namespace HexagonCheck

private abbrev Rows := Array (Array Nat)

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

/-- Unit pivoting, allowing column skips. Also return the residual rows. -/
private def reduce (p q cols : Nat) (rows : Rows) : Nat × Rows := Id.run do
  let mut a := rows
  let mut rank := 0
  for j in [:cols] do
    let mut k := rank
    while k < a.size && (a[k]!)[j]! % p == 0 do
      k := k + 1
    if k == a.size then continue
    let u := (a[k]!)[j]!
    let w := a[k]!
    a := a.set! k a[rank]!
    rank := rank + 1
    for i in [rank:a.size] do
      let v := (a[i]!)[j]!
      if v == 0 then continue
      let mut x := a[i]!
      for l in [:x.size] do
        x := x.set! l ((x[l]! * u + (q - v) * w[l]!) % q)
      a := a.set! i x
  return (rank, a.extract rank a.size)

/-- The mod-p relation with these nonzero coefficients fails to lift modulo p²
exactly if the corrections solve an inconsistent system over the residue field. -/
private def obstructed (p n : Nat) (rows : Rows) : Bool :=
  (reduce p p n rows).2.any fun r ↦ r[n]! != 0

private abbrev Partition := Array (Array Nat)

/-- Restricted growth enumeration of partitions, adding vertices in order. -/
private def partitions (p : Nat) (s : Array Nat) : Array Partition := Id.run do
  let mut ps : Array Partition := #[#[]]
  for i in [:s.size] do
    let mut next := #[]
    for part in ps do
      for j in [:part.size] do
        next := next.push (part.modify j (·.push i))
      next := next.push (part.push #[i])
    ps := next
  return ps.filter fun part ↦ part.all fun b ↦ (b.map fun i ↦ s[i]!).sum % p == 0

private def constraints (p : Nat) (s : Array Nat) (part : Partition) : Rows :=
  part.map fun b ↦
    let row := (Array.range s.size).map fun i ↦ (b.contains i).toNat
    row.push ((b.map fun i ↦ s[i]!).sum / p % p)

private def vectors (p n : Nat) : Array (Array Nat) := Id.run do
  let mut vs := #[#[]]
  for _ in [:n] do
    let mut next := #[]
    for v in vs do
      for x in [v.back?.getD 1:p] do
        next := next.push (v.push x)
    vs := next
  return vs.filter fun v ↦ v.sum % p == 0 &&
    (Array.range (p-1)).all fun u ↦ v ≤ (v.map fun x ↦ x*(u+1)%p).qsort (· < ·)

/-- For three, the two matchings are disjoint and cross the same parity partition.
For five, the two three-block partitions give distinct occupied cells on a three by
three grid. Each matched pair runs from the full two by two corner to its complement. -/
private def shape (p : Nat) (ps : Array Partition) : Bool := Id.run do
  let mut seen := #[]
  for part in ps do
    for b in part do
      for i in b do
        for j in b do
          if i ≥ j then continue
          if seen.contains (i,j) then return false
          seen := seen.push (i,j)
  if p == 3 then
    return (ps.map fun part ↦ (part.map Array.size).qsort (· < ·)).qsort (· < ·) ==
      #[#[2,2,2],#[2,2,2],#[3,3]]
  let lines := ps.filter (·.size == 3)
  let pairs := ps.filter (·.size == 4)
  if lines.size != 2 || pairs.size != 1 then return false
  let boundary := (lines.flatten.filter (·.size == 2)).flatten
  return boundary.size == 4 && pairs[0]!.all fun b ↦ (b.filter boundary.contains).size == 1

private def search (p n cap : Nat) : IO (Nat × Nat) := do
  let mut tested := 0
  let mut gaps := 0
  for s in vectors p n do
    let ps := partitions p s
    let rs := ps.map (constraints p s)
    for i in [:ps.size] do
      for j in [i:ps.size] do
        let pair := rs[i]! ++ rs[j]!
        for k in [j:ps.size] do
          let edges := 3*n - (pair.size + rs[k]!.size)
          if edges > cap then continue
          tested := tested + 1
          if obstructed p n (pair ++ rs[k]!) then
            check (edges == cap && n == p + 3)
              s!"unexpected obstruction: {edges}, {s}, {ps[i]!}, {ps[j]!}, {ps[k]!}"
            check (shape p #[ps[i]!, ps[j]!, ps[k]!]) "unexpected minimum shape"
            gaps := gaps + 1
            if gaps == 1 then IO.println s!"witness: {s}, {ps[i]!}, {ps[j]!}, {ps[k]!}"
  IO.println s!"p = {p}, support {n}, {tested} cases through {cap} edges, {gaps} obstructions."
  return (tested, gaps)

/-- Fix the first cell at the origin. Each edge gives one equation on ten coordinates.
Use row, column and column minus row in that order. -/
private def edge (u v colour : Nat) : Array Nat :=
  (Array.range 10).map fun i ↦
    let a := if i % 2 == 0 then #[1,0,8][colour]! else #[0,1,1][colour]!
    let j := i/2 + 1
    if j == u then a else if j == v then (9-a)%9 else 0

/-- After pivoting on units modulo nine, the residual divided by three acts over
the field of three elements. Restore the 81 translations of the anchor. -/
private def counts (rows : Rows) : Nat × Nat :=
  let (r,b) := reduce 3 9 10 rows
  let d := (reduce 3 3 10 (b.map fun row ↦ row.map (· / 3))).1
  (81 * 3^(2*(10-r)-d), 81 * 9^(10-r))

private def colours (opposite : Bool) : IO Unit := do
  let cycle := (Array.range 6).map fun i ↦ (i, (i+1)%6)
  let centre := if opposite then 3 else 1
  let edges := cycle ++ #[(0,2),(0,4),(centre,(centre+2)%6),(centre,(centre+4)%6)]
  let eqs := edges.map fun (u,v) ↦ (Array.range 3).map (edge u v)
  let mut gaps := 0
  let mut c := 0
  let mut e := 0
  for i in [:3^10] do
    let mut j := i
    let mut rows := #[]
    for opts in eqs do
      rows := rows.push opts[j%3]!
      j := j/3
    let (a,b) := counts rows
    if a != b then
      check (a == 243 && b == 729) s!"unexpected cell counts at colouring {i}"
      gaps := gaps + 1
    c := c + a
    e := e + b
  check (gaps == if opposite then 24 else 6) "colouring totals"
  check ((c,e) == if opposite then (199974177,199985841) else (193124493,193127409))
    "sum of cell counts"
  IO.println s!"Opposite centres = {opposite}, {gaps} gaps among 59049 colourings, sums {c} and {e}."

end HexagonCheck

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do throw (IO.userError "expected --check")
  for (p, cap, sizes, expected) in #[(3,10,#[1,1,10,30,266],6),
      (5,14,#[1,1,15,31,1151,4295,105000],16)] do
    for i in [:sizes.size] do
      let (tested,gaps) ← HexagonCheck.search p (i+2) cap
      unless tested == sizes[i]! && gaps == (if i+1 == sizes.size then expected else 0) do
        throw (IO.userError "support totals")
  HexagonCheck.colours false
  HexagonCheck.colours true
