/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.TetrahedronDisk

open TDCSG.Physics.Tetrahedron TDCSG.Physics.SpinMask

#print axioms contraction_eq
#print axioms separation
#print axioms projection_mul
#print axioms trace_word
#print axioms trace_tie
#print axioms no_relabelling
#print axioms cyclic_average
#print axioms register
#print axioms disk

example : contraction (projection (ZMod 4) (Fin 5760)) = 2 :=
  (separation _).1

example : contraction (projection (ZMod 2 × ZMod 2) (Fin 5760)) = 4 :=
  (separation _).2

example : (List.map (projection (ZMod 4) (Fin 5760))
    [.row, .row, .column, .difference, .row]).prod.trace = 1 := by
  rw [trace_word]
  decide

example : Nonempty (Contact 92161 3 (3 / 2)) :=
  exists_contact (by decide) (by norm_num) (by norm_num)

example : Nonempty (State (ZMod 4) (Fin 5760) ≃ NonzeroLabel 92161) := by
  have h : Fintype.card (State (ZMod 4) (Fin 5760)) + 1 = 92161 := by
    simp [State, Fintype.card_prod, ZMod.card]
  rw [← h]
  exact ⟨register _ _⟩

namespace TetrahedronCheck

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

/-- Compute both quotient maps from the exponents of the four retained units.
The primitive roots in modulus order 3, 5, 7, 13 are 2, 2, 3, 2. -/
private def strides : IO Unit := do
  for (p, g) in #[(3, 2), (5, 2), (7, 3), (13, 2)] do
    let residues := (List.range (p-1)).map fun k ↦ g^k % p
    check (residues.Nodup && !residues.contains 0) "bad generator"
    for a in #[2,11,17] do
      check (a^12 % p == 1) "residual translation"
  let mut cyclic := Array.replicate 16 0
  let mut klein := Array.replicate 16 0
  for u in [:510510] do
    if Nat.gcd u 510510 != 1 then continue
    let a := #[1,2].idxOf (u % 3)
    let b := #[1,2,4,3].idxOf (u % 5)
    let c := #[1,3,2,6,4,5].idxOf (u % 7)
    let d := #[1,2,4,8,3,6,12,11,9,5,10,7].idxOf (u % 13)
    cyclic := cyclic.modify (4*b+d%4) (·+1)
    klein := klein.modify (8*a+4*(b%2)+2*(c%2)+d%2) (·+1)
  check (cyclic == Array.replicate 16 5760 && klein == cyclic) "unequal microscopic cells"
  IO.println "N = 510510, both maps give 16 cells of 5760 units."

private def diff (klein : Bool) (r c : Nat) : Nat :=
  if klein then r ^^^ c else (c + 4 - r) % 4

/-- One bit per available colour at an edge. -/
private def pair (klein : Bool) (x y : Nat) : Nat :=
  (if x / 4 == y / 4 then 1 else 0) + (if x % 4 == y % 4 then 2 else 0) +
    (if diff klein (x / 4) (x % 4) == diff klein (y / 4) (y % 4) then 4 else 0)

/-- Translate the first vertex to zero. Each remaining assignment represents 16 lifts.
The three consecutive edge pairs are xy, zw / xz, yw / xw, yz. -/
private def counts (klein : Bool) : Array Nat := Id.run do
  let p := pair klein
  let mut hits : Std.HashMap Nat Nat := {}
  for y in [:16] do
    for z in [:16] do
      for w in [:16] do
        let key := p 0 y + 8*p z w + 64*p 0 z + 512*p y w + 4096*p 0 w + 32768*p y z
        hits := hits.insert key (hits.getD key 0 + 16)
  let masks := hits.toArray
  let mut sums := #[]
  for i in [:4096] do
    let mut required := 0
    for j in [:6] do
      required := required + 8^j * #[0,1,2,4][i / 4^j % 4]!
    let mut total := 0
    for (mask, multiplicity) in masks do
      if mask &&& required == required then total := total + multiplicity
    sums := sums.push total
  return sums

@[noinline] private def graphs (c k : Array Nat) : IO Unit := do
  let mut small := 0
  let mut gaps := 0
  let mut mixedC := 0
  let mut mixedK := 0
  check (c[0]! == 65536 && k[0]! == 65536) "empty graph"
  for i in [:4096] do
    let d := (Array.range 6).map fun j ↦ i / 4^j % 4
    let complete := !d.contains 0
    if complete then
      mixedC := mixedC + c[i]!
      mixedK := mixedK + k[i]!
    else
      small := small + 1
    let proper := complete && d[0]! == d[1]! && d[2]! == d[3]! && d[4]! == d[5]! &&
      d[0]! != d[2]! && d[0]! != d[4]! && d[2]! != d[4]!
    check ((c[i]! != k[i]!) == proper) s!"bad support at {d}"
    if proper then
      check (c[i]! == 32 && k[i]! == 64) s!"bad tetrahedron at {d}"
      gaps := gaps + 1
  check (small == 3367 && gaps == 6 && mixedC == 41856 && mixedK == 42048) "graph totals"
  IO.println s!"{small} ties below six edges, 723 further ties and {gaps} gaps of 32 versus 64."
  IO.println s!"Sum over the 729 complete colourings gives {mixedC} versus {mixedK}."

private def rectangles : IO Unit := do
  for klein in #[false, true] do
    let d := diff klein
    let mut n := 0
    for r in [:4] do
      for s in [r+1:4] do
        for c in [:4] do
          for t in [c+1:4] do
            if d r c == d s t && d r t == d s c then n := n+1
    check (n == if klein then 12 else 4) "rectangle count"
  IO.println "Unordered nondegenerate rectangles give 4 versus 12."

end TetrahedronCheck

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do throw (IO.userError "expected --check")
  TetrahedronCheck.graphs (TetrahedronCheck.counts false) (TetrahedronCheck.counts true)
  TetrahedronCheck.rectangles
  TetrahedronCheck.strides
