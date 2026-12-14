/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.CollectiveMemoryLoss
import TDCSG.Physics.CollectiveMemoryRate
import TDCSG.CriticalRadius.Five.Cyclotomic

open TDCSG.Physics.CollectiveMemory TDCSG.Five Cyc

#print axioms singleton_by_ranks
#print axioms exists_wordEntry_eq
#print axioms profile_append_eq
#print axioms project_scalar
#print axioms project_erasesA
#print axioms singleton_after_project
#print axioms rate_lower
#print axioms erased_letter_eq_of_odd
#print axioms diagonalGram_of_balanced

example : profile true ([0, 0] : List ℕ) ≠ profile true [] := by
  intro h
  have hz : profile true ([0, 0] : List ℕ) 0 ≠ profile true [] 0 := by decide
  exact hz (congrFun h 0)

-- Two fully erased blocks can exchange their names without changing the survivors.
example : List.drop 4 ([0, 0, 1, 1, 2, 2] : List ℕ) =
    List.drop 4 [1, 1, 0, 0, 2, 2] := by decide

namespace CollectiveMemoryCheck

deriving instance Hashable for Cyc

def origin : Cyc := ⟨0, 0, 0, 0⟩

/-- Twice the real part in the real quadratic basis `1, φ`. -/
def re2 (q : Cyc) : Int × Int :=
  (2 * q.c0 - q.c1, q.c1 - q.c2 - q.c3)

/-- Five classes for the class-preserving zoom period in coordinates `q = x/(1-ζ)`. -/
def candidate (q : Cyc) : Bool :=
  let mask := (q.c0 % 2 + 2 * (q.c1 % 2) + 4 * (q.c2 % 2) + 8 * (q.c3 % 2)).toNat
  [0, 1, 3, 7, 15].contains mask

/-- The closed decagon with vertices `±2ζ^j`, in normalized star coordinates. -/
def inside (z : Cyc) : Bool := Id.run do
  let mut w := z - z.mulZetaInv.mulZetaInv
  for _ in [:5] do
    let (a, b) := re2 w
    if !nonnegCheck (4 - a) (2 - b) || !nonnegCheck (4 + a) (2 + b) then return false
    w := w.mulZetaInv
  return true

/-- Enumerate possible coefficients of `q = u + ζv` along with their conjugates. -/
def coefficients (L : Nat) : Array (Cyc × Cyc) := Id.run do
  let mut coeffs := #[]
  for i in [:2 * (L + 3) + 1] do
    let b := (i : Int) - (L + 3)
    for j in [:2 * (L + 9) + 1] do
      let a := (j : Int) - (L + 9)
      if nonnegCheck (6 - a - b) b && nonnegCheck (6 + a + b) (-b) then
        coeffs := coeffs.push (linePt right a b, linePt right (a + b) (-b))
  return coeffs

/-- The singular window of the contact audit. Fill the two deleted vertices
to check the photograph one letter later. -/
def crop (L : Nat) (fill : Bool) : Array (Cyc × Cyc) := Id.run do
  let cs := coefficients L
  let cut := (2 : Int) • right.mulZeta.mulZeta
  let mut sites := #[]
  for (u, u') in cs do
    for (v, v') in cs do
      let q := u + v.mulZeta
      if candidate q && memCheckAt (L * L : Int) 0 origin q then
        let z := u' + v'.mulZeta.mulZeta
        if inside z && (fill || (q != cut && q != origin - cut)) then
          sites := sites.push (q, z)
  return sites

/-- Occupied offsets of a complete translated observation row. -/
def occupation (outer : Array (Cyc × Cyc)) (hardware : Nat) (x : Cyc) :
    Std.HashSet Cyc :=
  Std.HashSet.ofArray <| outer.filterMap fun (q, _) ↦
    if memCheckAt (hardware * hardware : Int) 0 x q then some (q - x) else none

/-- A triangular rank certificate from introducing a previously unused occupied offset. -/
def pivotCount (rows : Array (Cyc × Cyc)) (pat : Cyc → Std.HashSet Cyc) : Nat := Id.run do
  let ordered := rows.qsort fun (_, z) (_, w) ↦
    let (a, b) := re2 z
    let (c, d) := re2 w
    nonnegCheck (a - c) (b - d) && (a != c || b != d)
  let mut pivots := 0
  let mut seen : Std.HashSet Cyc := {}
  for (x, _) in ordered do
    let p := pat x
    if p.toArray.any (!seen.contains ·) then pivots := pivots + 1
    seen := p.fold (fun acc s ↦ acc.insert s) seen
  return pivots

/-- Compare rows under the contact witness and its reflected copy. -/
def census (L hardware : Nat) (fill : Bool) : IO Unit := do
  let rows := crop L fill
  let outer := crop (L + hardware) fill
  let pat := occupation outer hardware
  let t := right.mulZeta.mulZeta
  let a := (2 : Int) • t
  let tests := #[a, a - right, a - right.mulZetaInv, linePt t 0 2]
  let middle := linePt t 1 1
  let hardwareSites := rows.foldl (fun sites (x, _) ↦
    (pat x).fold (fun acc s ↦ acc.insert s) sites) ({} : Std.HashSet Cyc)
  let allTests := hardwareSites.toArray.filter fun q ↦
    memCheckAt 2 (-1) middle q || memCheckAt 2 (-1) (origin - middle) q
  let bits := fun x (test : Array Cyc) ↦ test.map (pat x).contains
  let singled := rows.filter fun (x, _) ↦ bits x tests == bits origin tests
  let mut exactPair := none
  for (x, _) in rows do
    for (y, _) in rows do
      if x == y || bits x allTests != bits y allTests then continue
      let retainedDiff := (pat x).toArray.any fun t ↦ !allTests.contains t && !(pat y).contains t
      if retainedDiff then
        exactPair := some (x, y, bits x allTests)
        break
    if exactPair.isSome then break
  IO.println s!"rows {rows.size}, hardware {hardware}, pivots {pivotCount rows pat}"
  IO.println s!"origin pattern {bits origin tests}, fiber {singled.size}"
  let joint := exactPair.map fun (x, y, bits) ↦ (x, y, bits.count true)
  IO.println s!"joint loss offsets {allTests.size}, pair and occupied count {repr joint}"

/-- Generate all length-`m` words on three sites. -/
def ternary : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (ternary m).flatMap fun w ↦ [0, 1, 2].map fun a ↦ a :: w

/-- Equality partition in a list of its first-occurrence positions. -/
def partitionKey (w : List Nat) : List Nat := w.map w.idxOf

/-- Integer numerator of an erased matrix unit between two uniform columns. -/
def integerGram (u v : List (List Nat)) (loss a b : Nat)
    (perm : List Nat) (negative : Nat) : Int :=
  (u.filter (fun w ↦ w[loss]! == a)).foldl (fun g x ↦
    (v.filter (fun w ↦ w[loss]! == b)).foldl (fun g y ↦
      if x.eraseIdx loss == (y.eraseIdx loss).map (perm[·]!) then
        g + ((y.eraseIdx loss).map fun c ↦ if negative.testBit c then (-1 : Int) else 1).prod
      else g) g) 0

/-- Test all relative permutations, signs, loss positions and erased matrix units. -/
def pairsCheck : IO Unit := do
  let words := (ternary 6).filter fun w ↦ [0, 1, 2].all fun a ↦ w.count a == 2
  let keys := (words.map partitionKey).eraseDups
  let columns := keys.map fun k ↦ words.filter fun w ↦ partitionKey w == k
  let mut bad := 0
  for loss in [:6] do
    for perm in [0, 1, 2].permutations do
      for negative in [:8] do
        for a in [:3] do
          for b in [:3] do
            let target := integerGram columns.head! columns.head! loss a b perm negative
            for u in columns do
              for v in columns do
                if integerGram u v loss a b perm negative != (if u == v then target else 0) then
                  bad := bad + 1
  IO.println s!"pair columns {columns.length}, words {words.length}, Gram failures {bad}"
  if columns.length != 15 || words.length != 90 || bad != 0 then
    throw (IO.userError "The three-pair Gram check failed")

end CollectiveMemoryCheck

def main : IO Unit := do
  CollectiveMemoryCheck.census 3 5 false
  CollectiveMemoryCheck.census 3 5 true
  CollectiveMemoryCheck.pairsCheck
