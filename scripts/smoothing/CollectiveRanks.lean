/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Std.Data.HashSet

/-!
# Exact counts for collective six-site actions

Run lake env lean --run scripts/smoothing/CollectiveRanks.lean. The projective-line sites are
0, 1, 2, 3, 4, ∞, with ∞ encoded as 5. A character of the diagonal kernel is a
six-tuple of residues modulo four up to a common shift. We encode it with first
residue zero.

This experiment computes dimensions and fixed-string counts. Their uses as
quantum code bounds require the written reduction to scalar compressions.
-/

namespace CollectiveRanks

abbrev Permutation := Array Nat

def sites := Array.range 6
def characterCount := 4 ^ 5
def supportCount := 2 ^ 6

def digits (base length n : Nat) : Array Nat :=
  (Array.range length).map fun i ↦ n / base ^ i % base

def residues (character : Nat) : Array Nat :=
  digits 4 6 (4 * character)

def characterOf (counts : Array Nat) : Nat :=
  ((counts.map fun n ↦ (n + 4 - counts[0]! % 4) % 4).foldr
    (fun r rest ↦ r + 4 * rest) 0) / 4

def parity (character : Nat) : Nat :=
  ((residues character).foldl (· + ·) 0) % 2

def moebius (a b c d x : Nat) : Nat :=
  let (u, v) := if x == 5 then (a, c) else (a * x + b, c * x + d)
  if v % 5 == 0 then 5 else u * v ^ 3 % 5

/-- Representatives have nonzero determinant and first nonzero entry one. -/
def projectiveGroup : Array Permutation := Id.run do
  let mut result := #[]
  for i in [0:5 ^ 4] do
    let m := digits 5 4 i
    let (a, b, c, d) := (m[0]!, m[1]!, m[2]!, m[3]!)
    if m.find? (· != 0) == some 1 && (a * d + 5 - b * c % 5) % 5 != 0 then
      result := result.push (sites.map (moebius a b c d))
  return result

def fixedMask (p : Permutation) : Nat :=
  sites.foldl (fun mask i ↦ if p[i]! == i then mask + 2 ^ i else mask) 0

/-- Fixed-site masks for the nonidentity powers of a permutation. -/
def powerMasks (p : Permutation) : Array Nat := Id.run do
  let mut masks := #[]
  let mut power := p
  for _ in [0:120] do
    if power == sites then break
    masks := masks.push (fixedMask power)
    power := power.map (p[·]!)
  return masks

def characterStabilizers : Array (Array (Array Nat)) :=
  let movers := projectiveGroup.filterMap fun p ↦
    if p == sites then none else some (p, powerMasks p)
  (Array.range characterCount).map fun c ↦
    let r := residues c
    movers.filterMap fun (p, masks) ↦
      if characterOf (p.map (r[·]!)) == c then some masks else none

/-- Ordered weak compositions index exact occupancy vectors. -/
def occupancies : Nat → Nat → List (List Nat)
  | 0, n => if n == 0 then [[]] else []
  | m + 1, n => (List.range (n + 1)).flatMap fun a ↦
      (occupancies m (n - a)).map (a :: ·)

def factorial (n : Nat) : Nat :=
  (List.range n).foldl (fun product i ↦ product * (i + 1)) 1

def multinomial (k : Nat) (counts : Array Nat) : Nat :=
  factorial k / counts.foldl (fun product n ↦ product * factorial n) 1

def supportMask (counts : Array Nat) : Nat :=
  sites.foldl (fun mask i ↦ if counts[i]! == 0 then mask else mask + 2 ^ i) 0

def supportSize (counts : Array Nat) : Nat :=
  (counts.filter (· != 0)).size

structure RankData where
  total : Array Nat
  occupancies : Array Nat
  free : Array Nat
  short : Array Nat

/-- Store exact supports of size at most two, the only ones fixed by a nonidentity
projective permutation. -/
def ranks (k : Nat) : RankData := Id.run do
  let zeros := Array.replicate characterCount 0
  let mut result : RankData := ⟨zeros, zeros, zeros, Array.replicate
    (characterCount * supportCount) 0⟩
  for composition in occupancies 6 k do
    let counts := composition.toArray
    let c := characterOf counts
    let ways := multinomial k counts
    result := { result with total := result.total.modify c (· + ways)
                            occupancies := result.occupancies.modify c (· + 1) }
    if supportSize counts ≥ 3 then
      result := { result with free := result.free.modify c (· + ways) }
    else
      let i := c * supportCount + supportMask counts
      result := { result with short := result.short.modify i (· + ways) }
  return result

def RankData.fixedStrings (r : RankData) (c mask : Nat) : Nat := Id.run do
  let mut support := mask
  let mut total := 0
  for _ in [0:supportCount] do
    total := total + r.short[c * supportCount + support]!
    if support == 0 then break
    support := (support - 1) &&& mask
  return total

def RankData.cyclicBound (r : RankData) (c : Nat) (stabilizer : Array (Array Nat)) : Nat :=
  stabilizer.foldl (fun upper masks ↦
    let fixed := masks.foldl (fun n mask ↦ n + r.fixedStrings c mask) 0
    min upper ((r.total[c]! + fixed) / (masks.size + 1))) r.total[c]!

def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap fun p ↦
    (List.range (p.length + 1)).map fun i ↦ p.take i ++ x :: p.drop i

/-- Cyclic bounds for the full monomial group in the first five degrees.
Only permutations fixing all absent letters matter on an occupancy sector. -/
def monomialBound (k : Nat) (perms : List Permutation) : Nat :=
  (occupancies 6 k).foldl (fun best shape ↦
    if shape != shape.mergeSort (· ≥ ·) then best else
      let counts := shape.toArray
      let order := perms.foldl (fun largest p ↦
        if (p.map (counts[·]!)) == counts &&
          (sites.all fun i ↦ counts[i]! != 0 || i == p[i]!) then
          max largest ((powerMasks p).size + 1)
        else largest) 1
      max best (multinomial k counts / order)) 0

def traceHistogram : Array Nat := Id.run do
  let mut histogram := Array.replicate 37 0
  for i in [0:4 ^ 6] do
    let phases := digits 4 6 i
    if phases.foldl (· + ·) 0 % 4 == 0 then
      let n := (Array.range 4).map fun j ↦ (phases.filter (· == j)).size
      let re := (n[0]! : Int) - n[2]!
      let im := (n[1]! : Int) - n[3]!
      histogram := histogram.modify (re * re + im * im).toNat (· + 1)
  return histogram

/-- Gram matrix of the permutation matrices on the thirty ordered distinct pairs. -/
def orderedPairGram (group : Array Permutation) : Array (Array Nat) :=
  group.map fun p ↦ group.map fun q ↦
    let agree := (sites.filter fun i ↦ p[i]! == q[i]!).size
    agree * (agree - 1)

/-- Row echelon rank over the prime field of order 101. -/
def rankMod101 (matrix : Array (Array Nat)) : Nat := Id.run do
  let mut rows := matrix
  let mut rank := 0
  for j in [0:matrix[0]!.size] do
    let mut pivot := rows.size
    for i in [rank:rows.size] do
      if rows[i]![j]! % 101 != 0 then
        pivot := i
        break
    if pivot < rows.size then
      let row := rows[pivot]!
      let inverse := ((Array.range 101).find? fun n ↦ n * row[j]! % 101 == 1).getD 0
      rows := (rows.set! pivot rows[rank]!).set! rank row
      for i in [rank + 1:rows.size] do
        let ratio := rows[i]![j]! * inverse % 101
        if ratio != 0 then
          rows := rows.modify i (fun target ↦ target.mapIdx fun col n ↦
            (n + 101 - ratio * row[col]! % 101) % 101)
      rank := rank + 1
  return rank

def egfMul (a b : Array Nat) : Array Nat :=
  a.mapIdx fun n _ ↦ (List.range (n + 1)).foldl (fun total i ↦
    total + multinomial n #[i, n - i] * a[i]! * b[n - i]!) 0

/-- Exponential generating series e^z cosh(z) times the four residue series.
Arrays store n! times the ordinary Taylor coefficient. -/
def freeSeries (degree : Nat) : Array Nat :=
  let ns := Array.range (degree + 1)
  let expCosh := egfMul (ns.map fun _ ↦ 1) (ns.map fun n ↦ if n % 2 == 0 then 1 else 0)
  (List.range 4).foldl (fun series j ↦
    egfMul series (ns.map fun n ↦ if n % 4 == j then 1 else 0)) expCosh

def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def main : IO Unit := do
  let group := projectiveGroup
  let stabilizers := characterStabilizers
  let distinct := group.foldl (fun (seen : Std.HashSet Permutation) p ↦ seen.insert p) {}
  check (group.size == 120 && distinct.size == 120) "projective group size"
  check (group.all fun p ↦ (sites.map (fun i ↦ (p.filter (· == i)).size)).all (· == 1))
    "projective maps are permutations"
  check (stabilizers.all fun s ↦ s.all fun masks ↦
    masks.all fun mask ↦ (sites.filter fun i ↦ mask / 2 ^ i % 2 == 1).size ≤ 2)
    "nonidentity projective maps fix at most two sites"
  let freeRepresentatives := #[#[0, 0, 0, 1, 2, 3], #[2, 0, 0, 1, 1, 3]]
  for t in [0:2] do
    check (((Array.range characterCount).filter fun c ↦
      parity c == t && stabilizers[c]!.isEmpty).size == 120) s!"free characters of parity {t}"
    let c := characterOf freeRepresentatives[t]!
    check (parity c == t && stabilizers[c]!.isEmpty) s!"free representative of parity {t}"

  let expectedTrace := (#[(0, 200), (4, 450), (8, 240), (16, 72), (20, 60), (36, 2)] :
    Array (Nat × Nat)).foldl (fun hist (i, count) ↦ hist.set! i count) (Array.replicate 37 0)
  check (traceHistogram == expectedTrace) "diagonal squared trace histogram"
  let error16 := 450 * 2 ^ 16 + 240 * 8 ^ 8 + 72 * 4 ^ 16 + 60 * 20 ^ 8
  check (2 * 6 ^ 16 > 3 * error16 + 1024 * 2 ^ 16) "large k bound at sixteen"
  check (rankMod101 (orderedPairGram group) == 119) "ordered-pair Gram rank modulo 101"

  let perms := (permutations sites.toList).map List.toArray
  let freeExpected := #[0, 0, 0, 0, 0, 60, 420, 3360, 20160, 117120, 623040,
    3928320, 25259520, 157946880, 923919360]
  let cyclicExpected := #[1, 1, 3, 6, 30, 120, 630, 2800, 15680, 84000, 491040,
    2428800, 14759680, 81070080, 477468160]
  let aliasSizes := #[1, 2, 6, 7, 21]
  let aliasExpected := #[#[6, 0, 0, 0, 0], #[21, 0, 0, 0, 0], #[56, 0, 0, 0, 0],
    #[120, 0, 1, 0, 0], #[216, 0, 6, 0, 0], #[316, 10, 21, 0, 0], #[336, 60, 56, 0, 0],
    #[231, 150, 105, 15, 1], #[90, 200, 126, 90, 6]]
  let series := freeSeries 15
  IO.println "k  free-class rank  nonfree cyclic bound  planar-only capacity"
  for k in [1:16] do
    let r := ranks k
    let mut freeRank := 0
    let mut cyclicUpper := 0
    let mut secondUpper := 0
    let mut planar := 0
    for c in [0:characterCount] do
      let st := stabilizers[c]!
      if parity c == k % 2 && st.isEmpty then
        check (r.total[c]! == series[k]!) s!"free series at k={k}, character {c}"
        freeRank := r.total[c]!
      if !st.isEmpty then
        let bound := r.cyclicBound c st
        if k == 6 && c != 0 then
          check (bound ≤ 90) s!"cyclic bound at six for character {c}"
        if bound > cyclicUpper then
          secondUpper := cyclicUpper
          cyclicUpper := bound
        else if bound < cyclicUpper then
          secondUpper := max secondUpper bound
        planar := max planar (r.total[c]! / (st.size + 1))
    planar := max planar freeRank
    check (freeRank == freeExpected[k - 1]!) s!"free rank at k={k}"
    check (cyclicUpper == cyclicExpected[k - 1]!) s!"cyclic bound at k={k}"
    check (planar == if k ≤ 2 then 0 else if k == 3 then 1 else if k < 8 then
      #[6, 30, 90, 630][k - 4]! else freeRank) s!"planar-only bound at k={k}"
    check ((r.total.foldl (· + ·) 0) == 6 ^ k) s!"partition of all strings at k={k}"
    if k ≤ 9 then
      let histogram := aliasSizes.map fun size ↦ (r.occupancies.filter (· == size)).size
      check (histogram == aliasExpected[k - 1]! &&
        r.occupancies.all (fun n ↦ n == 0 || aliasSizes.contains n))
        s!"occupancy alias histogram at k={k}"
    if k ≤ 5 then
      check (monomialBound k perms == #[1, 1, 3, 6, 20][k - 1]!)
        s!"full monomial cyclic bound at k={k}"
    if k == 6 then
      check (r.total[0]! == 720 && r.occupancies[0]! == 1 &&
        r.cyclicBound 0 stabilizers[0]! == 120 && secondUpper == 90)
        "the all-distinct class is the only cyclic exception at six"
    if k == 7 then
      check (secondUpper == 504) "second largest cyclic bound at seven"
    if k ≥ 4 && k ≤ 7 then
      let witness := #[#[2, 1, 1, 0, 0, 0], #[2, 1, 1, 1, 0, 0], #[2, 1, 1, 1, 1, 0],
        #[2, 2, 1, 1, 1, 0]][k - 4]!
      let c := characterOf witness
      let st := stabilizers[c]!
      check (r.occupancies[c]! == 1 && st.size + 1 == #[2, 2, 4, 2][k - 4]! &&
        st.all (fun masks ↦ masks.all fun mask ↦ r.fixedStrings c mask == 0) &&
        r.total[c]! / (st.size + 1) == planar)
        s!"attaining cyclic and planar witness at k={k}"
    if k == 8 then
      check (r.total[characterOf #[1, 1, 1, 3, 3, 3]]! == 0) "missing even character at eight"
      check ((r.total.filter (· != 0)).size == 502) "occupied character count at eight"
      check (r.total[0]! == 1056 && r.free[0]! == 0) "trivial class at eight"
      let minimumFree := (Array.range characterCount).foldl (fun best c ↦
        if c == 0 || r.total[c]! == 0 then best else min best r.free[c]!) (6 ^ 8)
      check (minimumFree == 1120) "fewest free strings among occupied nontrivial classes at eight"
    if k == 9 then
      let bottlenecks := group.map fun p ↦ characterOf (p.map fun i ↦ if i == 5 then 1 else 0)
      let mut minimumOther := 6 ^ 9
      for c in [0:characterCount] do
        if parity c == 1 then
          if bottlenecks.contains c then
            check (r.total[c]! == 6976 && r.free[c]! == 6300 && stabilizers[c]!.size + 1 == 20)
              s!"joint bottleneck character {c}"
          else
            minimumOther := min minimumOther r.free[c]!
      check (minimumOther == 8640) "next smallest free rank at nine"
      check (6300 / 120 == (52 : Nat) && (6300 / 20) / 6 == (52 : Nat))
        "joint identification and transmission dimension"
    IO.println s!"{k}  {freeRank}  {cyclicUpper}  {planar}"
  IO.println "All collective rank checks passed."

end CollectiveRanks

def main : IO Unit := CollectiveRanks.main
