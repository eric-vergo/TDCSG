/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import Lean

/-!
# Exceptional even orders for the planar chord grid

For each order in `[4, 6, 8, 10, 12, 14, 16, 18, 24, 30, 36, 42, 60]`, choose an odd prime
`p` and an element `ζ` of order `N` modulo `p`. Define `d_j = 2 - ζ^j - ζ^(-j)` and fold the
labels to `0 ≤ j ≤ N/2`. For each base `l > 0`, use anchors `(0, 0)` and `(1, 0)` and let
`δ` be either `1` or a fixed nonsquare modulo `p`. The edge label for `(x, y)` and `(X, Y)` is
the positive folded label with residue `d_l * ((x - X)^2 + δ * (y - Y)^2)`, when it exists.

The finite claim is that any clique of size `N - 2` on vertices linked to both anchors,
whose unordered distance sum with the anchors is `N^2` modulo `p`, has the full label matrix
of the regular `N`-gon with the anchors labelled by positions `0` and `l`.
See `notes/proofs/walls-chord-grid-finite.md` for the written reduction to this claim.

Run `lake env lean --run scripts/critical-radius/ChordGrid.lean` for the exact finite computation.
-/

namespace ChordGrid

private structure Case where
  order : Nat
  prime : Nat
  root : Nat
  expectedCore : Nat
  expectedCliques : Nat

private def cases : Array Case := #[
  ⟨4, 5, 2, 16, 13⟩, ⟨6, 19, 8, 27, 45⟩, ⟨8, 17, 2, 42, 7⟩,
  ⟨10, 11, 2, 233, 9⟩, ⟨12, 37, 8, 145, 143⟩, ⟨14, 29, 4, 320, 13⟩,
  ⟨16, 17, 3, 1022, 15⟩, ⟨18, 73, 18, 313, 323⟩, ⟨24, 73, 7, 1938, 575⟩,
  ⟨30, 151, 23, 895, 899⟩, ⟨36, 181, 17, 3466, 1295⟩, ⟨42, 211, 26, 9372, 1763⟩,
  ⟨60, 601, 154, 3589, 3599⟩]

private structure Vertex where
  leftLabel : Nat
  rightLabel : Nat
  x : Nat
  y : Nat
  deriving Inhabited, Repr

private structure Counts where
  vertices : Nat := 0
  core : Nat := 0
  cliques : Nat := 0
  mean : Nat := 0
  deriving Inhabited

/-- All solutions of `δ * y^2 = h` in the base field, grouped by `h`. -/
private def ordinates (p δ : Nat) : Array (Array Nat) := Id.run do
  let mut table := Array.replicate p #[]
  for y in [:p] do
    let h := (δ * y * y) % p
    table := table.modify h (·.push y)
  return table

private def candidates (p l : Nat) (distances : Array Nat) (roots : Array (Array Nat)) :
    Array Vertex := Id.run do
  let d := distances[l]!
  let inverse := ((List.range p).find? fun a ↦ d * a % p == 1).getD 0
  let half := (p + 1) / 2
  let mut vertices := #[]
  for a in [1:distances.size] do
    for b in [1:distances.size] do
      let x := (half * (1 + (p + distances[a]! - distances[b]!) * inverse)) % p
      let h := (distances[a]! * inverse + p - x * x % p) % p
      for y in roots[h]! do
        vertices := vertices.push ⟨a, b, x, y⟩
  return vertices

/-- An entry of zero means that the pair has no edge. -/
private def edgeLabels (p d δ : Nat) (labels : ByteArray) (vertices : Array Vertex) :
    Array ByteArray := Id.run do
  let mut rows := #[]
  for v in vertices do
    let mut row := ByteArray.empty
    for w in vertices do
      let dx := p + v.x - w.x
      let dy := p + v.y - w.y
      let residue := d * (dx * dx + δ * dy * dy) % p
      row := row.push labels[residue]!
    rows := rows.push row
  return rows

private def enoughNeighbors (row : ByteArray) (live : Array Nat) (degree : Nat) : Bool :=
  Id.run do
    let mut count := 0
    for j in live do
      if row[j]! != 0 then
        count := count + 1
        if count == degree then return true
    return false

/-- Delete vertices of degree less than `degree` until no further deletion is possible. -/
private def peel (rows : Array ByteArray) (degree : Nat) (live : Array Nat) : Nat → Array Nat
  | 0 => live
  | fuel + 1 =>
    let remaining := live.filter fun j ↦ enoughNeighbors rows[j]! live degree
    if remaining.size == live.size then live else peel rows degree remaining fuel

private def folded (n a b : Nat) : Nat :=
  let difference := max a b - min a b
  min difference (n - difference)

/-- Assign regular polygon positions, matching the two anchor labels and every pair label. -/
private def regular (n l : Nat) (vertices : Array Vertex) (rows : Array ByteArray)
    (assigned : List (Nat × Nat)) : List Nat → Bool
  | [] => true
  | v :: todo =>
    let site := vertices[v]!
    [site.leftLabel, n - site.leftLabel].any fun j ↦
      folded n l j == site.rightLabel &&
        assigned.all (fun (w, k) ↦ rows[v]![w]!.toNat == folded n j k) &&
        regular n l vertices rows ((v, j) :: assigned) todo

private structure Graph where
  spec : Case
  baseLabel : Nat
  squareClass : Nat
  distances : Array Nat
  vertices : Array Vertex
  rows : Array ByteArray

/-- The vertices in `available` are later than and adjacent to every chosen vertex. -/
private def search (G : Graph) (available : Array Nat) (chosen : List Nat)
    (distanceSum : Nat) (counts : Counts) : Nat → IO Counts
  | 0 => do
    let counts := { counts with cliques := counts.cliques + 1 }
    if distanceSum % G.spec.prime != G.spec.order ^ 2 % G.spec.prime then return counts
    unless regular G.spec.order G.baseLabel G.vertices G.rows [] chosen do
      let points := chosen.map fun i ↦ G.vertices[i]!
      throw (IO.userError s!"nonregular mean clique at order {G.spec.order}, prime {G.spec.prime}, \
        base {G.baseLabel}, square class {G.squareClass}: {repr points}")
    return { counts with mean := counts.mean + 1 }
  | remaining + 1 => do
    let mut counts := counts
    for i in [:available.size - remaining] do
      let v := available[i]!
      let row := G.rows[v]!
      let later := available.extract (i + 1) available.size
      let next := later.filter fun w ↦ row[w]! != 0
      let site := G.vertices[v]!
      let sum := distanceSum + G.distances[site.leftLabel]! + G.distances[site.rightLabel]!
      let sum := chosen.foldl (fun total w ↦ total + G.distances[row[w]!.toNat]!) sum
      counts ← search G next (v :: chosen) sum counts remaining
    return counts

private def checkCase (C : Case) : IO Counts := do
  let n := C.order
  let p := C.prime
  unless n ≥ 4 && n % 2 == 0 && n / 2 < 256 && p > n && p % n == 1 &&
      (List.range (p - 2)).all (fun j ↦ p % (j + 2) != 0) do
    throw (IO.userError s!"invalid order or split prime ({n}, {p})")
  let mut powers := #[1]
  for j in [:n] do powers := powers.push (C.root * powers[j]! % p)
  unless powers[n]! == 1 && !(powers.extract 1 n).contains 1 do
    throw (IO.userError s!"incorrect root order ({n}, {p}, {C.root})")
  let mut distances := #[0]
  let mut labels := ByteArray.mk (Array.replicate p 0)
  for j in [1:n / 2 + 1] do
    let d := (2 + 2 * p - powers[j]! - powers[n - j]!) % p
    unless d != 0 && labels[d]! == 0 do
      throw (IO.userError s!"collapsed folded label ({n}, {p}, {j})")
    distances := distances.push d
    labels := labels.set! d j.toUInt8
  let squareRoots := ordinates p 1
  let some nonsquare := (List.range p).find? (fun a ↦ squareRoots[a]!.isEmpty) |
    throw (IO.userError s!"no nonsquare modulo {p}")
  let mut counts := {}
  for l in [1:n / 2 + 1] do
    let previousMean := counts.mean
    for (δ, roots) in [(1, squareRoots), (nonsquare, ordinates p nonsquare)] do
      let vertices := candidates p l distances roots
      let d := distances[l]!
      let rows := edgeLabels p d δ labels vertices
      let live := peel rows (n - 3) (Array.range vertices.size) vertices.size
      let G := ⟨C, l, δ, distances, vertices, rows⟩
      counts ← search G live [] d
        { counts with vertices := counts.vertices + vertices.size, core := counts.core + live.size }
        (n - 2)
    let expected := if 2 * l == n then 1 else 2
    unless counts.mean - previousMean == expected do
      throw (IO.userError s!"unexpected regular clique count at order {n}, base {l}")
  unless counts.vertices == n ^ 3 / 4 && counts.core == C.expectedCore &&
      counts.cliques == C.expectedCliques && counts.mean == n - 1 do
    throw (IO.userError s!"independent counts differ at order {n}")
  return counts

/-- Run the exact finite check and report counts before and after the mean filter. -/
def run : IO Unit := do
  IO.println "order prime root vertices core cliques mean regular"
  for C in cases do
    let S ← checkCase C
    IO.println s!"{C.order} {C.prime} {C.root} {S.vertices} {S.core} {S.cliques} {S.mean} {S.mean}"

end ChordGrid

def main : IO Unit := ChordGrid.run
