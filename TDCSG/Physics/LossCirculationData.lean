/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenTransferData
public import TDCSG.Physics.LossCirculationCertificate
public import Std.Data.TreeSet.Basic

/-!
# Finite certificates for the reflected transfer losses

Edges are the physical input words. Identical whole words are deduplicated
before computing weighted degrees, and one endpoint pair is a common erased
cell. The replay independently checks the order supplied by weighted peeling.
-/

@[expose] public section

namespace TDCSG.Physics.LossCirculation.Data

open TDCSG.Five TDCSG.Five.GoldenTransfer

/-- An announcement is copied into the receiver and the environment on
both routes. Its contents are part of the input alphabet. -/
inductive Announcement where
  | none
  | plus
  | minus
  | both
  deriving BEq, Inhabited, Repr

/-- One photographed row with both fixed losses already applied. -/
structure Row where
  centre : Cyc
  whole : ByteArray
  lostPlus : ByteArray
  lostMinus : ByteArray
  keptPlus : ByteArray
  keptMinus : ByteArray
  markPlus : ByteArray
  markMinus : ByteArray

/-- The existing seven snapshots, in the order used in the transfer experiment. -/
def crops : Array (Nat × Nat) :=
  #[(67, 8), (67, 12), (84, 12), (100, 16), (134, 8), (134, 20), (168, 24)]

/-- Regression targets, in crop order and then in bare, plus, minus and both
announcement order. The certificate checks recompute all entries. -/
def referenceOptima : Array (Array Nat) :=
  #[#[9, 1, 1, 1], #[9, 1, 1, 1], #[13, 1, 1, 1], #[65, 5, 5, 5],
    #[33, 6, 6, 6], #[203, 43, 43, 43], #[509, 172, 172, 172]]

/-- A fixed-size marker label with empty components for unannounced strings. -/
abbrev Marker := ByteArray × ByteArray

/-- The selected classical side information for a physical row. -/
def Row.marker (row : Row) : Announcement → Marker
  | .none => (ByteArray.empty, ByteArray.empty)
  | .plus => (row.markPlus, ByteArray.empty)
  | .minus => (ByteArray.empty, row.markMinus)
  | .both => (row.markPlus, row.markMinus)

/-- One complete bare read and two ordered restrictions of it. A trit 2
supplies both an occupied bit and a finite-observer marker bit. -/
def photograph (photo : Snapshot) (ports centres : Array Cyc) : Array Row := Id.run do
  let cutPlus := ports.map (HiddenLocation.Crop.erased false)
  let cutMinus := ports.map (HiddenLocation.Crop.erased true)
  return centres.map fun x ↦ Id.run do
    let painted := word .finite photo ports x
    let mut whole := ByteArray.emptyWithCapacity ports.size
    let mut lostPlus := ByteArray.emptyWithCapacity 22
    let mut lostMinus := ByteArray.emptyWithCapacity 22
    let mut keptPlus := ByteArray.emptyWithCapacity (ports.size - 22)
    let mut keptMinus := ByteArray.emptyWithCapacity (ports.size - 22)
    let mut markPlus := ByteArray.emptyWithCapacity (ports.size - 22)
    let mut markMinus := ByteArray.emptyWithCapacity (ports.size - 22)
    for i in [:ports.size] do
      let bit := if painted[i]! == 0 then 0 else 1
      let mark := if painted[i]! == 2 then 1 else 0
      whole := whole.push bit
      if cutPlus[i]! then
        lostPlus := lostPlus.push bit
      else
        keptPlus := keptPlus.push bit
        markPlus := markPlus.push mark
      if cutMinus[i]! then
        lostMinus := lostMinus.push bit
      else
        keptMinus := keptMinus.push bit
        markMinus := markMinus.push mark
    return ⟨x, whole, lostPlus, lostMinus, keptPlus, keptMinus, markPlus, markMinus⟩

/-- One basis row per physical input. The first representative is retained. -/
def physical (announcement : Announcement) (rows : Array Row) : Array Row := Id.run do
  let mut seen : Std.HashSet (ByteArray × Marker) := {}
  let mut result := #[]
  for row in rows do
    let (old, updated) := seen.containsThenInsert (row.whole, row.marker announcement)
    seen := updated
    if !old then result := result.push row
  return result

/-- A witness that the announced marker fails to factor through the bare
occupancy register. The two row centres retain their geometric identities. -/
def markerConflict (announcement : Announcement) (rows : Array Row) : Option (Row × Row) :=
  Id.run do
    let mut seen : Std.HashMap ByteArray Row := {}
    for row in rows do
      let (old, updated) := seen.getThenInsertIfNew? row.whole row
      seen := updated
      if let some earlierRow := old then
        if earlierRow.marker announcement != row.marker announcement then
          return some (earlierRow, row)
    return none

/-- Vertices are numbered in one index space, tagging the two routes.
The edge array keeps one entry per physical input. -/
structure Graph where
  vertexCount : Nat
  edges : Array (Nat × Nat)
  deriving Inhabited

/-- The tagged erased strings include the same announcement at both endpoints. -/
def graph (announcement : Announcement) (rows : Array Row) : Graph := Id.run do
  let mut labels : Std.HashMap (Bool × ByteArray × Marker) Nat := {}
  let mut edges := Array.emptyWithCapacity rows.size
  for row in rows do
    let m := row.marker announcement
    let (oldPlus, newPlus) := labels.getThenInsertIfNew? (false, row.lostPlus, m) labels.size
    let i := oldPlus.getD labels.size
    labels := newPlus
    let (oldMinus, newMinus) := labels.getThenInsertIfNew? (true, row.lostMinus, m) labels.size
    let j := oldMinus.getD labels.size
    labels := newMinus
    edges := edges.push (i, j)
  return ⟨labels.size, edges⟩

/-- The incidence lists repeat a neighbour once per physical row. -/
def Graph.neighbors (g : Graph) : Array (Array Nat) := Id.run do
  let mut neighbors := Array.replicate g.vertexCount #[]
  for (i, j) in g.edges do
    neighbors := neighbors.modify i (·.push j)
    neighbors := neighbors.modify j (·.push i)
  return neighbors

/-- Remove a minimum weighted-degree vertex and assign its deletion time.
The priority set contains the current degree of each remaining vertex. -/
def Graph.peel (g : Graph) : Array Nat := Id.run do
  let neighbors := g.neighbors
  let mut degrees := neighbors.map Array.size
  let mut order := Array.replicate g.vertexCount 0
  let mut queue : Std.TreeSet (Nat × Nat) (fun a b ↦
    if a.1 == b.1 then compare a.2 b.2 else compare a.1 b.1) := {}
  for i in [:g.vertexCount] do
    queue := queue.insert (degrees[i]!, i)
  for k in [:g.vertexCount] do
    let (d, i) := queue.minD (0, 0)
    queue := queue.erase (d, i)
    order := order.set! i k
    for j in neighbors[i]! do
      let e := degrees[j]!
      if queue.contains (e, j) then
        degrees := degrees.set! j (e - 1)
        queue := (queue.erase (e, j)).insert (e - 1, j)
  return order

/-- Recount forward incidence directly on the input rows. Also check that
the offered order is a permutation and every endpoint is in range. -/
def Graph.checkOrder (g : Graph) (order : Array Nat) : Option Nat := Id.run do
  if order.size != g.vertexCount then return none
  let ranks := order.foldl (fun (seen : Std.HashSet Nat) k ↦ seen.insert k) {}
  if ranks.size != g.vertexCount || order.any (· ≥ g.vertexCount) then return none
  let mut charges : List (Fin g.vertexCount) := []
  for (i, j) in g.edges do
    if hi : i < g.vertexCount then
      if hj : j < g.vertexCount then
        if i == j then return none
        charges := earlier (fun k ↦ order[k.val]!) (⟨i, hi⟩, ⟨j, hj⟩) :: charges
      else return none
    else return none
  return some (tallyMaximum charges)

/-- Distinct common cells, the maximum-cell witness and the number of
connected components of the occupied tagged graph. -/
structure Cells where
  count : Nat
  largest : Array Nat
  components : Nat
  deriving Inhabited

/-- Count repeated endpoint pairs, choosing the first maximum reached in
input order. Then traverse the occupied graph to count components. -/
def Graph.cells (g : Graph) : Cells := Id.run do
  let mut counts : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut largest := #[]
  for k in [:g.edges.size] do
    let e := g.edges[k]!
    let cell := (counts.getD e #[]).push k
    counts := counts.insert e cell
    if largest.size < cell.size then largest := cell
  let neighbors := g.neighbors
  let mut seen := Array.replicate g.vertexCount false
  let mut components := 0
  for i in [:g.vertexCount] do
    if seen[i]! then continue
    components := components + 1
    seen := seen.set! i true
    let mut pending := [i]
    while !pending.isEmpty do
      let j :: tail := pending | break
      pending := tail
      for k in neighbors[j]! do
        if seen[k]! then continue
        seen := seen.set! k true
        pending := k :: pending
  return ⟨counts.size, largest, components⟩

/-- Each route uses the same packed basis and transmits the selected marker. -/
def Row.output (row : Row) (announcement : Announcement) (route : Bool) : ByteArray × Marker :=
  (if route then row.keptMinus else row.keptPlus, row.marker announcement)

/-- Sizes of route images, their intersection and the image of their union.
The joint lost and kept counts check injectivity within each fixed route. -/
structure Outputs where
  plus : Nat
  minus : Nat
  overlap : Nat
  lostKeptPlus : Nat
  lostKeptMinus : Nat
  deriving Repr

/-- Measure packed collisions and independently check the diagonal-loss premise. -/
def outputs (announcement : Announcement) (rows : Array Row) : Outputs := Id.run do
  let mut plus : Std.HashSet (ByteArray × Marker) := {}
  let mut minus : Std.HashSet (ByteArray × Marker) := {}
  let mut lostKeptPlus : Std.HashSet (ByteArray × ByteArray × Marker) := {}
  let mut lostKeptMinus : Std.HashSet (ByteArray × ByteArray × Marker) := {}
  for row in rows do
    let m := row.marker announcement
    plus := plus.insert (row.output announcement false)
    minus := minus.insert (row.output announcement true)
    lostKeptPlus := lostKeptPlus.insert (row.lostPlus, row.keptPlus, m)
    lostKeptMinus := lostKeptMinus.insert (row.lostMinus, row.keptMinus, m)
  return ⟨plus.size, minus.size, plus.fold (fun n k ↦ n + if minus.contains k then 1 else 0) 0,
    lostKeptPlus.size, lostKeptMinus.size⟩

end TDCSG.Physics.LossCirculation.Data
