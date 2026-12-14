/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HiddenLocationCrop

/-!
# Executable frozen hardware for the golden transfer test

The input orbit is the closed interior action from zero. A second,
finite exterior observation supplies a registered marker on occupied
ports. Candidate target sites are enumerated independently of the
interior orbit.
-/

@[expose] public section

namespace TDCSG.Five.GoldenTransfer

open Cyc
open TDCSG.Physics.HiddenLocation.Crop (origin re2 lexLt erased registered)

/-- Which sites can belong to the prescribed translated index-one tiling. -/
def classOne (q : Cyc) : Bool :=
  q.c0 % 2 == 1 && q.c1 % 2 == 0 && q.c2 % 2 == 0 && q.c3 % 2 == 0

/-- The prescribed Penrose vertex decision at shift `u = 1`, in chart
`q = -1 + 2y`. No boundary ties occur at this shift. -/
def target (q : Cyc) : Bool := Id.run do
  if !classOne q then return false
  let s := ((q.c0 + q.c1 + q.c2 + q.c3 + 1) / 2) % 5
  if s == 0 then return false
  let sign : Int := if s == 1 || s == 3 then 1 else -1
  let mut w : Cyc := ⟨q.c0 - q.c2 + 3, q.c3 - q.c2, q.c1 - q.c2, -q.c2⟩
  for _ in [:5] do
    let (a, b) := re2 w
    let shift := if s == 2 || s == 3 then 2 else 0
    if !nonnegCheck (sign * a + shift) (sign * b + 2) then return false
    w := w.mulZetaInv
  return true

/-- Length of the unique weight-zero representative, when it exists. -/
def exteriorCost (q : Cyc) : Option Nat :=
  let sum := q.c0 + q.c1 + q.c2 + q.c3
  if sum % 5 != 0 then none else
    let m := sum / 5
    some ((q.c0 - m).natAbs + (q.c1 - m).natAbs + (q.c2 - m).natAbs +
      (q.c3 - m).natAbs + m.natAbs)

/-- Actual exterior observer at centre 9 and the specified stage. Its
scale is `2τ^stage`, with a budget of `2F_(stage+2)` switches.
In the Penrose chart the registration pulls back by `z = -τ(y+1)`. -/
def finiteMark (stage : Nat) (q : Cyc) : Bool := Id.run do
  if !classOne q then return false
  let mut h : Cyc := ⟨(q.c0 + 3) / 2, q.c1 / 2, q.c2 / 2, q.c3 / 2⟩
  for _ in [:stage + 1] do
    h := h.mulPhi - h
  let budget := 2 * Nat.fib (stage + 2)
  let fits (p : Cyc) := (exteriorCost p).any (· ≤ budget)
  return fits ((5 : Int) • right - h) || fits (h - (4 : Int) • right)

/-- The two comparison observers and the fixed finite phase-one source. -/
inductive Reading where
  | bare
  | finite
  | limit
  deriving BEq, Inhabited

/-- Physical disk of radius `radius` in the magnified `q` chart. -/
def inDisk (radius : Nat) (origin q : Cyc) : Bool :=
  memCheckAt (radius * radius : Int) 0 origin q

/-- The targets in a complete circular crop, including targets absent from
every photographed layer. In the representation q = u + ζv with real golden
integers u and v, their internal components have absolute value below 11. -/
def targetCrop (radius : Nat) : Array Cyc := Id.run do
  let mut coefficients := #[]
  for i in [:2 * (radius + 6) + 1] do
    let b : Int := (i : Int) - (radius + 6 : Nat)
    for j in [:2 * (radius + 18) + 1] do
      let a : Int := (j : Int) - (radius + 18 : Nat)
      if nonnegCheck (11 - a - b) b && nonnegCheck (11 + a + b) (-b) then
        coefficients := coefficients.push (linePt right a b)
  let mut out := #[]
  for u in coefficients do
    for v in coefficients do
      let q := u + v.mulZeta
      if target q && inDisk radius origin q then out := out.push q
  return out.qsort lexLt

/-- A snapshot of the actual orbit. The count includes all globally reached
sites. The set keeps magnified positions in the requested display crop. -/
structure Snapshot where
  depth : Nat
  count : Nat
  sites : Std.HashSet Cyc
  finiteMarks : Std.HashSet Cyc
  limitMarks : Std.HashSet Cyc

/-- Exact breadth-first search at squared radius `3 + φ + 1/100`.
Both signed directions are available in either closed disk. Search is
global and the crop is applied only after magnifying distinct endpoints. -/
def walk (depths : Array Nat) (outer : Nat) : Array Snapshot := Id.run do
  let mut seen : Std.HashSet Cyc := {origin}
  let mut layer := #[origin]
  let mut crop : Std.HashSet Cyc := {origin}
  let mut result := #[]
  for n in [1:depths.foldl max 0 + 1] do
    let mut next := #[]
    for q in layer do
      for c in [left, right] do
        if memCheckAt 301 100 origin ((10 : Int) • (q - q.mulZeta - c)) then
          for w in [q.mulZeta + c, (q-c).mulZetaInv] do
            if seen.contains w then continue
            seen := seen.insert w
            next := next.push w
            let x := linePt w 5 8
            if inDisk outer origin x then crop := crop.insert x
    layer := next
    if depths.contains n then
      result := result.push
        ⟨n, seen.size, crop, crop.filter (finiteMark 17), crop.filter registered⟩
  return result

/-- The photographed row centres of a circular crop in fixed lexicographic order. -/
def rows (snapshot : Snapshot) (radius : Nat) : Array Cyc :=
  (snapshot.sites.toArray.filter (inDisk radius origin)).qsort lexLt

/-- Freeze the union of observed offsets and their reflections on the
training rows. Reflected routes then erase equal numbers of ports. -/
def hardware (snapshot : Snapshot) (centres : Array Cyc) (radius : Nat) : Array Cyc :=
  let trainingOuter := snapshot.sites.toArray
  let ports := centres.foldl (fun sites x ↦ trainingOuter.foldl (fun seen y ↦
    if inDisk radius x y then (seen.insert (y-x)).insert (x-y) else seen) sites)
    ({} : Std.HashSet Cyc)
  ports.toArray.qsort lexLt

/-- Fixed port symbols: empty, occupied and occupied with a marker. -/
def word (reading : Reading) (snapshot : Snapshot) (ports : Array Cyc) (x : Cyc) : ByteArray :=
  let marks := match reading with
    | .bare => ({} : Std.HashSet Cyc)
    | .finite => snapshot.finiteMarks
    | .limit => snapshot.limitMarks
  ports.foldl (fun bits offset ↦
    let site := x + offset
    let symbol := if snapshot.sites.contains site then (if marks.contains site then 2 else 1) else 0
    bits.push symbol) (ByteArray.emptyWithCapacity ports.size)

/-- The two erased sets and two survivor sets in the original common port order. -/
def split (ports : Array Cyc) (route : Bool) : Array Cyc × Array Cyc :=
  (ports.filter (erased route), ports.filter fun x ↦ !erased route x)

/-- A local majority rule on the frozen hardware. The pair stores the
counts of negative and positive training labels. -/
abbrev Table := Std.HashMap ByteArray (Nat × Nat)

/-- Fit the table once, including every photographed centre and all five
coarse classes. Equal counts give the negative label. -/
def train (reading : Reading) (snapshot : Snapshot) (ports centres : Array Cyc) : Table :=
  centres.foldl (fun tab x ↦
    let key := word reading snapshot ports x
    let (no, yes) := tab.getD key (0, 0)
    tab.insert key (if target x then (no, yes+1) else (no+1, yes))) {}

/-- An unknown class stays distinguishable from the majority decision false. -/
def Table.lookup (table : Table) (key : ByteArray) : Option Bool :=
  (table.get? key).map fun (no, yes) ↦ no < yes

/-- The row and route appearing in an exact decoded match. -/
abbrev RowRoute := Cyc × Bool

/-- The loaded dictionary preserves all candidates for a packed key.
An empty result is unseen and multiplicity greater than one is ambiguous. -/
abbrev Dictionary := Std.HashMap ByteArray (Array RowRoute)

/-- Compile both routes into one dictionary. The route flag is absent
from the input, and the survivor addresses are discarded on packing. -/
def trainRoutes (reading : Reading) (snapshot : Snapshot) (ports centres : Array Cyc) :
    Dictionary :=
  [false, true].foldl (fun table route ↦
    let (_, kept) := split ports route
    centres.foldl (fun tab x ↦
      let key := word reading snapshot kept x
      tab.insert key ((tab.getD key #[]).push (x, route))) table) {}

/-- A reproducible short label for the four integral coefficients. -/
def address (q : Cyc) : String := s!"{q.c0},{q.c1},{q.c2},{q.c3}"

end TDCSG.Five.GoldenTransfer
