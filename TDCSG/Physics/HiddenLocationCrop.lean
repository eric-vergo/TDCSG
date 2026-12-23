/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five.Cyclotomic
public import Std.Data.HashSet

/-!
# Exact fivefold occupation crops for a reflected pair of disks

The crop enumerator is the one used in `scripts/physics/CollectiveMemory.lean`.
The registered phase test specializes the matched marker in
`scripts/walls/GoldenRegistration.lean`.
-/

@[expose] public section

open TDCSG.Five Cyc

namespace TDCSG.Physics.HiddenLocation.Crop

deriving instance Hashable for Cyc

/-- The origin of the physical chart. -/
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

/-- Sort offsets by their four cyclotomic coefficients. -/
def lexLt (q v : Cyc) : Bool :=
  compare [q.c0, q.c1, q.c2, q.c3] [v.c0, v.c1, v.c2, v.c3] == .lt

/-- The two positions restored in the closed crop. -/
def contacts : Array Cyc :=
  let q := (2 : Int) • right.mulZeta.mulZeta
  #[origin - q, q]

/-- The two reflected disk centers in the same physical chart as the offsets. -/
def center (s : Bool) : Cyc :=
  let q := linePt right.mulZeta.mulZeta 1 1
  if s then origin - q else q

/-- Whether the radius-`τ` loss at the chosen center removes this offset. -/
def erased (s : Bool) (q : Cyc) : Bool :=
  memCheckAt 2 (-1) (center s) q

/-- The matched phase-one marker with registration `-1` on the class
`q = -1 + 2y`. The tie convention uses a negative real displacement. -/
def registered (q : Cyc) : Bool := Id.run do
  if q.c0 % 2 != 1 || q.c1 % 2 != 0 || q.c2 % 2 != 0 || q.c3 % 2 != 0 then
    return false
  let residue := ((q.c0 + q.c1 + q.c2 + q.c3 + 1) / 2) % 5
  if residue != 4 && residue != 0 then return false
  let mut w : Cyc := ⟨q.c0 - q.c2 + 3, q.c3 - q.c2, q.c1 - q.c2, -q.c2⟩
  for j in [:5] do
    let (a, b) := re2 w
    for e in [1, -1] do
      let A := -2 - e * a
      let B := 4 - e * b
      if !nonnegCheck A B || (A == 0 && B == 0 && ((j == 2 || j == 3) == (e > 0))) then
        return false
    w := w.mulZetaInv
  return true

/-- The row centres in the radius-three crop. -/
def rows (fill : Bool) : Array Cyc := ((crop 3 fill).map Prod.fst).qsort lexLt

/-- A radius-five observation around each centre, including possible sites in
the outer radius-eight crop. -/
def patterns (fill : Bool) : Array (Cyc × Std.HashSet Cyc) :=
  let outer := crop 8 fill
  (rows fill).map fun x ↦ (x, occupation outer 5 x)

/-- The lexicographic union of occupied offsets in the supplied rows. -/
def hardware (ps : Array (Cyc × Std.HashSet Cyc)) : Array Cyc :=
  let sites := ps.foldl (fun seen (_, p) ↦ p.fold (fun acc x ↦ acc.insert x) seen)
    ({} : Std.HashSet Cyc)
  sites.toArray.qsort lexLt

/-- The prescribed offsets that survive route `s`, still in common order. -/
def surviving (sites : Array Cyc) (s : Bool) : Array Cyc :=
  sites.filter fun x ↦ !erased s x

/-- The two route outputs in their common port order. -/
structure Observation where
  row : Cyc
  route : Bool
  lost : Array Bool
  kept : Array Bool
  mark : Array Bool
  deriving Repr

/-- Pack the lost bits, retained bits and the registered phase of each
occupied retained port. An empty port has marker zero. -/
def observe (sites : Array Cyc) (ps : Array (Cyc × Std.HashSet Cyc)) : Array Observation :=
  let lost (s : Bool) := sites.filter (erased s)
  let keep := surviving sites
  #[false, true].flatMap fun s ↦
    let e := lost s
    let r := keep s
    ps.map fun (x, p) ↦
      ⟨x, s, e.map p.contains, r.map p.contains,
        r.map fun t ↦ p.contains t && registered (x + t)⟩

/-- Predict the closed crop on fixed hardware by restoring the known
contacts around every training centre. -/
def restore (ps : Array (Cyc × Std.HashSet Cyc)) : Array (Cyc × Std.HashSet Cyc) :=
  ps.map fun (x, p) ↦ (x, contacts.foldl (fun q v ↦ q.insert (v - x)) p)

/-- A common erased-record triple, in the four-coefficient basis. -/
def triple : Array Cyc := #[⟨1, 0, -2, 0⟩, ⟨1, 2, 0, 0⟩, ⟨1, 2, 2, 2⟩]

/-- A pair with better coherent-location decoding than flagged decoding. -/
def pair : Cyc × Cyc := (⟨2, 2, 2, 2⟩, ⟨2, 0, 0, 0⟩)

end TDCSG.Physics.HiddenLocation.Crop
