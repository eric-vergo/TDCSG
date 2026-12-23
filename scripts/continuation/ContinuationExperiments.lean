/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSGCompute.Field
import Std.Data.HashMap

/-!
# Exact continuation experiments

Run `lake env lean --run scripts/continuation/ContinuationExperiments.lean` after building
`TDCSGCompute.Field`. A frame is a scaled endpoint and the exponent of
the linear part in the common cyclotomic field. These determine the affine
map since the seed is fixed. A complex scale allows necklace corners to be
stored without division.
-/

open TDCSGCompute

namespace ContinuationSearch

abbrev Frame := Elem × Nat

/-- The two disk orders divide the order of the field. -/
structure Model where
  field : CycField
  left : Nat
  right : Nat
  scale : Elem
  seed : Elem

/-- An outgoing edge records its target and squared cost in scaled coordinates. -/
def edges (m : Model) (f : Frame) : Array (Frame × Elem) := Id.run do
  let F := m.field
  let mut out := #[]
  for (c, n) in [(F.neg m.scale, m.left), (m.scale, m.right)] do
    let v := F.sub f.1 c
    let d := F.normSq v
    for k in [F.n / n, F.n - F.n / n] do
      out := out.push ((F.add c (F.mulZetaPow v k), (f.2 + k) % F.n), d)
  return out

def compareSq (F : CycField) (x y : Elem) : IO Ordering := do
  let some o := F.compareReal x y | throw (IO.userError "undecided comparison")
  return o

abbrev Prices := Std.HashMap Frame Elem

/-- Expand only frames whose minimum cost improved at the previous length.
Keep the two layers separate so no word exceeds the stated bound. -/
def search (m : Model) (limit : Elem) (strict : Bool) (depth : Nat) :
    IO (Prices × Bool) := do
  let F := m.field
  let root : Frame := (m.seed, 0)
  let mut best : Prices := (∅ : Prices).insert root F.zero
  let mut frontier := #[root]
  for _ in [:depth] do
    let mut layer : Prices := ∅
    for f in frontier do
      let p := best[f]!
      for (g, d) in edges m f do
        let cmp ← compareSq F d limit
        if cmp == .gt || (strict && cmp == .eq) then continue
        let t := if (← compareSq F p d) == .gt then p else d
        if let some u := layer[g]?.orElse (fun _ ↦ best[g]?) then
          if (← compareSq F t u) != .lt then continue
        layer := layer.insert g t
    if layer.isEmpty then return (best, true)
    frontier := #[]
    for (g, t) in layer do
      best := best.insert g t
      frontier := frontier.push g
  return (best, false)

/-- Count distinct points, motions, and point/disk incidences on the boundary. -/
def summary (m : Model) (limit : Elem) (result : Prices × Bool) : String := Id.run do
  let mut pts : Std.HashSet Elem := ∅
  let mut contacts := 0
  for ((z, _), _) in result.1 do
    if pts.contains z then continue
    pts := pts.insert z
    for c in [m.scale, m.field.neg m.scale] do
      if m.field.normSq (m.field.sub z c) == limit then contacts := contacts + 1
  return s!"{pts.size}/{result.1.size}/{contacts}{if result.2 then "" else "+"}"

def report (name : String) (m : Model) (limit : Elem) (depth : Nat) : IO Unit := do
  let strict ← search m limit true depth
  let closed ← search m limit false depth
  IO.println s!"{name} {summary m limit strict} {summary m limit closed}"

/-- Count motions with a cheaper representative at twice the depth, then those
with two successive improvements. -/
def probe (m : Model) (limit : Elem) (depth : Nat) : IO Unit := do
  let (p, _) ← search m limit false depth
  let (q, _) ← search m limit false (2 * depth)
  let (r, _) ← search m limit false (4 * depth)
  let mut first := 0
  let mut twice := 0
  for (f, d) in p do
    if (← compareSq m.field q[f]! d) == .lt then
      first := first + 1
      if (← compareSq m.field r[f]! q[f]!) == .lt then twice := twice + 1
  IO.println s!"probe {m.left},{m.right} {p.size}/{q.size}/{r.size} {first}/{twice}"
  if m.left == 10 then
    let f : Frame := (#[5, -6, 2, 3], 3)
    let (deep, _) ← search m limit false (8 * depth)
    let t := r[f]!
    IO.println s!"prices {p[f]!} {q[f]!} {t} {deep[f]!}"
    let back := { m with seed := f.1 }
    let rev ← search back t true (8 * depth)
    if !rev.2 || rev.1.keys.any (fun g ↦ g.1 == m.seed) then
      throw (IO.userError "reverse search did not exclude the source")
    IO.println s!"reverse {summary back t rev} excludes zero"
    let mut certified := 0
    for (g, d) in p do
      if (← compareSq m.field q[g]! d) != .lt then continue
      if (← compareSq m.field r[g]! q[g]!) != .lt then continue
      let (states, done) ← search { m with seed := g.1 } r[g]! true (8 * depth)
      if done && !states.keys.any (fun h ↦ h.1 == m.seed) then certified := certified + 1
    IO.println s!"excluded {certified}/{twice}"

def run : IO Unit := do
  for n in [5, 6, 7, 8, 10, 12] do
    let F := CycField.make n
    let scale := F.addInt (F.zetaPow 1) 1
    let seed := F.addInt (F.zetaPow 1) (-1)
    let m : Model := ⟨F, n, n, scale, seed⟩
    let contact := F.add scale (F.mulZetaInv (F.sub seed scale))
    report s!"inner {n}" m (F.normSq (F.add seed scale)) 24
    report s!"outer {n}" m (F.normSq (F.add contact scale)) 24
  for n in [5, 10] do
    let F := CycField.make n
    let m : Model := ⟨F, n, n, F.one, F.zero⟩
    let corner := F.sub (F.zetaPow 1) (F.zetaPow (-1))
    let r := F.normSq (F.addInt corner 1)
    report s!"critical {n}" m r 48
    probe m (F.ofInt (if n == 5 then 5 else 3)) 12
  for (a, b) in [(3, 4), (4, 3)] do
    let F := CycField.make (Nat.lcm a b)
    let m : Model := ⟨F, a, b, F.one, F.zero⟩
    for r in [1, 5, 7] do
      report s!"mixed {a},{b} {r}" m (F.ofInt r) 24
    probe m (F.ofInt 7) 12

end ContinuationSearch

def main : IO Unit := ContinuationSearch.run
