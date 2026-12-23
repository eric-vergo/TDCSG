/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Supercritical.BoxHeightCheck

/-!
# Search for mixed-order sector certificates

The search proposes Gaussian rational roots using Machin's formula for π
and the exponential series. The kernel rechecks the root residuals, the
choice of exponent, every path and complete coverage by the chosen cells.
-/

open TDCSG.Supercritical.Height.Mixed.Boxes

private def scale : ℤ := 10 ^ 170

private def atanInv (x : ℤ) : ℤ := Id.run do
  let mut sum := 0
  let mut t := scale / x
  for j in [:150] do
    sum := sum + t / (2 * j + 1 : ℤ)
    t := -t / (x * x)
  return sum

private def seed (a : ℕ) : Gauss := Id.run do
  let θ := 2 * (16 * atanInv 5 - 4 * atanInv 239) / a
  let mut (x, y) := (scale, (0 : ℤ))
  let mut (u, v) := (x, y)
  for j in [1:130] do
    let d := j * scale
    let (u', v') := (-v * θ / d, u * θ / d)
    (u, v) := (u', v')
    (x, y) := (x + u, y + v)
  return ⟨x * D / scale, y * D / scale⟩

private def choices : List (ℕ × ℕ × ℕ) := [
  (7, 8, 11), (9, 7, 11), (8, 9, 5), (10, 7, 3), (10, 8, 3), (10, 9, 7),
  (11, 7, 2), (11, 8, 3), (11, 9, 4), (10, 11, 3), (12, 7, 13), (12, 8, 7),
  (12, 9, 5), (10, 12, 19), (11, 12, 19), (13, 7, 3), (13, 8, 3), (13, 9, 8),
  (10, 13, 3), (11, 13, 3), (13, 12, 5), (14, 7, 3), (14, 8, 3), (14, 9, 19),
  (10, 14, 3), (11, 14, 9), (14, 12, 5), (13, 14, 3), (15, 7, 8), (15, 8, 7),
  (15, 9, 4), (15, 10, 7), (15, 11, 4), (12, 15, 7), (13, 15, 4), (14, 15, 11),
  (16, 7, 9), (16, 8, 7), (16, 9, 7), (16, 10, 7), (11, 16, 7), (16, 12, 5),
  (13, 16, 3), (14, 16, 3), (15, 16, 7), (17, 7, 3), (17, 8, 3), (17, 9, 4),
  (17, 10, 3), (17, 11, 4), (17, 12, 5), (13, 17, 3), (17, 14, 3), (15, 17, 4),
  (17, 16, 3), (18, 7, 13), (18, 8, 7), (18, 9, 7), (18, 10, 7), (11, 18, 7),
  (18, 12, 5), (13, 18, 5), (14, 18, 5), (15, 18, 7), (16, 18, 5), (17, 18, 5),
  (19, 7, 3), (19, 8, 3), (19, 9, 4), (10, 19, 3), (11, 19, 3), (19, 12, 5),
  (13, 19, 3), (14, 19, 3), (15, 19, 4), (16, 19, 3), (17, 19, 3), (18, 19, 5)]

private def shortPaths (F : Frame) (c : Cell) : Array Path := Id.run do
  let mut paths := #[]
  for i in [:F.a] do
    let e := (F.dir i 0).twice
    unless within c e do continue
    for j in [:F.b] do
      if within c (e.sub (F.dir i j).twice) then
        paths := paths.push ⟨i, j, i, j⟩
  return paths

private def extend (F : Frame) (c : Cell) (paths : Array Path) : Array Path := Id.run do
  let mut out := #[]
  for P in paths do
    let f := (F.dir P.i 0).twice.sub (F.dir P.i P.j).twice
    for l in [:F.a] do
      let g := f.add (F.dir l P.j).twice
      unless within c g do continue
      for r in [:F.b] do
        if within c (g.sub (F.dir l r).twice) then
          out := out.push ⟨P.i, P.j, l, r⟩
  return out

private def triangle (F : Frame) (paths : Array Path) : Option Cover := Id.run do
  let gains := paths.map fun p ↦ (p, gain F p)
  for (p, u) in gains do
    for (q, v) in gains do
      unless left u v do continue
      for (r, w) in gains do
        if left v w && left w u then return some (.leaf p q r)
  return none

private def search (F : Frame) (c : Cell) : ℕ → Option Cover
  | 0 => none
  | n + 1 => do
    let paths := shortPaths F c
    if let some T := triangle F paths then return T
    if let some T := triangle F (extend F c paths) then return T
    return .node (← search F (c.child false false) n) (← search F (c.child false true) n)
      (← search F (c.child true false) n) (← search F (c.child true true) n)

private def showPath (P : Path) := s!"⟨{P.i}, {P.j}, {P.l}, {P.r}⟩"

private def showCover (indent : String) : Cover → String
  | .leaf p q r => s!"(.leaf {showPath p} {showPath q} {showPath r})"
  | .node p q r s =>
    let i := indent ++ "  "
    "(.node\n" ++ i ++ showCover i p ++ "\n" ++ i ++ showCover i q ++ "\n" ++
      i ++ showCover i r ++ "\n" ++ i ++ showCover i s ++ ")"

private def showCoord (x : ℤ) : String :=
  s!"{x / 10 ^ 75} * 10 ^ 75 +\n      {x % 10 ^ 75}"

def main : IO Unit := do
  IO.println "def proposal : ℕ → Gauss"
  for n in [7:20] do
    let p := seed n
    unless rootTest p n do throw (IO.userError s!"root failure for {n}")
    IO.println s!"  | {n} =>\n    ⟨{showCoord p.x},\n     {showCoord p.y}⟩"
  IO.println "  | _ => ⟨0, 0⟩\n"
  IO.println "def routes : List (ℕ × ℕ × ℕ × Cover) := ["
  for (a, b, k) in choices, index in [:choices.length] do
    let F := Frame.mk a b k (seed a) (seed b)
    let c := initial (if 13 ≤ a then 25 else if 11 ≤ a then 30 else if 9 ≤ a then 37 else
      if 8 ≤ a then 42 else 49)
    let some T := search F c 3 | throw (IO.userError s!"no cover for {a}, {b}")
    unless T.check F c do throw (IO.userError s!"invalid cover for {a}, {b}")
    let last := if index + 1 == choices.length then "]" else ","
    IO.println s!"  ({a}, {b}, {k},\n    {showCover "    " T}){last}"
