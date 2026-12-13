/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Partial

/-!
# Search for rotations starting at the critical points

Run `report` to enumerate all incommensurable shift pairs obtainable
by covering each branch by paths of one or two rows. The theorem file rechecks
the selected paths as disk words independently of this search.
-/

namespace TDCSG.Suspension.Partial.Search

open CycQ

variable {m : ℕ}

private def inverse (e : Entry m) : Entry m :=
  let c := if e.pos then -e.c else e.c
  let x := Lin.act e.pos e.c e.lo
  let y := Lin.act e.pos e.c e.hi
  ⟨[], e.pos, c, if e.pos then x else y, if e.pos then y else x⟩

private def compose (h k : Quad m) (u v : Entry m) : Entry m :=
  let w := inverse u
  let x := Lin.act w.pos w.c (if w.pos then v.lo else v.hi)
  let y := Lin.act w.pos w.c (if w.pos then v.hi else v.lo)
  ⟨[], u.pos == v.pos, (if v.pos then u.c else -u.c) + v.c,
    if Lin.le h k x u.lo then u.lo else x, if Lin.le h k u.hi y then u.hi else y⟩

-- Merge all intervals of the same shift that extend a connected component
-- rightwards from x. Each strict extension exhausts at least one interval.
private def covers (h k : Quad m) (rows : List (Entry m)) (c x y : Quad m) : Bool :=
  let matchesShift := rows.filter fun e ↦ e.c == c
  let step := fun (s : Lin m) ↦ matchesShift.foldl (fun t e ↦
    if Lin.le h k e.lo t && Lin.le h k t e.hi then e.hi else t) s
  Lin.le h k (endpoint y) (step^[matchesShift.length] (endpoint x))

private def search (h k : Quad m) (F : List (Entry m)) (inv two : Bool) :
    List (ℤ × ℤ × ℤ × ℤ) := Id.run do
  let rows := if inv then F ++ F.map inverse else F
  let paths := if two then rows ++ rows.flatMap (fun u ↦ rows.map (compose h k u)) else rows
  let trans := paths.filter fun e ↦ e.pos && !Lin.le h k e.hi e.lo
  let shifts := (trans.map Entry.c).eraseDups
  let positive := fun q ↦ !Lin.le h k (endpoint q) (endpoint (0 : Quad m))
  let mut out := []
  for a in shifts.filter positive do
    for b in (shifts.map Neg.neg).filter positive do
      if a.a * b.b != a.b * b.a && covers h k trans a 0 b && covers h k trans (-b) b (a + b) then
        out := (a.a, a.b, b.a, b.b) :: out
  return out

/-- Print the two doubled shifts as four integer coefficients for each accepted pair. -/
public def report : IO Unit := do
  for inv in [false, true] do
    for two in [false, true] do
      IO.println s!"inverses={inv} pairs={two}"
      IO.println s!"8  {search Eight.radicand Eight.radicand Eight.family inv two}"
      IO.println s!"12 {search Twelve.radicand₁ Twelve.radicand₂ Twelve.family inv two}"

end TDCSG.Suspension.Partial.Search
