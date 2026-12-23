/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std
import TDCSG.Physics.SpinWrap

/-!
# An exact eightfold correction and wrap controls

Run `lake env lean --run scripts/physics/SpinWrap.lean`. The integer calculation below uses
chronological blocks. Each coordinate pair (a,b) denotes (a + b√2)/2.
-/

open TDCSG TDCSG.Physics TDCSG.Physics.SpinWrap TDCSG.Walls.MixedSpelling
open TDCSG.Physics.SpinMask Equiv

example (k : ℕ) : ∃ X : Fin k ↪ ℂ, (∀ i, X i ∈ Metric.ball 0 (1 / 10)) ∧
    ∀ σ : Perm (Fin k), ∃ w : Word, ∀ i v, (eval 8 8 128 w).2 (frame (X i) v) =
      frame (X (σ i)) v :=
  every_size (by unfold Supercritical.Admissible; decide) (by decide) (by decide) (by norm_num) k

example {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    ∃ u : Fin 2 → Word, FreeGroup.lift (fun i ↦ (eval 8 8 128 (u i)).1) w ≠ 1 :=
  no_law (by unfold Supercritical.Admissible; decide) (by decide) (by decide) (by norm_num) hw

example : slope 4 6 (sweep 4 6 15) = -1 :=
  sweep_slope (by decide) (by decide) (by decide) (by decide) _

#print axioms SpinWrap.correction
#print axioms SpinWrap.isolate
#print axioms SpinWrap.punctured_matching
#print axioms SpinWrap.finite_matching
#print axioms SpinWrap.dense_translations
#print axioms SpinWrap.even_patch
#print axioms SpinWrap.every_size
#print axioms SpinWrap.distinguish
#print axioms SpinWrap.no_law
#print axioms SpinWrap.cycle_powers
#print axioms SpinWrap.disk
#print axioms SpinWrap.bright
#print axioms SpinWrap.density_entry

namespace Replay

private abbrev Q := Int × Int
private abbrev Site := Q × Q

private def sq (x : Q) : Q := (x.1 ^ 2 + 2 * x.2 ^ 2, 2 * x.1 * x.2)

private def positive (p : Q) : Bool :=
  if p.1 ≥ 0 then p.2 ≥ 0 || p.1 ^ 2 > 2 * p.2 ^ 2 else p.2 > 0 && p.1 ^ 2 < 2 * p.2 ^ 2

private def rotate (z : Site) : Site :=
  let x := z.1 + z.2
  let y := z.2 - z.1
  ((x.2, x.1 / 2), (y.2, y.1 / 2))

private structure Run where
  site : Site
  turns : Int := 0
  idle : Nat := 0
  valid : Bool := true
  deriving Repr

private def step (s : Run) (b : Block) : Run := Id.run do
  let c : Site := ((if b.1 then 2 else -2, 0), (0, 0))
  let mut z := s.site - c
  let excess := (sq z.1 + sq z.2) - ((256 ^ 2, 0) : Q)
  if excess == (0, 0) then return {s with valid := false}
  if positive excess then return {s with idle := s.idle + 1}
  for _ in [:(b.2 % 8).toNat] do
    if (z.1.1 + z.2.1) % 2 != 0 then return {s with valid := false}
    z := rotate z
  return {s with site := z + c, turns := s.turns + b.2}

private def four : Word := [(false, -4), (true, 4)]

private def conjugateBy (k : Int) (w : Word) : Word :=
  [(false, -k)] ++ w ++ [(false, k)]

private def diagonal : Word := conjugateBy 1 four ++ conjugateBy (-1) four

/-- Interleave opposite horizontal steps to translate by 4(a + b√2). -/
private def horizontal (a b : Int) : Word := Id.run do
  let u := if a < 0 then undo four else four
  let v := if b < 0 then undo diagonal else diagonal
  let mut out := #[]
  let n := a.natAbs + b.natAbs
  for i in [:n] do
    out := out ++ (if (i + 1) * a.natAbs / n > i * a.natAbs / n then u else v).toArray
  return out.toList

private def access (inside : Bool) : Word :=
  (if inside then horizontal (-194) 137 else horizontal (-95) 67) ++
    horizontal (-6) 0 ++ conjugateBy (-2) (horizontal 0 16) ++
    horizontal 0 16 ++ horizontal 6 0

private def displacement : Word := horizontal 577 (-408)

private def correctionWord (inside proper : Bool) : Word :=
  let g := access inside ++ [(false, 1)] ++ (sweep 8 8 15).reverse
  g ++ (if proper then undo displacement else displacement) ++ undo g ++ undo displacement

private def run (z : Site) (w : Word) : Run := w.foldl step {site := z}

def check : IO Unit := do
  let a := correctionWord true true
  let b := correctionWord false true
  let w := a ++ undo b
  let d : Site := ((4616, -3264), (0, 0))
  let mut delta := d
  for _ in [:7] do delta := rotate delta
  delta := delta - d
  let origin : Site := ((0, 0), (0, 0))
  let s : Q := (1584, -1120)
  let t : Site := (s, (0, 0))
  let u : Site := ((0, 0), s)
  for z in [origin, t, -t, u, -u] do
    let out := run z w
    let target := if z == origin then delta else z
    unless out.valid && out.site == target && out.turns == 0 &&
        out.idle == (if z == origin then 2 else if z == t || z == u then 4 else 0) do
      throw <| IO.userError s!"correction failed at {z}, got {repr out}"
  let wrong := run origin (correctionWord false false)
  unless wrong.valid && wrong.site == -d - d && wrong.idle == 2 && wrong.turns == 0 do
    throw <| IO.userError s!"drift control failed {repr wrong}"
  IO.println s!"{w.length} signed blocks, five sites, incorrect middle shift gives −2d"
  let mut cases := 0
  for k in [1:41] do
    for i in [:k] do
      for sign in [false, true] do
        let mut pos := i
        let mut neg := false
        for j in [:k+1] do
          unless pos == (i + j) % k && neg == (sign && i + j ≥ k) do
            throw <| IO.userError s!"wrap mismatch {k}, {i}, {j}"
          cases := cases + 1
          pos := (pos + 1) % k
          if pos == 0 && sign then neg := !neg
  IO.println s!"{cases} signed shift comparisons across both seam choices"

end Replay

def main : IO Unit := Replay.check
