/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std
import TDCSG.Walls.MixedSpelling

/-!
# Exact mixed-order tests

Run `lake env lean --run scripts/walls/MixedSpelling.lean`. The independent integer replay
uses the Eisenstein plane with ω = exp(−πi/3). It evaluates signed disk powers
at radius 25, their unrestricted versions and both exponent sums.
-/

open TDCSG TDCSG.Walls.MixedSpelling TDCSG.Physics.SpinMask TDCSG.Supercritical

example {w : Word} {x : ℂ} (hx : x ∈ closedUnion 26)
    (hy : point 3 7 w x ∈ closedUnion 26) :
    ∃ u, Active 3 7 26 u x ∧ turns u = turns w ∧ point 3 7 u = point 3 7 w ∧
      ∀ v, (eval 3 7 26 u).2 (x, v) = transport 3 7 w x v :=
  signed_closed (by decide) (by decide) (by norm_num) hx hy

example {w : Word} {x : ℂ} (hx : x ∈ openUnion 26) (hy : point 3 3 w x ∈ openUnion 26) :
    ∃ t < 26, Spells 3 3 t x (point 3 3 w x) (turns w) :=
  strict (by decide) (by decide) (by norm_num) hx hy

example : character 3 6 (turns [(false, 3)]) = -1 := by
  simpa [character, turns] using halfPhase_order (m := 3) (by decide)

#print axioms decompose
#print axioms Grid.reduce
#print axioms signed_closed
#print axioms signed_strict
#print axioms replay

namespace ExactReplay

private abbrev Site := Int × Int

private def normSq (z : Site) := z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2

private def rotate (z : Site) : Site := (-z.2, z.1 + z.2)

private structure State where
  site : Site
  left : Int := 0
  right : Int := 0
  peak : Int := 0
  deriving Repr

private def step (restricted : Bool) (s : State) (p : Block) : State := Id.run do
  let c := if p.1 then 1 else (-1 : Int)
  let mut z := (s.site.1 - c, s.site.2)
  let d := normSq z
  if restricted && d > 625 then return {s with peak := max s.peak d}
  let k := (if p.1 then 1 else 2 : Int) * p.2
  for _ in [:(k % 6).toNat] do
    z := rotate z
  return ⟨(z.1 + c, z.2), s.left + (if p.1 then 0 else p.2),
    s.right + (if p.1 then p.2 else 0), max s.peak d⟩

private def run (restricted : Bool) (x : Site) (w : Word) : State :=
  w.reverse.foldl (step restricted) {site := x}

private def same (s t : State) := s.site == t.site && s.left == t.left && s.right == t.right

private def phase (s : State) := (2 * s.left + s.right) % 12

private def e : Word := [(false, 1), (true, 1), (false, -1), (true, -1)]
private def f : Word := [(false, 1)] ++ e ++ [(false, -1)]
private def repeated (w : Word) := (List.replicate 16 w).flatten
private def inverse (w : Word) : Word := w.reverse.map fun p ↦ (p.1, -p.2)
private def wide :=
  e ++ repeated e ++ repeated f ++ inverse (repeated e) ++ inverse (repeated f)

def check : IO Unit := do
  let mut count := 0
  for a in [0:9] do
    for b in [0:9] do
      let x := ((a : Int) - 4, (b : Int) - 4)
      if normSq x > 16 then continue
      for i in [0:6] do
        for j in [0:12] do
          let p : Word := [(false, (i : Int) - 3), (true, (j : Int) - 6)]
          let target := run false x (wide ++ p)
          if normSq target.site > 16 then continue
          let short := run true x (e ++ p)
          unless target.peak > 625 && short.peak < 625 && same target short do
            throw <| IO.userError s!"mismatch at {x}, {i}, {j}"
          count := count + 1
  unless count > 0 do throw <| IO.userError "empty sample"
  for side in [false, true] do
    let c := if side then 1 else (-1 : Int)
    let n := if side then 6 else (3 : Int)
    for a in [1, 26, 27] do
      let x := (a * c, 0)
      let full := run true x [(side, n)]
      let inv := run true x [(side, -1)]
      let pos := run true x [(side, n - 1)]
      let expected := if a ≤ 26 then 6 else (0 : Int)
      unless full.site == x && phase full == expected && inv.site == pos.site &&
          (phase pos - phase inv) % 12 == expected do
        throw <| IO.userError s!"sign failed at {x}"
  IO.println s!"{count} bounded matches with exterior excursions, 6 sign controls passed"

end ExactReplay

def main : IO Unit := ExactReplay.check
