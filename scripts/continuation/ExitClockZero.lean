/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

/-!
# The eight-bin reciprocal law

Run `lake env lean --run scripts/continuation/ExitClockZero.lean --check` at the project root.
Check the integer enclosures for the three finite sums in
`notes/proofs/holonomy-exit-zero.md`. The error bounds for truncation and rounding,
and the argument counting zeros, are written proofs.
-/

namespace ExitClockZero

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def scale : Nat := 10 ^ 40
def betaLo : Nat := 66817863791929891999775768 * 10 ^ 14

/-- Enclose (2 − √(2 − √2)) / √(2 + √2) using integer square roots. -/
def checkBeta : IO Unit := do
  let d := scale
  let a := (2 * d ^ 2).sqrt
  let lo := ((2 * d - a - 1) * d).sqrt
  let hi := ((2 * d - a) * d).sqrt + 1
  let denLo := ((2 * d + a) * d).sqrt
  let denHi := ((2 * d + a + 1) * d).sqrt + 1
  check (betaLo * denHi ≤ (2 * d - hi) * d &&
    (2 * d - lo) * d ≤ (betaLo + 10 ^ 14) * denLo) "beta bracket"

/-- Forty terms of twice the inverse hyperbolic tangent of u/v, floored separately. -/
def logPart (u v : Nat) : Nat := Id.run do
  let mut total := 0
  for k in [:40] do
    let p := 2 * k + 1
    total := total + 2 * scale * u ^ p / (p * v ^ p)
  return total

def logTwo := logPart 1 3

def logScaled (n : Nat) : Int :=
  let m := n.log2
  Int.ofNat (m * logTwo + logPart (n - 2 ^ m) (n + 2 ^ m))

abbrev Pair := Int × Int

/-- Floor the components of a complex product divided by a positive denominator. -/
def mulDiv (z w : Pair) (d : Int) : Pair :=
  ((z.1 * w.1 - z.2 * w.2) / d, (z.1 * w.2 + z.2 * w.1) / d)

/-- Approximate n⁻ˢ at s = (x + 37026049 i) / 10⁶. Both output components
and the input logarithm use the common denominator 10⁴⁰. -/
def power (logN x : Int) : Pair := Id.run do
  let q := (-x * logN / 512000000, -37026049 * logN / 512000000)
  let mut term : Pair := (scale, 0)
  let mut sum := term
  for j in [1:36] do
    term := mulDiv term q (Int.ofNat (j * scale))
    sum := (sum.1 + term.1, sum.2 + term.2)
  for _ in [:9] do sum := mulDiv sum sum scale
  return sum

/-- The numerator of the weight of block r in sixteen steps of Euler summation.
Compute the binomial coefficients of row k from left to right. -/
def weights : Array Nat := Id.run do
  let mut w := Array.replicate 16 0
  for k in [:16] do
    let mut choose := 1
    for r in [:k+1] do
      w := w.modify r (· + choose * 2 ^ (15 - k))
      choose := choose * (k - r) / (r + 1)
  return w

/-- Return the componentwise floors in units of 10⁻¹². All terms have
the same denominator 2¹⁶ times the square of the fixed-point scale. -/
def evaluate (x : Int) : Pair := Id.run do
  let d : Int := scale
  let b : Int := betaLo
  let table := #[d, b, b, d, -d, -b, -b, -d]
  let mut re := 0
  let mut im := 0
  for i in [:576] do
    let n := 2 * i + 1
    let weight := if n < 1025 then 2 ^ 16 else weights[(n - 1025) / 8]!
    let coeff := table[i % 8]! * Int.ofNat weight
    let z := power (logScaled n) x
    re := re + coeff * z.1
    im := im + coeff * z.2
  let denom := 2 ^ 16 * d ^ 2
  return (re * 10 ^ 12 / denom, im * 10 ^ 12 / denom)

end ExitClockZero

open ExitClockZero

def main (args : List String) : IO Unit := do
  check (args == [] || args == ["--check"]) "usage: ExitClockZero.lean [--check]"
  checkBeta
  check (weights.all fun w ↦ 0 < w && w ≤ 2 ^ 16) "Euler weights"
  for (x, expected) in [(829205, (-134180, -689509)), (829215, (15238870, -1577836)),
      (829195, (-15507368, 198841))] do
    let box := evaluate x
    check (box == expected) s!"wrong enclosure at {x}: {box}"
    IO.println s!"x = {x}, finite-sum floors in units of 10⁻¹²: {box}"
  IO.println "The beta bracket, sixteen Euler weights and three finite sums passed."
