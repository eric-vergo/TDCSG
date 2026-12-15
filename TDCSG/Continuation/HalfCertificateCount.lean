/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Continuation.HalfCertificateSearch

/-!
# Opposite parities with unrestricted twelfth roots

Count ordered assignments at all primes without quotienting by conjugation.
For twelfth roots the trace is an integer plus an integer times √3.
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half

/-- The coefficient of √3 in the trace, shifted by two. The rational coordinate
shifted by two is already given by `digit`. -/
def radical (x : ℕ) : ℕ :=
  if x == 1 || x == 11 then 3 else if x == 5 || x == 7 then 1 else 2

def phasePairs : List Pair :=
  (List.range 13).flatMap fun x ↦ (List.range 13).map fun y ↦ (x, y)

/-- Carries are shifted by four. The radical forward carry has magnitude below
two. When nonzero, the bound on both embeddings reduces to a rational carry of
magnitude at most two, since `1 < √3 < 2`. -/
def count (n f g r s : ℕ) (h : List Pair) : List ℕ → ℕ
  | [] => 1
  | p :: ps =>
    let c := if n == p then phasePairs else choices false false p n h
    c.foldl (fun total xy ↦
      let a := digit xy.1
      let b := digit xy.2
      let u := radical xy.1
      let v := radical xy.2
      let i := 2 * f + a - (4 + b)
      let j := 2 * g + u - (4 + v)
      let k := r + a + b
      let l := s + u + v
      if (n == 2 && xy.1 == 12 && xy.2 == 12) ||
        i == 0 || 8 ≤ i || j < 3 || 5 < j || (j != 4 && (i == 1 || i == 7)) ||
        k % 2 != 0 || l % 2 != 0 then total
      else total + count (n + 1) i j (k / 2) (l / 2) (xy :: h) ps) 0

/-- Number of assignments through the specified term, for endpoints from 1 to 24. -/
def survivors (n : ℕ) := count 2 4 4 6 4 [] ((schedule true).take (n - 1))

/-- Experimental replay of the full twelfth-root enumeration. -/
def replay : ℕ × ℕ := (survivors 23, survivors 24)

end TDCSG.Continuation.RealThermal.Half
