/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Init

/-!
# Exhaustive finite pulse observations

Run with `lake env lean --run scripts/walls/PulseDuration.lean`. Pack the initial bit at the
low end. The worst pair is the one whose (2t+1)st mismatch occurs last.
-/

namespace PulseDuration

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

/-- Pack all phases of every allowed interval. -/
private def rows (m L : Nat) (wide : Bool) : Array Nat := Id.run do
  let mut out := #[]
  for w in [1:m] do
    if wide && (w < m / 3 || w > (m+1) / 2) then continue
    for a in [:m] do
      let mut row := 0
      for i in [:L] do
        if (i+a) % m < w then row := row ||| (1 <<< i)
      out := out.push row
  return out

private def sweep (wide : Bool) : IO Unit := do
  let mut prev := #[]
  let mut best := Array.replicate 5 0
  for m in [3:15] do
    let next := rows m (9*14) wide
    for x in prev do
      for y in next do
        let mut diff := x ^^^ y
        for t in [:5] do
          if diff == 0 then throw (IO.userError "increase packing length")
          let rest := diff &&& (diff - 1)
          let length := (diff ^^^ rest).log2 + 1
          best := best.modify t (max length)
          diff := rest &&& (rest - 1)
    prev := prev ++ next
    if m < 6 then continue
    IO.println s!"{m} {best}"
    if !wide then
      for t in [:5] do
        let pred := if t == 0 then 2*m-2 else (2*t+1)*(2*(m/2))
        require (best[t]! == pred) s!"abstract duration at {m}, {t}"
    if wide && m == 6 then require (best.extract 0 3 == #[9, 15, 19]) "radius two"

/-- Delete the final zero in each long cycle. The received ticks now have the short period. -/
private def timing : IO Unit := do
  for m in [6:50] do
    let w := m / 3
    for i in [:10*(m-1)] do
      let actual := i + i / (m-1)
      require ((actual % m < w) == (i % (m-1) < w)) s!"timing at {m}, {i}"
  IO.println "deletion aliases checked for periods 6 through 49"

end PulseDuration

def main : IO Unit := do
  IO.println "K, critical lengths for t = 0,1,2,3,4 (unrestricted)"
  PulseDuration.sweep false
  IO.println "radius two"
  PulseDuration.sweep true
  PulseDuration.timing
