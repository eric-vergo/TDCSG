/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Init

/-!
# Exact cycle search at the radius-two crossover

Run with `lake env lean --run scripts/walls/EdgeCrossover.lean`. A common shift gives
one representative for each relative phase modulo the gcd of the two periods.
The search records the tick containing the first unaffordable disagreement.
-/

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def pulse (n w a i : Nat) : Bool := (i + a) % n < w

private def triangle (q : Nat) : Nat := q * q / 4

private def predicted (K t : Nat) : Nat :=
  let H := 2 * t
  let j := (2 * H).sqrt
  let q := if 2 * triangle (j + 1) ≤ H then j + 1 else j
  let n := K - 1
  let B := triangle q + triangle (q + 1)
  let adj :=
    if H < B then
      q * n + (2 * n + 2) / 3 + (H - 2 * triangle q) -
        (if q % 2 = 1 && K % 3 = 0 then 1 else 0)
    else (q + 1) * n + (H - B)
  max (8 * t + 7) (adj + 1)

private def mismatchCycle (n m u v b P : Nat) : Array Nat := Id.run do
  let mut positions := #[]
  for i in [:P] do
    if pulse n u 0 i != pulse m v b i then
      positions := positions.push i
  return positions

private def cycleCount (n m u v b g : Nat) : Nat := Id.run do
  let mut count := 0
  for i in [:g] do
    let x := (u + g - 1 - i) / g
    let y := (v + g - 1 - (i + b) % g) / g
    count := count + x * (m / g - y) + (n / g - x) * y
  return count

private def upperBound (P s H : Nat) : Nat :=
  let r := (H + 1) % s
  (H + 1) / s * P + if r = 0 then 0 else P - s + r

private def identifyingLength (P H : Nat) (positions : Array Nat) (incumbent : Nat) : Nat :=
  let s := positions.size
  let cycles := (H + 1) / s
  let r := (H + 1) % s
  let base := cycles * P
  if r = 0 then max incumbent base
  else if upperBound P s H ≤ incumbent then incumbent
  else Id.run do
    let mut best := incumbent
    for i in [:s] do
      let j := i + r
      let last := if j < s then positions[j]! else P + positions[j - s]!
      best := max best (base + last - positions[i]!)
    return best

private def sweep (K : Nat) (budgets : Array Nat) : IO Nat := do
  let mut best := budgets.map (fun t ↦ 8 * t + 7)
  let mut representatives := 0
  for m in [4:K + 1] do
    for n in [3:m] do
      let g := n.gcd m
      let P := n.lcm m
      for u in [n / 3:(n + 1) / 2 + 1] do
        for v in [m / 3:(m + 1) / 2 + 1] do
          for b in [:g] do
            representatives := representatives + 1
            let s := cycleCount n m u v b g
            require (s > 0) s!"equal words at periods {n}, {m}"
            if (Array.range budgets.size).any (fun i ↦ best[i]! < upperBound P s (2 * budgets[i]!)) then
              let positions := mismatchCycle n m u v b P
              require (positions.size == s) s!"incorrect cycle count at periods {n}, {m}"
              for i in [:budgets.size] do
                best := best.modify i (identifyingLength P (2 * budgets[i]!) positions)
  for i in [:budgets.size] do
    let t := budgets[i]!
    let expected := predicted K t
    require (best[i]! == expected)
      s!"K={K}, t={t}: exact {best[i]!}, proposed {expected}"
  IO.println s!"K={K}: {budgets.size} budgets, {representatives} phase representatives"
  (← IO.getStdout).flush
  return representatives

def main : IO Unit := do
  require (identifyingLength 8 6 (mismatchCycle 4 8 2 2 0 8) 0 == 31)
    "the four/eight transition"
  require ((pulse 7 2 5 1 == pulse 9 3 4 1) &&
      (pulse 7 2 5 2 != pulse 9 3 4 2) &&
      (pulse 7 2 5 3 != pulse 9 3 4 3) &&
      (pulse 7 2 5 4 == pulse 9 3 4 4)) "a full short run is skipped"
  let mut total := 0
  for K in [8:25] do
    total := total + (← sweep K (Array.range (K * K / 16 + 5)))
  for K in #[27, 32, 36, 48, 56, 64] do
    let centre := K * K / 16
    let budgets := #[0, 1] ++ (Array.range 9).map (fun j ↦ centre - 4 + j)
    total := total + (← sweep K budgets)
  IO.println s!"Checked {total} cycle representatives across the cutoffs."
