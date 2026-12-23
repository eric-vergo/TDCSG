/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.PulseCutoff

open TDCSG.Walls.PulseCutoff

/-!
# Radius-two cutoff checks

Run with `lake env lean --run scripts/walls/PulseCutoff.lean --check` to pin the scan
and switch totals.
-/

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def triangle (q : Nat) : Nat := q * q / 4

private def shiftCost (p m : Nat) : Nat :=
  min (m / 3) (min (p % m) (m - p % m))

private def shiftSuffices (n m t L : Nat) : Bool := Id.run do
  let b := L / m
  for j in [1:m / 3 + 1] do
    let p := j * n
    if 2 * t < (L - p) / m * shiftCost p m then return true
    let pairs := b / (2 * j) * j + (b % (2 * j) - j)
    if 2 * t < 2 * pairs * shiftCost (j * m) n then return true
  return false

private def shiftTail (n m T : Nat) : Bool := Id.run do
  let L := 8 * T + 7
  for j in [1:m / 3 + 1] do
    let p := j * n
    let d := shiftCost p m
    if m ≤ 4 * d && 2 * T * m < d * (L + 1 - (p + m)) then return true
  return false

private def cycle (n m u v a P : Nat) : Array Nat := Id.run do
  let mut p := #[]
  for i in [:P] do
    if (i % n < u) != ((i + a) % m < v) then p := p.push i
  return p

private def maxGap (p : Array Nat) (P t : Nat) : Nat := Id.run do
  let d := p.size
  let base := (2 * t + 1) / d * P
  let r := (2 * t + 1) % d
  let mut best := 0
  for i in [:d] do
    let j := i + r
    let last := if j < d then p[j]! else P + p[j - d]!
    best := max best (last - p[i]!)
  return base + best

-- One digit per mismatch. The top bit of each digit detects a gap over the budget.
private structure Packed where
  d : Nat
  period : Nat
  w : Nat
  radix : Nat
  ones : Nat
  mask : Nat
  guardBits : Nat
  first : Nat
  both : Nat

private def pack (p : Array Nat) (P : Nat) : Packed := Id.run do
  let w := (4 * P).log2 + 1
  let B := 1 <<< w
  let mask := (1 <<< (w * p.size)) - 1
  let ones := mask / (B - 1)
  let guardBits := B / 2 * ones
  let mut first := 0
  for i in [:p.size] do
    first := first + (p[i]! <<< (w * i))
  let both := first + ((first + P * ones) <<< (w * p.size))
  return ⟨p.size, P, w, B, ones, mask, guardBits, first, both⟩

private def Packed.test (row : Packed) (t L : Nat) : Bool := Id.run do
  let base := (2 * t + 1) / row.d * row.period
  if L < base then return false
  if base + row.period ≤ L then return true
  let r := (2 * t + 1) % row.d
  let diff := ((row.both >>> (row.w * r)) &&& row.mask) - row.first
  return ((diff + (row.radix / 2 - 1 - (L - base)) * row.ones) &&& row.guardBits) == 0

private def pairSweep (n m : Nat) : IO (Nat × Nat × Nat) := do
  let K := max m 8
  let T := K * K / 8 + 1
  let tail := shiftTail n m T
  -- Bound a whole range of budgets sharing a full-block count, then test any residuals.
  if 39 ≤ m then
    require tail s!"no tail at {n} {m}"
    for k in [2:m + 2] do
      let t := min (triangle (k + 1) - 1) (((k + 1) * m - 8) / 8)
      if !shiftSuffices n m t (k * m) then
        for r in [1:t + 1] do
          let L := proposed K r
          if L / m == k then
            require (shiftSuffices n m r L) s!"slab at {n} {m} {r}"
    return (0, 0, 0)
  let mut need := #[]
  for t in [:T] do
    if n + 1 = m || (0 < t && !shiftSuffices n m t (proposed K t)) then need := need.push t
  if need.isEmpty && tail then return (0, 0, 0)
  let P := n.lcm m
  let mut count := 0
  let mut checks := 0
  let mut attained := Array.replicate T false
  for u in [n / 3:(n + 1) / 2 + 1] do
    for v in [m / 3:(m + 1) / 2 + 1] do
      for a in [:n.gcd m] do
        let p := cycle n m u v a P
        let d := p.size
        count := count + 1
        require (d > 0 && P ≤ 4 * d) s!"density at {n} {m} {u} {v} {a}"
        let row := pack p P
        let test := row.test
        let control := (u + v + a) % d
        let exactL := maxGap p P control
        require (test control exactL && !test control (exactL - 1)) s!"packing at {n} {m}"
        for t in need do
          let L := proposed K t
          let seek := n + 1 = m && 8 ≤ m && 8 * t + 7 < L && !attained[t]!
          checks := checks + 1
          require (test t L) s!"upper at {n} {m} {u} {v} {a} {t}"
          if seek && !test t (L - 1) then attained := attained.set! t true
        -- Each step of d in t adds two full cycles to the gap and 8d to the bound.
        unless tail do
          for t in [T:T + d] do
            checks := checks + 1
            require (test t (8 * t + 7)) s!"tail at {n} {m} {u} {v} {a} {t}"
  if n + 1 = m && 8 ≤ m then
    for t in [:T] do
      if 8 * t + 7 < adjacent K t then
        require attained[t]! s!"lower at {m} {t}"
  return (need.size, count, checks)

def main (args : List String) : IO Unit := do
  require (args == [] || args == ["--check"]) "expected --check"
  let mut total := 0
  let mut cycles := 0
  let mut checks := 0
  let mut last := 0
  for m in [4:96] do
    for t in [1:m * m / 8 + 1] do
      let k := proposed m t / m
      if 39 ≤ m then
        require (2 ≤ k && k ≤ m + 1 && t < triangle (k + 1)) s!"slab coverage at {m} {t}"
    for n in [3:m] do
      if n + 1 = m && 39 ≤ m then continue
      let (rows, reps, tests) ← pairSweep n m
      if 0 < reps then last := m
      total := total + rows
      cycles := cycles + reps
      checks := checks + tests
  IO.println s!"{total} rows, {cycles} cycles through {last}, {checks} exact gap scans"
  let mut triple := #[]
  for K in [8:96] do
    let mut prev := true
    let mut stops := #[]
    for t in [1:K * K / 8 + 2] do
      let win := 8 * t + 7 ≤ adjacent K t
      if win != prev then stops := stops.push (t - 1)
      prev := win
    let three := K == 26 || K == 30 || (K ≥ 34 && K % 2 == 0)
    require (!prev && stops.size == (if three then 3 else 1)) s!"switches at {K}: {stops}"
    if three && K < 39 then triple := triple.push (K, stops)
  IO.println s!"Three switches below 39 at {triple}."
  if args == ["--check"] then
    require ((total, cycles, last, checks) == (2759, 3037, 38, 490463)) "unexpected scan totals"
    require (triple == #[(26, #[40, 41, 42]), (30, #[54, 55, 56]), (34, #[69, 71, 72]),
      (36, #[78, 80, 81]), (38, #[87, 89, 90])]) "unexpected switch locations"
