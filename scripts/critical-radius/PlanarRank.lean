/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.PlanarRankCosets
import TDCSG.CriticalRadius.PlanarRankSeven
import TDCSG.CriticalRadius.PlanarRankTrap

/-!
# Planar rank and mixed certificates

Run `lake env lean scripts/critical-radius/PlanarRank.lean` after building the three imports.
The guards below replay exact integer inequalities. The proof linking the
word data and the upper bounds on first radii is in the accompanying note.
-/

open TDCSG TDCSG.Supercritical TDCSG.CriticalRadius.PlanarRank Set

namespace PlanarRankChecks

private def roots (N : ℕ) : Array (ℤ × ℤ) :=
  let half : Array (ℤ × ℤ) :=
    match N with
    | 8 => #[(1000000, 0), (707107, 707107), (0, 1000000), (-707107, 707107)]
    | 10 => #[(1000000, 0), (809017, 587785), (309017, 951057),
        (-309017, 951057), (-809017, 587785)]
    | 12 => #[(1000000, 0), (866025, 500000), (500000, 866025),
        (0, 1000000), (-500000, 866025), (-866025, 500000)]
    | _ => #[]
  half ++ half.map fun (x, y) ↦ (-x, -y)

private def digit (c : Char) : ℕ :=
  if c.isDigit then c.toNat - 48 else if c = 'A' then 10 else if c = 'B' then 11 else 12

private abbrev Stats := ℕ × ℤ × ℤ × ℤ

-- Count checked cell-prefix pairs and keep the least three slacks.
private def replay (m n : ℕ) (R : ℤ) (words : List (String × ℕ)) : Option Stats := do
  let N := m.lcm n
  let k := if N = 12 then 5 else 3
  let e := roots N
  guard (N > 0 && e.size = N && R > 0 && R % 100 = 0)
  let q := R / 20
  let a := R * 52 / 100
  let b := R / 10
  guard ((a + 4 * q)^2 + (b + 4 * q)^2 < R^2)
  let mut covered := 0
  let mut count := 0
  let mut disk := R^2
  let mut box := R
  let mut gain := R * 100
  for (word, mask) in words do
    let ds := word.toList.map digit
    guard (!ds.isEmpty && ds.length % 2 = 0)
    let mut j := 0
    let mut h : ℤ := 0
    let mut order := n
    for u in ds do
      guard (u < N && (N + u - j) % (N / order) = 0)
      j := u
      order := if order = n then m else n
      let (x, y) ← e[(k * j) % N]?
      h := 3 * x - y - h
    guard (j % (N / n) = 0)
    gain := min gain (h - 4 * (ds.length : ℤ))
    covered := covered ||| mask
    for i in [:16] do
      if mask.testBit i then
        let mut x := a + q * (2 * ((i / 4 : ℕ) : ℤ) - 3)
        let mut y := b + q * (2 * ((i % 4 : ℕ) : ℤ) - 3)
        let mut err := q
        for u in ds do
          count := count + 1
          let (s, t) ← e[u]?
          x := 2 * s - x
          y := 2 * t - y
          err := err + 2
          disk := min disk (R^2 - (|x| + err)^2 - (|y| + err)^2)
        box := min box (4 * q - max |x - a| |y - b| - err)
  guard (covered = 65535 && disk > 0 && box > 0 && gain > 0)
  return (count, disk, box, gain)

#guard replay 3 4 4280000
  [("952A158062B740", 0x0011),
   ("37A2B7406A15B36A158062B740", 0x0066),
   ("37A2B74062B740", 0x0888),
   ("952A15806A15B36A48B362B740", 0x7700),
   ("37A25904A259", 0xe000)] ==
  some (366, 140591518700, 16022, 1732002)

#guard replay 3 12 3460000
  [("15621962", 0x0003),
   ("15409540", 0x000c),
   ("1540156215621962", 0x3330),
   ("1540156215409540", 0xccc0)] ==
  some (224, 1527573924012, 124318, 13562143)

#guard replay 4 6 2820000
  [("25904790", 0x0033),
   ("A7308530", 0x00cc),
   ("2590257A25904790", 0x3330),
   ("A7308530A730A752", 0xccc0)] ==
  some (256, 244319603692, 28084, 6464036)

#guard replay 4 8 2820000
  [("134217421542", 0x0003),
   ("132053207320", 0x00cc),
   ("134215421742", 0x0030),
   ("1320732053207320", 0x1100),
   ("132073401542", 0x6600),
   ("1542134217421542", 0xc800)] ==
  some (224, 23322771160, 78684, 11656808)

#guard replay 4 12 2820000
  [("034AB560", 0x0033),
   ("09821760", 0x00cc),
   ("034AB8934AB560", 0x3300),
   ("17823014301452", 0xcc80)] ==
  some (190, 114131001848, 28084, 6464044)

#guard replay 5 10 2350000
  [("1346531980", 0x000e),
   ("1357801320135780", 0x0333),
   ("2453209753245320", 0x0cc4),
   ("1320135320", 0xc800),
   ("9753245780", 0x3300)] ==
  some (276, 13887776184, 20954, 20499418)

#guard replay 6 12 1990000
  [("B9641BA0", 0x0011),
   ("13423542", 0x0006),
   ("0A75209742", 0x0088),
   ("B9641BA0B9643542", 0x0770),
   ("1320136875209742", 0xc800),
   ("13209742", 0x3000)] ==
  some (212, 96164340300, 2818, 2365985)

-- A malformed left-hand step and an uncovered cell each reject the row.
#guard replay 4 8 2820000 [("0012", 0xffff)] == none
#guard replay 3 12 3460000 [("15621962", 0x0003)] == none

example : 107 / 25 < overlapSuperRadius 3 4 := by
  convert trap_three_four using 1
  norm_num

-- Empty color families cannot even cover the initial vertex.
example (r B : ℝ) : ¬ Tubes 7 0 0 r B (residual sevenCoordinates) := by
  rintro ⟨_, _, _, l, _, -, -, -, -, h, -⟩
  exact Nat.not_lt_zero (l 0) (h 0 le_rfl)

example {D : Set ℂ} (hf : D.Finite) (hd : Dense (AddSubgroup.closure D : Set ℂ))
    (hr : D.finrank ℚ ≤ 3) : Uniform (∅ : Set ℂ) D :=
  uniform_of_rank isCompact_empty interior_empty hf hd hr

#print axioms uniform_of_height
#print axioms uniform_cosets
#print axioms uniform_of_rank
#print axioms rank_of_gap
#print axioms rank_of_relabelling
#print axioms span_eq_of_quartic
#print axioms Recurrent.full
#print axioms empty_of_gap
#print axioms limit_of_tubes
#print axioms degree_of_tubes
#print axioms degree_seven
#print axioms trap_three_four

end PlanarRankChecks
