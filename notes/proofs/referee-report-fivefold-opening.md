# Referee report on the fivefold opening

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [opening synthesis](opening-synthesis.md) and the [fivefold discussion](../walls.md)
agree with the proofs and finite searches. The sharp radius for the list is
$R=\sqrt{14753-9114\varphi}$. Its value concerns one specified chart and
placement. The first infinite orbit anywhere occurs at the smaller
$\sqrt{3+\varphi}$.

## What the record misses

For $|h|\le 1/1000$, set $t=|v+h|$. In [PinGerm](../../TDCSG/Walls/PinGerm.lean),
`mem_orbit_iff` and `mem_strictOrbit_iff` link $y+h$ to **$\zeta^4h$**.
The latter endpoint is zero only at $h=0$. At $t$, the strict orbit of
$y+h$ has 40 sites and the closed orbit is infinite. The 103-letter
escape uses its unique contact on the seventh turn, inverse left.
The clearance from zero excludes the moving endpoint below $t$.
The [endpoint check](../../scripts/walls/PinGerm.lean) also identifies the
infimum of the costs of words between these endpoints.

I regenerated the [transition table](../../TDCSG/Walls/PinGermBarrier.lean)
from the pin, tracking the accumulated fifth root of unity. At $62/25$
the 160 signed tests comprised 100 active turns, 58 far exterior tests
and two signs of the same blocked left contact. All returns to a listed
site agreed in rotation. The active distances stay at most
$\sqrt{6.1}+0.001$, the far ones at least $2.5001-0.001$, and
$t\ge2.489$. Site separation stays at least $0.1-0.002$. Thus induction
on any finite word preserves the entire history of disk decisions across
the ball. Endpoint equalities within each orbit are exactly equalities of
indices. This is a written deduction from the checked table. Coordinates
vary, and `image_seedThreshold` gives an interval of length $1/500$.

## From the list to shared words

The [tree](../../TDCSG/Walls/TargetTree.lean) proves the closed and
strict criteria for the explicit list. The search regenerated all 312
links in six layers, visiting 16,470 addresses. The 1,694 letters give
a maximum of 12 per link. I also enumerated the four coefficients
directly in $[-24,24]$, filtering by parity, the window and the annulus.
The same 312 targets resulted. To see the bound, append a fifth
coefficient zero. In the inverse Fourier formula subtract its row from
each other row. The constant term cancels, leaving each coefficient
bounded by $4(|q|+|q^\star|)/5<23$ using the
[window bound](walls-golden-transfer.md#the-finite-apparatus).
Exhaustion is an executable and written check.

The [edge search](../../scripts/walls/TargetEdges.lean) gives 543 requests,
one four-corner completion per side using the full window, and individual
lengths 45 to 63 at $R$. The side sign uses $j-k$ modulo five, reversed
for a negative transverse shift. Both unmagnified endpoints reduce to
one modulo two. The induced map $x\mapsto\zeta x+1$ has period five
there, so a successful active word has zero net exponent modulo five.
Hence the five directions require different translations.

In the [mask search](walls-target-edges.md), at equal depth and affine
state every suffix intersects the surviving starts with the same mask.
Keeping only maximal masks is valid. The median minimizes the absolute
coefficient sum over common shifts, and each letter changes one
coefficient by one. I checked by searching backwards from destinations
with states $x\mapsto\zeta^j x+a$, retaining every distinct nonempty
mask until terminal comparison and trying all five coefficient values
as shifts. All 283 maximal masks across the 15 direction and budget
combinations matched, as did their restrictions to starts feasible at
45. A separate optimization on the unreduced rows gave the same
cover and packing totals, respectively 28 and 28, 49 and 47, then
87 and 87 at budgets 45 through 47. On the fixed 187 requests the
last two budgets both gave 28 and 27.

For the direction-three triple, signed reversibility justifies meeting
in the middle. Individual reverse distances are lower bounds on the
remaining piecewise length. The search reproduced 45, 45 and 46 on
active pairs, 183 on the active triple and 52 on the piecewise triple.
These minima are search results at $R$. The physical replay theorems
certify the two upper bounds throughout $R\le r<5/2$.

An extra check enumerated triples whose pairs all share active words
at 46 but which lack a common active word at that budget. Directions
0, 3 and 4 gave 25, 8 and 15 triples respectively. Extending the tuple
search to 200 found paths for 47 of them. The remaining direction-four
triple, at zero-based sorted start indices 52, 71 and 76, is unresolved
by this finite test.

## The obstruction at every length

The [other triple](../../TDCSG/Walls/ActiveTrap.lean) reverses direction
zero. Its 21 ordered physical triples form one right pentagon with four
left pentagons attached. Every joint step leaving the list needs at least
one pre-turn distance of $5/2$ or more. The first destination is missing
from every first coordinate. Consequently `cost_gap` needs just the first
**unrestricted** endpoint, with costs measured along the unrestricted
path. Each pair witness spells the requested translation everywhere.
A fresh downstream consequence locates the large cost precisely.

```lean
import TDCSG.Walls.ActiveTrap

open TDCSG TDCSG.CriticalRadius TDCSG.Continuation
open TDCSG.Walls.PinGerm TDCSG.Walls.ActiveTrap

example (j : Fin 3) : 5 / 2 ≤ wordCost 5 (pairWord j) (site (source j)) := by
  have he : globalWord 5 (pairWord j) (site (source 0)) = site (destination 0) := by
    rw [pairWord_global, site_source, add_sub_cancel_right]
  obtain ⟨i, hi⟩ := cost_gap he
  by_cases h : i = j
  · exact h ▸ hi
  · have h' := ((pairWord_spec le_rfl j).2 i h).1
    linarith [R_bounds.2]
```

The 45, 48 and 51 turns are pair witnesses. On $[R,5/2)$ the common
62-turn word has four, six and six idle turns respectively. The
[selective_idle proof](../../scripts/walls/ActiveTrap.lean) deletes a failed
turn when it fixes all sites. Thus some failed test must coincide with
a genuine move at another site. This excludes an all-active explanation
of the physical solution. Neither optimality of 62 nor attainment of
joint activity at $5/2$ follows. A useful next test is the first radius
where a new joint step actually connects to the destination component.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Walls.PinGerm TDCSG.Walls.TargetTree TDCSG.Walls.ActiveTrap
lake build TDCSG.Continuation.RadiusEndpoint TDCSG.Smoothing.DriftBands
lake env lean scripts/walls/PinGerm.lean
lake env lean --run scripts/walls/TargetTree.lean --check
lake env lean --run scripts/walls/TargetEdges.lean --data
lake env lean --run scripts/walls/ActiveTrap.lean --check
lake env lean --run scripts/plates/OpeningPlate.lean --check
```

I also re-elaborated all eight library files and checked the public
import with fresh examples at the thresholds. All 50 public theorems,
the five downstream examples and the inspected script theorems used at
most `propext`, `Classical.choice` and `Quot.sound`. The opening figure
matched the generated SVG byte for byte.
