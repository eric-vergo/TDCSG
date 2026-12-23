# Referee report on golden contacts and character levels

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [two-contact proof](critical-sturmian-two-rims.md), the arithmetic
and hinge tests in the [synthesis](opening-synthesis.md) and the
[real reading guide](../holonomy.md#one-real-reading-identifies-a-row-up-to-conjugation)
agree with the Lean statements. **The pair may depend on the bound.**
Once chosen, the same two words work at their least placement radius
for every phase. The two contacts concern a particular phase.

## What forces the two contacts

In [Seam.two_rims](../../TDCSG/CriticalRadius/SturmianTwoRims.lean)
the slope $a$ is irrational in $(0,1)$, $h\ne0$, and the two given
words act globally by $ah$ and $(a-1)h$. The backward step takes
$c+h$ to $c$ using two old endpoint tests. Convexity then bounds
every added path by the larger of the old cost and the outward cost
from $c$. If the outward cost were slack at the minimum, the old
convex cost would have a local minimum above its value at zero.
At phase $1-a$ the same excursion from $c$ occurs in words zero
and one. These are exactly the two rim-using words. Several letter
tests within either word may be equalities.

The [mixed proof](../../TDCSG/CriticalRadius/SturmianTwoRimsMixed.lean)
assumes nonzero orders and given translation spellings. It preserves
both literal signed totals of each word. Signed lists execute rightmost
first, and even a zero power retains a disk test. I checked at orders
$(2,5)$ that rephasing to $a=1/\varphi$ gives strict activity for the
same pair at the minimum, with an infinite open orbit. No smaller
radius works uniformly on any tail.

## Two additional Lean tests

I wrote [PlacementSeed](../../scripts/critical-radius/PlacementSeed.lean) to check two
possible stronger interpretations.

1. **The same seed can already have an infinite orbit.** In `same_seed`
   choose the fivefold minimum $R$ above the given bound, the old
   cost at zero and $T=\operatorname{superRadius}(5,5)$. The excursion
   must be nonempty. The first letter of the original true word tests
   the same closed disk at $c$ on the excursion and at $c+h$ in the
   old endpoint cost. Its centre $d$ therefore satisfies
   $|z_0-d|<R$ by strict convexity, since $z_0=c+(1-a)h$.
   At $s=\max(T,|z_0-d|)<R$ the [union theorem](../../TDCSG/Supercritical/Thresholds.lean)
   gives an infinite orbit of $z_0$. No placement of the chosen pair
   realizes the record there.
2. **Affine equality can hide turns.** In `nonzero_turns` at orders
   $(2,5)$, put a full left turn first in each zero-total word.
   Both left totals become $+2$ and survive the construction at an
   arbitrarily high minimum. Erasing this repeated affine prefix
   changes the prescribed totals. A search for shortest spellings
   with fixed totals should compare both affine maps and totals before
   removing loops. Whether shortest spellings force two contacts is open.

## What the reading decides

At a common rational weight in $(0,1)$, [FullTrace](../../TDCSG/Continuation/FullTrace.lean)
recovers the whole row up to global conjugation. Its zeros at primes
give exactly the prime support. Principal rows witness every ambiguity
needed for [level_invariant_iff](../../TDCSG/Continuation/OpeningSynthesis.lean),
which quantifies over all characters at positive levels. Levels 5 and
25 give identical principal readings and field degrees 4 and 20.
The half-weight precision bound uses the degree of the difference
of real readings.

For orders greater than one the golden criterion reads a zero at five
at the externally chosen lcm level. Fresh checks gave a positive case
$(2,5)$ and a negative case $(2,3)$. At weight $3/4$ the principal row
at level 100 also explains the level 10 reading. Using the gcd for
$(2,5)$ would fail since its level-one row is nonzero at five.
For a given strict hinge register a zero at two at the lcm level
allows odd permutations. A **nonzero** entry at two at the gcd level
allows odd relative masks. I checked arbitrary site permutations and
a singleton mask on the actual six-site register at $(4,3)$.

## Replay

The three reviewed modules passed direct source checks. I also tested
their public imports and the `TDCSG.Continuation` export. All 15 public
theorems and both additional tests used only `propext`,
`Classical.choice` and `Quot.sound`. The [synthesis replay](opening-synthesis.md#replay)
lists the other dependencies for its cross-topic script.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.CriticalRadius.SturmianTwoRims TDCSG.CriticalRadius.SturmianTwoRimsMixed \
  TDCSG.Continuation.OpeningSynthesis TDCSG.Supercritical.Thresholds
lake env lean TDCSG/CriticalRadius/SturmianTwoRims.lean
lake env lean TDCSG/CriticalRadius/SturmianTwoRimsMixed.lean
lake env lean TDCSG/Continuation/OpeningSynthesis.lean
lake env lean scripts/critical-radius/SturmianTwoRims.lean
lake env lean scripts/continuation/OpeningSynthesis.lean
lake env lean scripts/critical-radius/PlacementSeed.lean
```
