# Strict returns at the closed minimum

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean result.** In a closed mechanical track at most two selected
words can require a rim test. If two do, they are consecutive.
Starting instead at phase $x=a$ gives an infinite strict orbit at
the same radius with the same two spellings. At an attained minimum
every tail of that strict track still needs the full radius as a
uniform bound.

Use the [placement conventions](critical-sturmian-placement.md),
irrational $0<a<1$ and nonzero orders. The track has infinite endpoint
range, which implies $r>0$. A rim test means that a letter uses its
own disk at distance $r$. The assertion counts word indices. It places
no bound on the number of such letters within a word.

## Where contacts can occur

[SturmianStrict](../../TDCSG/CriticalRadius/SturmianStrict.lean)
uses the lower mechanical coding reviewed by
[Akiyama, §1](https://arxiv.org/pdf/2103.13619). At time $i$ the phase
is $t_i=\{x+ia\}$ and the return point is $c+t_i h$, with $h\ne0$.
Closedness forces validity on $[0,1-a]$ for the first word and
$[1-a,1]$ for the second. Every prefix is an isometry. For each
letter the two endpoints therefore give distinct points of its closed
disk. Strict convexity puts the open segment inside the open disk
([cost_lt_of_openSegment](../../TDCSG/Suspension/ItineraryValidity.lean)).

The selected branch includes only its left endpoint. A rim test thus
requires $t_i=0$ or $t_i=1-a$. In the second case $t_{i+1}=0$.
Irrationality permits only one visit to zero. At $x=a$ all phases
are positive-index multiples of $a$ modulo one and none is zero.
See `Tracks.contact_phase`, `contacts` and `strict_at_slope`.

Each finite prefix of the rephased track works at some smaller radius.
Thus `Tracks.rephase_strict` gives an infinite
[strictOrbit](../../TDCSG/CriticalRadius/StrictOrbit.lean).
For mixed orders [SturmianStrictMixed](../../TDCSG/CriticalRadius/SturmianStrictMixed.lean)
transfers the tests by expansion, including the test of a zero power.
It then replays the original signed powers using the corresponding
disk generators. The infinite orbit in `MixedTracks.rephase_strict`
is the [openOrbit](../../TDCSG/CriticalRadius/OrbitDimensionRay.lean)
of those original orders.

## Why no common margin survives

If every word from index $N$ onwards works at $s$, the phase
$x+Na$ forces the same four endpoint tests at $s$. They replay
the entire trajectory at $s$, including the omitted prefix.
Thus at a minimum the supremum on every tail is $r$, even when
each individual cost is strictly smaller. See `Tracks.tail_isLUB`
and both versions of `of_tail_bound` and `no_clearance`.
This conclusion concerns replay of the prescribed trajectory.
It leaves the first infinite-orbit radius open in general.

**Next test, unproved.** To test sharpness of the two-contact bound,
spell $-h$ by the second word followed by the inverse of the first.
Repeat this translation many times and undo it. Insert the same loop
at the end of the second word and at the start of the first.
At phase $1-a$ those loops start at the same point on consecutive
returns. Test whether their common cost dominates every branch
endpoint cost.

The [checks](../../scripts/SturmianStrict.lean) combine strictness,
infinite range and absence of a uniform margin at attained minima
for the golden slope at orders $(5,5)$ and $(3,5)$.
[Independent review of placement and strictness](referee-report-sturmian-placement.md)

```sh
lake build TDCSG.CriticalRadius.SturmianStrictMixed
lake env lean scripts/SturmianStrict.lean
```
