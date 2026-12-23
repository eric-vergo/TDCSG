# Real reading gaps and one lost tick

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [precision bounds](holonomy-reading-precision.md) and the
[clock comparison](transport-synthesis.md#what-one-lost-tick-costs)
pass independent review. Two distinctions matter for using them.

## A reference can miss a closer pair

At level cap four, the smallest gap from level one is $1/7$.
The nonprincipal rows of periods three and four have respective blocks
$(1,-1,0)$ and $(1,0,-1,0)$. Summing from index one gives $2/7$ and
$2/5$. Their gap is **$4/35<1/7$**. The
[control](../../scripts/continuation/ReadingPrecisionControl.lean) proves
`reference_min` and `closer_pair`. This gives an upper bound on the
minimum over arbitrary pairs.

[`scaled`](../../TDCSG/Continuation/TwelfthCarry.lean) clears the period
denominator of twice the real reading. The thirteen symbols yield seven
trace digits. In [ReadingPrecision](../../TDCSG/Continuation/ReadingPrecision.lean)
the final zero at levels above one removes the factor two.
Level one contributes the reading one. The first digit bounds
the conjugate after subtraction, so the integer norm in `gap_of_dvd`
gives separation $H^{-2}$ at a common positive denominator $H$.
This uses exact row recovery for twelfth roots and zero.
`noisy_recovery` uses strict error below $1/(2H^2)$ for
$H=\operatorname{lcm}(2^N-1,2^M-1)$ at levels $N,M$.
`capped_recovery` allows equality at $2^{-(4B+1)}$.
Fresh checks excluded a common observation at that allowance for levels
two and three with $B=3$, but confirmed identical principal readings
at three and nine. Recovery identifies indexed values up to global
conjugation. The modulus can remain ambiguous.

`prime_reference_min` allows all characters. At cap 256 its reciprocal
gap is $m=2^{251}-1$. In `prime_chain_min`, a chain ends at $m+1$,
each addition at most doubles the previous value, and $k$ additions
cost $6k-2$ entries. Thus 1,504 is sharp within closed star chains.
The [contraction](../../TDCSG/Physics/DoublingTensor.lean) counts
solutions of $md=0$. I checked three solutions for $m=3$ on
$\mathbb Z/9$ with one replica. Only the integer $m$ transfers.
This gives no character measurement or noise guarantee for the tensor.

## One deletion costs five extra observed bits

[DeletedResonance](../../TDCSG/Smoothing/DeletedResonance.lean) uses
the closed logistic flags at orders three and six with arc width
$9/25$, speed factor $3/4$ and zero drift. Each explanation has
its own phase and deletion position. Each may change $t$ surviving
bits. `lost_iff` requires positive nominal length, since length zero
admits no deletion. Length one is ambiguous. `pulse_bound` covers
widths one or two against two or three, including ties.
The suffix scan checks $t=0,1$. For $t\ge 2$ the two losses can
interrupt at most two of three disjoint eight-bit blocks. Removing a whole
uninterrupted block preserves phase and saves at least two errors.

The first sufficient length is $8t+13$ ticks, or $8t+12$ survivors,
versus $8t+7$ intact readings. For $t=3$ I checked the four/eight
witness with losses 4 and 7 directly. Its distance rises from six
to seven as survivor count rises from 35 to 36. The hard seven/eight
pair with losses 34 and 15 still has distance six at 36 survivors.
Thus nominal length 37 separates the smooth pair while the hard
cutoff-eight experiment still admits a collision.

The transfer script also checks the degree-four contrast at orders
five and twelve for tracking the golden record with infinitely many
distinct endpoints. Its field test is independent of the deletion
argument. At nonzero drift the eight-tick shift changes the phase.
The intact thresholds 30 and 29 at $-8/225$ and $8/175$ concern
three substitutions. A next test is to enumerate both loss positions
at these drifts while retaining the original tick indices.

## Replay

I rechecked the three Lean sources directly and tested fresh examples
through the public imports, including `import TDCSG` alone. Axiom
checks for the reviewed results and script theorems used only
`propext`, `Classical.choice` and `Quot.sound` or a subset.

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG TDCSG.Continuation.ReadingPrecision TDCSG.Smoothing.DeletedResonance
lake env lean scripts/continuation/ReadingPrecision.lean
lake env lean scripts/continuation/ReadingPrecisionControl.lean
lake env lean scripts/critical-radius/SturmianRealizationTransfer.lean
```
