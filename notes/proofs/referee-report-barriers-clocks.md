# Referee report on finite barriers and drift clocks

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [finite barrier results](walls-finite-cut.md), [deletion thresholds](smoothing-drift-two.md)
and [fivefold plate](separation-plates.md#one-turn-at-the-fivefold-necklace)
agree with the checked definitions. Two useful controls are a rational
seed where a motion costs more than its endpoint and two drift classes
that can produce the same pair of received words.

## What a barrier certifies

In [FiniteCut](../../TDCSG/Walls/FiniteCut.lean), the four signed turns use
the distance **before** the turn. Strict inequalities determine the least
barrier when one exists. At a positive price, `either_within_iff_forall_lt`
allows the root to change at smaller radii while keeping **one** size bound.
Each finite patch is already present at a smaller radius. Monotonicity
lets one combine the two roots' failure radii by taking their maximum.
At `critical_split` a word attains the fivefold price, but the smaller
radii need unbounded budgets. At `pin_budget` the two endpoints move
together and the pin side needs forty sites even with the choice of root.

The [plate](../figures/physics/fivefold-necklace-exit.svg) renders the two
clockwise steps $q\mapsto x\mapsto z$. `sites_eq` and `exit_coordinates`
identify the eight points and the exit before projection to pixels.
`necklace_price` checks the single left turn and rules out the reverse
barrier. A fresh Lean test gave the same minimum of eight for the uniform
budget over **all smaller positive radii** for this pair. Above the necklace
one site suffices. At order ten `certified_ten_iff` gives ten sites for
$U_{10}<r<2$ and one from two onwards. At $U_{10}$, `word_ten` and
`order_le_of_certified` give attainment and a lower bound of ten.
A finite upper bound there remains open.

`exact_five_iff` concerns all pairs with finite endpoint price. I checked
the equivalent statement with just the seed threshold, requiring zero in
the strict orbit closure for every $s>T(x)$. This leaves universal
exactness open. In `exact_iff_rational`, the condition that $n(z+1)/2$
is not integral over $\mathbb Z$ ensures that matching the endpoint
matches the whole affine motion. A fresh Lean counterexample to dropping
this hypothesis in `endpoint_eq_radius` uses $n=10$, $z=0$ and $ABABA$.
The primitive tenth root satisfies $u^4-u^3+u^2-u+1=0$, so the word acts
by negation. Its endpoint costs zero. Any spelling of negation is
nonempty and pays at least one for its first turn.

## Which deletion experiments agree?

[The two clocks](../../TDCSG/Smoothing/DriftTwoBasic.lean) have separate
phase and deletion choices. `SameAfter` compares complete sets by clock.
In a fresh Lean test, drifts $0$ and $1/50$ share a 38-bit record on each
clock, yet their sets differ. Take the first 38 bits of the zero-phase
undrifted clock. Thus recovery of the class from the sets gives no
decoder for a single pair of words.

At forty ticks, padding a scattered subword to survivor length makes
all nine probes available through nineteen losses. `after_iff` transfers
the rational signatures to the full real interval. At twenty losses
$(0110)^{10}$ supplies every short-clock word of length twenty for
$-1/10$ and $-88/975$, and the long-clock intact sets coincide.
I checked `Merger r 40 ↔ 20 ≤ r ∧ r ≤ 40` for unrestricted natural $r$.
At 42 ticks the gaps from 1 to 3 and 4 to 6 force the two losses,
so the extreme marked bits read original ticks 0 and 41. Using
`marked_42_iff` and `SameAfter.shorten`, I checked that $88/1025$
and $9/100$ stay distinguished at **every** longer length with two losses.

## Independent census and replay

I swept 81 exact rates at length 64, including every edge coincidence,
the drift endpoints and the intervening midpoints. For a gap $i\le63$,
the possible integers $k$ in the [edge equation](smoothing-drift-two.md)
are $\lfloor i/p\rfloor$ and its successor since $i/(80p)+9/25<1$.
Within each open interval the circular order stays fixed. I inserted
all rising bits before clearing any falling bits at ties, then deleted
bits and projected the resulting sets to shorter prefixes. Prefix
projection is valid by `observedAfter_iff_prefix`.

| Ticks | Intact classes | One deletion | Two deletions |
| ---: | ---: | ---: | ---: |
| 5 | 3 | 2 | 1 |
| 6 | 3 | 3 | 1 |
| 7 | 3 | 3 | 2 |
| 40 and 41 | 13 | 13 | 13 |
| 42 | 14 | 14 | 14 |
| 64 | 41 | 41 | 41 |

All other lengths from 2 through 64 preserved the intact counts.
This exact computation agreed at every length with the supplied sweep
through 42. The census beyond the individual Lean theorems uses the
written coverage argument. A next test is to force two lost indices
at each new edge coincidence and determine when such marks fail.

I re-elaborated the eight `FiniteCut` and four `DriftTwo` modules into
a separate build directory and checked the public imports. All 80
public theorems used only `propext`, `Classical.choice` and `Quot.sound`.
The plate replay matched the SVG bytes. I also validated the XML and
inspected the rendered fivefold figure.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Walls.FiniteCut TDCSG.Smoothing TDCSG.Continuation.ExceptionalReading
lake env lean scripts/walls/FiniteCut.lean
lake env lean scripts/smoothing/DriftTwoChecks.lean
lake env lean --run scripts/smoothing/DriftTwoSweep.lean 42
lake env lean --run scripts/plates/SeparationPlate.lean --check
```
