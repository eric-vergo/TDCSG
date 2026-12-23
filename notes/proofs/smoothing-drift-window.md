# Sharp drift window at three substitutions

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Orders three and six use the actual closed logistic flags at width
$9/25$. Phases for the two orders are chosen independently. For budget
$t$ write $J=8t+6$ and let $D=8t+3$ for negative drift or $D=8t-3$
otherwise. When $(J+1)|d|/8<1/5$ and $D|d|/8<3/25$, the exact minimum
at length $J+1$ is $2t$ for negative drift and $2t+1$ otherwise. The
first sufficient length is $J+2$ for negative drift and $J+1$
otherwise. This includes equality at the earlier bound $J|d|/8=3/25$.
[DriftWindow](../../TDCSG/Smoothing/DriftWindow.lean)

The short phase places the last rising residue just past its edge for
negative drift. The adjusted long phase centers the two relevant
edges at tick $(8t+5)/2$. The long pulse at residues $2,3\bmod 8$
stays exact if the offset at each tick of residue 1 stays below the
rising edge and the offset at each tick of residue 4 stays above the
falling edge. For positive drift it suffices to check tick $8t+1$
against tick 4. For negative drift the extremal ticks are 1 and
$8t+4$. The long edges are $3/25$ apart in phase units. The lower
bound over both phases reuses the forced disagreements on complete
blocks.

## First breakdown at budget three

| Drift | Former first sufficient length | First sufficient length at breakdown |
| --- | ---: | ---: |
| $-8/225$ | 32 | 30 |
| $8/175$ | 31 | 29 |

Register the long phase with fractional offset in $[-1/2,1/2)$. In
the bounded sweep, its registered residues 1 and 2 always hit,
residues 4 through 7 always miss, and residues 0 and 3 depend on the
offset. The short flag has one possible switch. The finite Lean check
runs through the short and long registrations, short switch type and
position, and sign. The fixed long residues alone force at least
seven disagreements, or the two optional extreme ticks are separated
by at least $D$ and either extra hit forces seven disagreements. At
and beyond the new edge bound, both extreme ticks cannot miss because
both edges belong to the closed arc. Rational phase witnesses still
have six disagreements one tick before each new sufficient length.
[DriftWindowSharp](../../TDCSG/Smoothing/DriftWindowSharp.lean)

The old long phase is centered at tick $J/2$. For $t=3$ it already
fails at $-6/175$ by acquiring a disagreement at tick 1 and at
$12/275$ by acquiring one at tick 4. There are seven disagreements
for those phase choices at lengths 31 and 30, respectively. The
independent-phase minimum at those lengths is still six.

The all-phase breakdown proof is formalized at budget three. A test
for arbitrary budgets is to delete an interior block of eight
avoiding the short switch and both long extreme ticks. Its fixed
residues contribute at least two disagreements and deletion reduces
the extreme separation by eight.

## Replay

```sh
LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing.DriftWindowSharp
LEAN_NUM_THREADS=2 lake env lean scripts/smoothing/DriftWindow.lean
```

The public-import checks cover both old equality endpoints, both
fixed-registration failures, and the exact cutoffs at both new
thresholds. The six public result checks use only `propext`,
`Classical.choice` and `Quot.sound`.
