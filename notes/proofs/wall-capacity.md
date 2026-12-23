# When does a surviving component carry unbounded quantum information?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix two closed disks with equal order $n\ge 3$ and common radius $r$.
For an arbitrary forbidden set $D\subseteq\mathbb C$ and anchor $x$,
let $C$ consist of endpoints of signed disk words from $x$ whose every
prefix avoids $D$. The empty prefix counts, so $x\in D$ makes $C$ empty.
Different endpoints can use different words. See
[the path definition](../../TDCSG/Walls/ThinWallBasic.lean).

**Theorem.** The full component $C$ is infinite if and only if it supports
unbounded logical dimension in the [affine register](capacity-synthesis.md)
with exact recovery from any one disclosed bit erasure. In that case, for
every $k\ge2$, dimension $k$ fits at width $m$ exactly when $m\ge2k$.
The minimum uses $8k$ distinct planar sites. The anchor stays fixed
while the grouping of sites and the encoder may depend on $k$.

The declarations are `TDCSG.ThinWall.component_infinite_iff_unlimited`
and `component_fits_iff` in [WallCapacity](../../TDCSG/Walls/WallCapacity.lean).
The forbidden set restricts paths before the register is chosen. The
disclosed erasure acts on the encoded register.

## Counting arrivals on a line

For every real affine line $L$, put $u=|C\setminus L|$. Then
$$
|C|\le 5u+5.
$$
Here the counts may be infinite. To prove the finite bound, discard
the trailing steps that fix the current point in a word reaching
$y\ne x$. The last remaining step rotates a predecessor $z\in C$
to $y$. This is `exists_last_step`.

Fix one of the four signed letters. At most one point of $L$ rotates
back onto $L$. Otherwise the difference of two distinct such points
and its rotated image would be parallel, forcing a real multiplier.
Each multiplier has nonzero imaginary part for $n\ge3$.
The proof of `line_step_subsingleton` applies the two-point calculation
in [ShiftLines](../../TDCSG/CriticalRadius/ShiftLines.lean).
A zero direction, which parametrizes a singleton, is also allowed.

Count the $u$ sites outside $L$ and allow one extra for the anchor.
For each letter there are at most $u$ arrivals from outside $L$ and
at most one from inside. Thus `component_encard_le` gives
$u+1+4(u+1)$. If $C$ is infinite, every line therefore misses
infinitely many sites. The [planar criterion](censored-sweep.md)
gives unbounded capacity and the exact width law. Conversely, the
distinct-site requirement alone forces any set of unbounded capacity
to be infinite.

For a prescribed orbit, `finite_components_iff` identifies the
censors leaving every component finite with those suppressing
unbounded dimension at every anchor. Hence any common restrictions
on $D$, including a length budget, give identical feasible sets.
This statement permits a different finite capacity bound at each anchor.

## Finite deletion and the choice of anchor

**Theorem.** If $C$ is infinite and $F$ is finite, then under the
enlarged censor $D\cup F$ some anchor in $C$ still supports unbounded
dimension. It can be chosen from $x$ and the images of $F$ under
the four signed letters, at most $1+4|F|$ candidates.

Follow an old safe path ending outside $F$. If it visits $F$, restart
immediately after the last visit. The suffix avoids $D\cup F$ and
the new anchor lies in $C$. If it never visits $F$, keep $x$.
These finitely many new components cover $C\setminus F$, so one
is infinite. See `exists_unlimited_after_finite` and the full-orbit
specialization `exists_unlimited_of_finite`.

The [public checks](../../scripts/walls/WallCapacity.lean) exhibit both sides
at order five. In `critical_neighbor`, remove zero from its own
infinite orbit at $r=\operatorname{criticalRadius}(5)$. A single
signed step from zero identifies a surviving anchor for all dimensions.
That step only names the anchor. Safe paths begin there.
In `countable_threshold`, a [countable wall](../../TDCSG/Walls/ThinWall.lean)
can spare any prescribed finite set and suppress unbounded capacity at
every anchor of a prescribed infinite orbit. The finite deletion theorem
forces this wall to be infinite. Closedness is not asserted.
The checks `three_exceptions` and `same_censors` test the numerical
bound and the equality of feasible sets.

The argument requires access to the predecessors in the full component.
It gives no such conclusion for an arbitrary crop. It does not establish
optimality of the coefficient five, a word length bound, or an extension
to a generator of order two.
