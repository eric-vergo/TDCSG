# Seven choices per word on the logistic rim

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At width $h=1/10000$ and order seven the same three consecutive positions
on the [two-sided layer](rim-resolution.md) distinguish **8**, **392**
or **1458** trajectories at tolerances $1/2$, $3h/4$ and $h/8$.
The middle count comes from a restriction between adjacent observations.
A single gap removes it.

## Counts for prescribed observation times

Use unit disks at zero and one with positive squared-radius logistic
turns and common order $n>0$. The word $W$ consists of $2n$ left turns
then $2n$ right turns. It advances the two-sided trajectory by two half
steps. The layer $K_h$ requires the scaled coordinates
$x_j=(|z_j|^2-1)/h$ to lie in $[-3,3]$ for every integer $j$.

Take a nonempty finite set $I$ of nonnegative word times, with $m=|I|$
and $c=|\{i\in I:i+1\notin I\}|$ maximal consecutive runs.
Use [Bowen’s strict separation convention, §1](https://doi.org/10.1090/S0002-9947-1971-0274707-X)
on these times. Let $S_I(\varepsilon)$ be the largest size of a finite
subset of $K_h$ for which every distinct pair $x,y$ satisfies
$|W^i x-W^i y|>\varepsilon$ at some $i\in I$.
[Lean proves](../../TDCSG/Smoothing/RimScale.lean) both maxima are attained.

| Width | Tolerance | $S_I(\varepsilon)$ | Theorem |
|---|---|---|---|
| $0<h\le 1/10000$ | $0.73h\le\varepsilon\le0.76h$ | $8^c7^{m-c}$ | `sampled_intermediate` |
| $0<h\le 1/100$ | $134h^2<\varepsilon<h/4$ | $2^c9^m$ | `sampled_fine` |

For $m$ consecutive observations the first row gives $8\cdot7^{m-1}$.
Its exponential growth rate, defined by the limsup of the natural
logarithm divided by $m$, equals $\log 7$ by `strictRate_intermediate`.
The order $n$ is arbitrary. The [topological entropy](rim-trace.md)
on the layer remains $\log 9$.

## What one point reveals

Each [mark](rim-trace.md) records a switch of side, a small stay
(winding one), or a large stay (the other legal winding).
Write $s=\pm1$ for the side at observation $j$. For either incident edge
$k=j-1,j$, the turn bound `turn_level` and the inverse Lipschitz constant
eight put $s x_k$ within $50h/3$ of $0,\log 2,-\log 5$, respectively.
Thus at equal sides a common large-stay flag gives a coordinate
difference at most $0.7$. Opposite flags force a difference at least
$1.6$. The latter exceeds the maximum $2.1\cdot0.76$ compatible with
distance at most $0.76h$, by factoring the difference of the squared
radii. The two radii at $j$ are $|z_j|$ and $|1-z_j|=|z_{j-1}|$.
Opposite sides already have distance greater than $7/5$.

For the converse take points $a,b$ on the same side with both flags
equal. Put $r=\Re(a-b)$, $v=\Im(a-b)$ and $D=|a|^2-|b|^2$.
The two squared-radius differences are $D$ and $D-2r$, so

$$
|r|+|D-r|=\max(|D|,|D-2r|)\le0.7h.
$$

Localization within $12h$ of the unit-circle intersection gives
$|\Re(a+b)-1|\le0.03$ and $|\Im(a+b)|\ge1.4$. Expanding $D$ yields

$$
1.4|v|\le |D-r|+0.03|r|.
$$

It follows that $|a-b|\le |r|+|v|\le0.73h$.
This direct estimate proves
[`dist_le_iff_largeStay`](../../TDCSG/Smoothing/RimScaleGeometry.lean)
without a limit in width. The [test](../../scripts/smoothing/RimScale.lean)
`merged_pair` realizes an incoming switch and a small stay at distance
between $h/4$ and $3h/4$.

## Counting and filling gaps

The [symbolic proof](../../TDCSG/Smoothing/RimScaleCodes.lean)
`sampled_codes` records the first side and the two outermost readings.
For each adjacent pair in the ordered list of times it adds the earlier
outgoing reading, the later incoming reading and the change of side.
These data recover all the observations. At consecutive times the
two flags allow four pairs if the side agrees and three if it changes.
Two large stays cannot change side. A gap leaves an unused edge that
can switch to produce either parity, giving eight choices. At fine
precision the two ternary marks admit nine pairs. They fix parity at
consecutive times and allow both parities across a gap.

The proof extends a path at its last observation, preserving the
earlier marks and sides. It realizes each allowed link by filling
the intervening edges and then prescribing the final outgoing mark.
The two-sided conjugacy realizes the resulting records on $K_h$.
One point per record attains the maximum because record equality is
equivalent to distance at most $\varepsilon$ at every retained time.

Deleting an endpoint from three consecutive observations leaves 56
intermediate and 162 fine records. Deleting the middle leaves 64 and
324. For $g$ consecutive omitted observations the $2g$ missing marks
can be filled in $(9^g+1)/2$ ways for equal sides at the two ends
of the missing block and $(9^g-1)/2$ for opposite sides. These are
the sides immediately adjoining the missing edges, after accounting
for the retained marks. `card_gapWords` fixes **all** exterior marks,
counts blocks by switch parity and supplies two-sided orbit witnesses.

## Scope and checks

The positions of omissions are known. For centers on $K_h$, each closed
ball in the maximum distance over the sampled times is a single record
class at intermediate tolerance. Thus the least number covering $K_h$
equals the count above. For $0.73h<\varepsilon\le0.76h$, the lower
endpoint bound gives the same partition by open balls. These are
[written consequences](referee-report-arc-rim.md) of the distance test.
Ambient centers, unknown deletion locations and the sharp endpoints
of the intermediate interval need separate arguments. For dimension,
the next test is the decay of physical diameter as a known block of
marks grows on both sides of a fixed point in time.

Run `lake build TDCSG.Smoothing` and
`lake env lean -DwarningAsError=true scripts/smoothing/RimScale.lean`.
The [public checks](../../scripts/smoothing/RimScale.lean) include two separated
runs, the unequal five and four fillings, the numerical counts and
the width-scaled rate. The fourteen axiom checks use only
`propext`, `Classical.choice` and `Quot.sound`.
