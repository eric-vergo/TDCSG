# The capacity threshold for two half turns

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For closed disks of common radius $r$ centered at $-1$ and $1$, take a
half turn in each disk. Some seed carries logical dimension $k\ge2$
with exact recovery after any one disclosed erasure if and only if
$$
r>8k-2.
$$
The sufficient placement uses width $2k$ and $8k$ distinct sites, the
minimum allowed by the [affine register bounds](capacity-synthesis.md).
More generally, $r>4m-2$ suffices for one bank of width $m>0$. The bank
fixes the endpoints before the grouping and initial mask are chosen.
See [GrowthHalf](../../TDCSG/Tensor/GrowthHalf.lean) for `carries_iff`
and `fits_iff`, and [GrowthHalfBank](../../TDCSG/Tensor/GrowthHalfBank.lean)
for `bank`.

## Necessity

For seed $p=x+iy$, every orbit point belongs to the track
$z_t=(-1)^t(p-2t)$ with $t\in\mathbb Z$. The two unrestricted half turns
send each index to its two neighbors, and a turn fixes its input
outside its own disk. The track therefore contains the orbit. For
$y=0$ the track is real, and
[`not_carries_on_line`](../../TDCSG/Tensor/CensoredSweepGolden.lean)
excludes every $k\ge2$.

For $y\ne0$, the distance of a point to a real center strictly exceeds
the absolute difference of the real coordinates. An exterior seed is
fixed by both turns. If the seed belongs to the disk union, its orbit
stays there, and every representing index satisfies $|x-2t|<r+1$.
For any integer $n\ge1$ with $r\le n-1$, these indices fall in an open
interval of length $n$, which contains at most $n$ integers.
[`GrowthHalf.encard_le`](../../TDCSG/Tensor/GrowthHalfCount.lean)
proves the resulting site bound, allowing coincident track points.
Taking $n=8k-1$ rules out a code at $r\le8k-2$.

## Construction

Write $B=4m-2$ and take $\delta=r-B>0$, so
$B^2+\delta^2\le r^2$. From the seed $1+i\delta$, the right turn
produces $1-i\delta$. With $0\le j<m$, pair $1+4j\pm i\delta$
with its image under the left turn about $-1$. A right turn of that
image advances the real coordinate to $1+4(j+1)$ and restores the
height. Stop after the left turn for $j=m-1$. The horizontal
distances from the turning centers are at most $B$ throughout.

Index the $2m$ links by $0\le i<2m$ and write their right endpoints
as $(-1+d_i,y_i)$. Use
$$
(d_i,y_i,a_i)=
\begin{cases}
(4i+2,-\delta,\delta/(d_i-1)), & i<m,\\
(4(2m-1-i)+2,\delta,-\delta/(d_i+1)), & i\ge m.
\end{cases}
$$
At cut $j$ take the line $y+a_j x=-a_j$. The right endpoint
has sign given by $y_i+a_j d_i$, which is positive exactly when
$j\le i$ and negative otherwise. Within each block this follows
by clearing the positive denominator and using the four-unit spacing.
Across blocks the height and slope term have the same sign.
The left endpoint has the opposite sign by reflection about $(-1,0)$.
These strict inequalities give a `Sweep`. The movable table theorem
then gives the bank for every grouping and initial mask, and
`Bank.fits` gives the code.

The [public checks](../../scripts/tensor/GrowthHalf.lean) reject dimension
two at radius $14$, realize it at width four at radius $15$, and
test the width-one bank and the endpoint site bound for seed $i$.
The four principal declarations use only `propext`,
`Classical.choice` and `Quot.sound`.
