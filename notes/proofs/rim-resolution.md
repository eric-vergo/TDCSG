# What a measurement of the logistic rim resolves

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Observe three successive positions of a point on the two-sided rim, one
position per full word. At width $h=1/10000$ and order $n=7$, the largest
number of pairwise distinguishable trajectories is **8** at radius $1/2$
and **1458** at radius $1/80000$. Both counts use the same physical layer.
The difference comes from resolving the half steps immediately before
and after each observation.

## Exact finite counts

Use unit disks at zero and one, positive rotation and common order $n>0$.
The word $W$ makes $2n$ left turns followed by $2n$ right turns.
It advances the [rim trajectory](smoothing-rim.md) by two half steps.
The set $K_h$ consists of seeds of bi-infinite trajectories $z$ for which
$x_j=(|z_j|^2-1)/h$ lies in $[-3,3]$ at every integer time.
For $m>0$ define

$$
d_m(a,b)=\max_{0\le i<m}|W^i a-W^i b|.
$$

Following [Bowen, §1](https://doi.org/10.1090/S0002-9947-1971-0274707-X),
let $S_m(\varepsilon)$ be the largest number of seeds in $K_h$ with
$d_m(a,b)>\varepsilon$ for every distinct pair. At $0<h\le1/100$,
[Lean proves](../../TDCSG/Smoothing/RimResolution.lean) the following.

| Observation radius | $S_m(\varepsilon)$ | Growth per word | Theorem |
|---|---:|---:|---|
| $24h<\varepsilon\le7/10$ | $2^m$ | $\log 2$ | `resolution_coarse` |
| $134h^2<\varepsilon\le h/8$ | $2\cdot9^m$ | $\log 9$ | `resolution_fine` |

The two counts also give Mathlib's maximum number of pairwise disjoint
open dynamical balls centered in $K_h$ and minimum number covering $K_h$,
with covering centers allowed anywhere in the plane. The definition
`Resolution` states all three conclusions together. The proof partitions
the seeds into classes of diameter less than $\varepsilon$ separated
by at least $2\varepsilon$. Every separated set takes at most one point
per class. Choosing one point per class gives both a separated set
with disjoint balls and a cover. The triangle inequality prevents one
open ball from covering two chosen points.

## Geometry of one observation

The sign $s_j$ is the side of the real axis. By
[`dist_reference`](../../TDCSG/Smoothing/RimResolutionGeometry.lean),
$z_j$ lies within $12h$ of $(1/2,s_j\sqrt3/2)$. Opposite sides have
distance greater than $7/5$ by `im_gap`. Every sequence of observed
sides occurs because winding one allows every adjacent pair of sides,
including the intervening unobserved steps. This proves the first row.

For the second row write $k_j$ for the winding from $j$ to $j+1$.
The [ternary mark](rim-trace.md) records a switch, a stay with winding
one, or a stay with the other legal winding. At either endpoint of this
edge, its sign $s$ and the mark determine

$$
L_j=k_j-(s_j+s_{j+1})/6
\quad\in\quad \{1,\;1-s/3,\;1+2s/3\}
$$

in the order just listed. Rescale the existing angle bound to width
$1/100$ using coordinates $100h x_j$. Each angle differs from $1/6$
by at most $25h/24$ turns. Hence `turn_level` gives

$$
\left|\frac{2}{1+\exp x_j}-L_j\right|\le25h/12.
$$

One point supplies both $|z_j|^2=1+h x_j$ and $|1-z_j|^2=1+h x_{j-1}$.
When points are closer than $h/4$, their sides agree and each coordinate
difference is less than $11/20$, since the radii are at most $21/20$.
The turn law has derivative bounded in magnitude by $1/2$. Thus either
level difference is at most $11/40+25h/6<1/3$. Distinct levels for the
same endpoint sign are at least $1/3$ apart. This recovers **both**
incident marks (`read_of_dist_lt`).

Conversely, identical side and incident marks force the two coordinate
differences to be at most $100h/3$ by the inverse turn bound. On a fixed
side, coordinate differences bounded by $d$ give physical distance at
most $4hd$. Subtract the two squared radii to recover the real part,
then use the imaginary gap to pass from squared imaginary parts to
imaginary parts. This gives the diameter $134h^2$ in `dist_same_read`.

## From local readings to entropy

The observed indices $0,2,\ldots,2m-2$ reveal the marks from $-1$
through $2m-2$ exactly once. The first side and these $2m$ marks determine
all observed sides by switch parity (`fineCode_eq_iff`). Every such
record occurs (`fineCode_surjective`), giving $2\cdot3^{2m}$ classes.
The factor two counts the initial side. No periodicity is imposed.

For any fixed $0<\varepsilon\le7/10$ and $0<c\le1/8$,
`entropy_crossover` gives, for all sufficiently small positive widths
simultaneously for every positive order, observed growth $\log 2$ at
radius $\varepsilon$ and $\log 9$ at radius $ch$. These rates use
`netEntropyEntourage`. The [topological entropy](rim-trace.md)
on $K_h$ equals $\log 9$. All rates use natural logarithms per full word.

The bounds leave open the transition for $h/8<\varepsilon\le24h$
and the next refinements at radii of order $h^2$. A test for the boundary
track is to identify which incident marks remain recoverable when a
single observation is erased. The estimates here assume every observation
is available, positive rotation and the two-sided layer.

## Verification

Run `lake build TDCSG.Smoothing` and
`lake env lean -DwarningAsError=true scripts/smoothing/RimResolution.lean`.
The [public tests](../../scripts/smoothing/RimResolution.lean) check the two
numerical counts, both growth rates, and the failure of the fine count
with zero observations. The test `missing_incoming` realizes points on
the same side with every mark except the incoming one identical and
distance between $h/4$ and $24h$. All eighteen axiom checks use only
`propext`, `Classical.choice` and `Quot.sound`.
