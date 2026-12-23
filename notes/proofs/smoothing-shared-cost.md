# How many smooth turns does a common word need?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A word in two fixed logistic turns can approximate any prescribed
finite list of targets from distinct seeds. What is the shortest word
that does so? Two costs arise even when every target is reachable to
the requested tolerance. A pair of points may have to change separation
by a large factor. A list of targets may require many bits to specify.

Use centers $0$ and $1$. Each letter has its own parameters and turns a
point at distance $\rho$ through the following fraction of a revolution
$$
 f(\rho)=\frac{s}{n(1+\exp((\rho^2-R^2)/h))},\qquad
 |s|=1,\quad n\ge2,\quad h\ne0 .
$$
Count each forward letter once. Allow the empty word. Success means
distance strictly less than $\varepsilon>0$ from every target.
[Simultaneous density](smoothing-sigmoid-access.md) and the least
element property of the natural numbers give `exists_shortest` for
every finite list of distinct inputs. The outputs may coincide.

## Separation and contraction

For a letter set $S=\pi(1+R^2/|h|)/n$. The gain of a run of $j$
identical letters is at most $1+jS$. More precisely, a run multiplies
each distance by a factor between $(1+jS)^{-1}$ and $1+jS$.

*Proof.* With $t=(\rho^2-R^2)/h$, use $4|t|e^t\le(1+e^t)^2$ and
$4e^t\le(1+e^t)^2$ to obtain $2\pi\rho|f'(\rho)|\le S$. Compare the
rotated points by applying the same rotation to both, then correcting
the angle on the shorter radius. The mean value theorem bounds the
extra displacement by $jS$ times the original separation. The opposite
rotation gives the other inequality since the distance to the center
is unchanged. [`Profile.iterate_bound`](../../TDCSG/Smoothing/SharedCostTwist.lean)

Multiply the run bounds to obtain $K$. Writing $\delta$ for the input
distance and $D$ for the prescribed output distance, any successful
word of length $L$ satisfies
$$
 D<K\delta+2\varepsilon,\qquad
 \delta<K(D+2\varepsilon),\qquad
 K\le G^L,\quad G=1+\max(S_0,S_1).
$$
Thus if $\delta>0$ and $D>2\varepsilon$ then
$$
 L>\frac{\log((D-2\varepsilon)/\delta)}{\log G}.
$$
See [`runs_distortion`, `Hits.pair` and `Hits.length_gt`](../../TDCSG/Smoothing/SharedCost.lean).
There is no uniform bound for distinct inputs in the unit segment
even at tolerance $1/2$ with fixed targets $0,2$. Take $0,G^{-N}$
for the inputs. Conversely, sending $1,-1$ within $G^{-N}$ of zero
also requires more than $N$ turns.

## A counting lower bound for many seeds

For any $m$ distinct inputs and $0<2\varepsilon\le 2^{-d}$, some
tuple in the unit square needs at least $2dm$ letters. The square
contains a $2^d$ by $2^d$ grid of spacing $2^{-d}$. No successful
word can serve two different grid tuples, and fewer than $2^{2dm}$
binary words have length less than $2dm$. This proof of
[`exists_long_grid`](../../TDCSG/Smoothing/SharedCost.lean) gives a
worst case. For instance `grid_three` gives at least 24 letters for
some triple at tolerance $1/32$ starting from $0,1,2$. It does not
name that triple.

## An explicit upper bound for a pair

Take $(s,n,R,h)=(1,2,1,1)$ on the left and $(-1,3,1,-1)$ on the right.
For an integer $m\ge0$ put $\varepsilon=1/(2m+1)$. Start at
$1,\sqrt{1+\log(1+2\varepsilon)}$ and aim at $1,-1$. The radial
difference is less than $\varepsilon$. In $4(m+1)$ turns on the left,
the first point makes $m+1$ revolutions and the second makes
$m+1/2$. The radial difference is the only remaining error.

Every successful pure left run needs at least $m$ letters. With
switching allowed, every successful word still needs more than $d$
letters if $5^d\le4m$. Whether switching can beat linear growth on
this family remains open. The constructive bound is specific to
these inputs and parameters.

The [independent exchange test](referee-report-cost-chord.md) detects
a cost that pair distances miss. Interchanging the two centers preserves
their separation, yet two runs cannot achieve the swap even at strict
tolerance one. The first center remains fixed during the first run and
exactly one unit from its target during the second.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/smoothing/SharedCost.lean
```

The [script](../../scripts/smoothing/SharedCost.lean) checks the bounds, the
explicit word, the empty optimum and a repeated-input obstruction.
