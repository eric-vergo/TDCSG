# Height escape at orders nine and eleven

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $U_n$ be the universal infinitude threshold on the closed overlap at
common order $n$. The bounds $U_9,U_{11}\le 1.98$ hold at the stated radius,
with closed disk tests. The exact values of $U_9$ and $U_{11}$ remain
open. Both upper bounds follow from the chart-switch criterion in
[`HeightBasic.lean`](../../TDCSG/Supercritical/HeightBasic.lean).

## Additive heights

Let $\omega$ be the clockwise primitive $n$th root and $e_j=\omega^j$,
with indices read modulo $n$. A chart switch in direction $e_j$ sends
$y$ to $2e_j-y$. For a finite overlap orbit, the chart coordinates with
$0.05\le |y|\le 1.98$ form a finite nonempty set closed under all switches
that preserve those bounds. An additive functional $F:\mathbb C\to\mathbb R$
excludes such a set if every coordinate admits a legal route that increases
$|F(y)|$.

The weights $A_j=F(e_j)$ are

| Order | Weights in increasing index order |
|---|---|
| 9 | $(0,1,-1,1,-2,2,-1,1,-1)$ |
| 11 | $(0,1,-1,-1,1,1,-1,-1,1,1,-1)$ |

Assign the weights on the first $\varphi(n)$ powers, which are linearly
independent over $\mathbb Q$, then extend the functional to all of $\mathbb C$
by rational linearity. At nine, $1+\omega^3+\omega^6=0$ gives the three
remaining weights by residue class modulo three. At eleven, the sum of
all powers vanishes, which gives the last weight. The Lean construction
and relations are in
[`SmallHeightWeights.lean`](../../TDCSG/Supercritical/SmallHeightWeights.lean).

## The smaller annulus

For $0.05\le d=|y|\le 1.93$, let $e_j$ be a nearest direction. The three
indices $j-1,j,j+1$ have angular errors at most $60^\circ$. With error $t$,
the switch has squared norm $4+d^2-4d\cos t$. The upper bound is
$d^2+4-2d\le 3.9025<1.98^2$. The norm is at least $2-d\ge 0.07$.
Every such triple contains positive and negative weights, so a step with
weight opposite in sign to $F(y)$ strictly raises the absolute height.
Either sign works at height zero.

## Returning from larger norms

Suppose $1.93<|y|\le 1.98$. A step with angular error between $2^\circ$
and $3\pi/11$ returns to the smaller annulus. The lower bound on the output
norm follows from $2\sin(2^\circ)>0.05$. For the upper bound,
$\cos t\ge 0.6$ throughout the interval, so the squared output norm
is less than $1.93^2$.

At eleven, always use one of the two neighbours $j\pm1$ of a nearest
index. Both errors lie in the stated angular interval and their weights
include a nonnegative and a nonpositive value. A suitable choice preserves
or raises the absolute height. At nine, when the nearest error is at
least $2^\circ$, the two bracketing directions have errors between
$2^\circ$ and $40^\circ$. Their weights include both weak signs as well.
The signed angular and norm bounds are in
[`SmallHeightGeometry.lean`](../../TDCSG/Supercritical/SmallHeightGeometry.lean).

At nine with angular error at most $2^\circ$, the input lies within
$0.15$ of $2e_j$. For $h\in\{-1,1\}$, use the step at $j+h$, with an
optional second step at $j+kh$ for $k\in\{3,4\}$. The effective weights
for the absolute height are $A_{j+h}$ and $A_{j+h}-A_{j+kh}$.
For each $j$, the six choices include both weak signs. At the nominal
input $2e_j$, the first output has squared norm $8(1-\cos\theta)$ for
$\theta=2\pi/9$. The second has squared norm

$$
4\bigl(3-2\cos\theta+2\cos(k\theta)-2\cos((k-1)\theta)\bigr).
$$

The bounds $0.75\le\cos\theta\le 0.77$ follow from the quadratic cosine
bound and the triple-angle identity. Together with the exact
$\cos(3\theta)=-1/2$ and $0.93\le\cos(\pi/9)\le 1$, they place every
nominal output norm in $[0.3,1.75]$. Reflection handles both signs of $h$.
Each switch preserves the distance between perturbed and nominal
coordinates, so all actual output norms lie in $[0.05,1.93]$.
[`SmallHeightNine.lean`](../../TDCSG/Supercritical/SmallHeightNine.lean)
checks these bounds.

After any of these returns, a nearest triple gives a strict height
increase. The finite sign checks and the two endpoint theorems
`overlap_le_nine` and `overlap_le_eleven` are in
[`SmallHeight.lean`](../../TDCSG/Supercritical/SmallHeight.lean).
