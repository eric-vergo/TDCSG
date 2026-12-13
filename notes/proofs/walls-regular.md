# Locating a regular point with two disk tests

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix $r>0$ and $n\ge3$. Let $M_r$ be the points strictly outside at least
one closed disk. A **regular** point here means a point of $M_r$ where
every physical exterior word is continuous. Let $C_n$ consist of all
unrestricted word images of $-1$ and $1$.

## Dense sets of regular and singular points

The [locus theorem](../../TDCSG/Walls/Locus.lean) identifies the set $L$
of points of discontinuity of at least one physical word. In terms of
closed circles $S(c,r)$ the formula is

$$
L=\overline{M_r}\cap\bigcup_{c\in C_n}S(c,r).
$$

Indeed the closure of the strict exterior of a disk is the complement
of its open interior. The centres are countable because the words are
finite lists over a finite alphabet. Each circle has zero area and is
closed with empty interior. Hence $L$ has zero area and is meagre,
meaning it lies in a countable union of nowhere dense sets. The Baire
category theorem gives density of its complement, so regular points
are dense in $M_r$.

Suppose now $n\notin\{3,4,6\}$. The [unrestricted orbit](walls-orbit.md)
of $-1$ alone is dense in the plane. To approximate $y$ by points of
the circles, take $c\in C_n$ close to $y-r$ and use $c+r$. If $y$ is
mobile, so are sufficiently close approximations. Consequently both
$L\cap M_r$ and $M_r\setminus L$ have closure $\overline{M_r}$.
These results are in [Regular](../../TDCSG/Walls/Regular.lean).

## A small neighbourhood from two fixed-radius disks

For any $x\in\mathbb C$ and $\varepsilon>0$, choose $\delta>0$ with
$\delta\le1$ and $\delta(2r+1)\le\varepsilon^2$. Choose centres $a,b$
from $C_n$ inside $B(x,r)$ within $\delta$ of $x-r$ and $x+r$,
respectively. This is possible since both target centres lie on the
boundary of the open ball, and $C_n$ is dense there from the inside.
Thus $x$ passes both strict disk membership tests.

For any $y$ in both closed disks the triangle inequality bounds the
distances to $x-r$ and $x+r$ strictly by $r+\delta$. The parallelogram
identity gives

$$
2(|y-x|^2+r^2)=|y-x+r|^2+|y-x-r|^2 < 2(r+\delta)^2.
$$

Hence $|y-x|^2<\delta(2r+\delta)\le\varepsilon^2$. Even the closed
intersection fits inside $B(x,\varepsilon)$.

On the regular set each strict test $|z-c|<r$ agrees with its weak
version $|z-c|\le r$ by the locus formula. The test therefore defines
a clopen set, one that is both open and closed in the relative topology.
The intersections of pairs of such tests give a basis by the estimate
above. This proves zero-dimensionality and hence total disconnectedness
in [RegularBasis](../../TDCSG/Walls/RegularBasis.lean).
