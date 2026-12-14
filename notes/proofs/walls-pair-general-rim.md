# Separating a pair at any admissible equal order

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $n=5$ or $n\ge7$, $T$ be the universal infinitude radius for the
closed union, $k\ge4(T+10)$ an integer and $r\ge100(k+1)$.
For any nonzero half-difference $v$ with $2|v|\le r+2$, the theorem
[exists_pair_general_word](../../TDCSG/Walls/PairGeneralShift.lean)
gives a midpoint $w$, $n$-th roots $u,\zeta$ with $\zeta\ne1$,
points $X,Z$ and **one fixed word** $g$. We have $|w-1|<r-|v|$.
For all sufficiently small complex $t$,
$$
g(w+t+uv)=X+t,\qquad g(w+t-uv)=Z+\zeta t,\qquad
|X+t|,\ |Z+\zeta t|<r-(T+1).
$$
The corollary **exists_pair_general** uses $k=\lceil4(T+10)\rceil$.
This is a sufficient radius. The [tenfold construction](walls-pair-rim.md)
has a smaller bound.

## Directions

[PairGeneralAngles](../../TDCSG/Walls/PairGeneralAngles.lean) uses
angular rounding to make $a=uv/|v|$ satisfy $\operatorname{Re}a\ge0.8$.
Indeed $\cos(\pi/n)\ge0.807$, hence $\cos(2\pi/n)\ge0.3$.
Choose one of the generator slope and its inverse for $\zeta$ so
$b=\zeta a$ has real part at least $0.3\cdot0.8=0.24$. Choose a
unit direction $e$ with $-e$ an allowed rotation,
$\operatorname{Re}e\ge0.8$ and $\operatorname{Im}b\operatorname{Im}e\ge0$.
Use a power near the half turn and conjugate it if needed.
Both $A=a,b$ then have $\operatorname{Re}(A\bar e)\ge0.19$.
For $a$ the lower bound is $0.8^2-0.6^2$, and for $b$ it is
$0.24\cdot0.8$.

## Placing the sites and clearing the tests

Put $\delta=\min(|v|,0.05)$, $s=r+\delta$ and $l=s-2|v|$. Choose
$w=-1+(s-|v|)a$ so the ends are $x=-1+sa$, $y=-1+la$.
Since $-2\le l<r<s$, only $y$ passes the left-disk test.
A left turn with slope $\zeta$ takes $y$ to $z=-1+lb$.

Each subsequent pair of turns has slope $(-e)^{-1}$ about the right
centre followed by slope $-e$ about the left. The pair subtracts
$D=2(1+e)$. At an input $W$ the tests are
$|W-1|\le r$ and $|W-1-2e|\le r$, the second obtained by multiplying
the displacement from the left centre by $-e$. This works also for
odd $n$.

For $j$ completed pairs and either input $-1+L A$, the two test
distances are $|LA-c|$ with $c=2+jD$ or $c=2+jD+2e$.
Writing $p=j+1$, we have $|c|\le4p$ and
$\operatorname{Re}(A\bar c)\ge0.48p$.
[PairGeneralRim](../../TDCSG/Walls/PairGeneralRim.lean) proves
$|LA-c|<r-0.3p$ for $-2\le L\le r+0.05$ and $r\ge100p$.
For $L\le0$ use $2+4p$. Otherwise the square is at most
$(r+0.05)(r+0.05-0.96p)+16p^2<(r-0.3p)^2$.
The initial midpoint uses the same estimate with radius $r-|v|$,
$p=1$ and $c=2$. At $j=k$ the bound on the distance to $1$ puts the
translated sites strictly inside the desired ball about zero.

The finite intersection of all strict tests is open. The same powers
therefore work under small perturbations. The split turn carries the
initial displacements $t,t$ to $t,\zeta t$, and every further pair
preserves those displacements.
