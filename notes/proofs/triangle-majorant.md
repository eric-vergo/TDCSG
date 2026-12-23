# Two geometric sums for a strict triangle

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

In [TriangleMajorant.lean](../../TDCSG/Walls/TriangleMajorant.lean),
`TDCSG.Walls.TriangleFilter.majorant` controls one phase of
$P=a+bX+cY$ for $|X|=|Y|=1$. The three coefficients are positive,
sum to one and satisfy all three strict triangle inequalities. Put
$S_n(Z)=\sum_{k=0}^{n-1}Z^k$. For each integer $n>0$, choose $z,w$ in
the closed unit disk **before** choosing $X,Y$ or the weight $t$. Then
$$
0\le t\le1,\quad n^2|P|^2t\le1
\quad\Longrightarrow\quad
n^2t\le C\left(|S_n(zX)|^2+|S_n(wX)|^2\right).
$$
The constant depends only on the triangle. Interchanging $b,X$ with
$c,Y$ gives a second estimate. Multiplying them bounds $n^4t^2$ by
a product of separate polynomials in the two phases.

## Why two centers suffice

By `unit_root`, strictness gives a nonreal unit $q$ with
$2ab\Re q=c^2-a^2-b^2$. Differencing $|a+bX|^2$ and $c^2$ gives
$$
ab|1-qX|\,|1-\bar q X|
= ab|2\Re X-2\Re q|
\le |P|.
$$
Indeed, the difference of the unsquared lengths is bounded in absolute
value by $|P|$, and their sum is at most one. The larger distance is at
least $|q-\bar q|/2$. Hence one of the two choices $p\in\{q,\bar q\}$
satisfies $|1-pX|\le K|P|$ for $K=2/(ab|q-\bar q|)$.

Set $r=n/(n+1)$ and take $z=rq$, $w=r\bar q$. Bernoulli's inequality
gives $r^n\le1/2$. For the nearer choice and $Z=rpX$,
$$
|S_n(Z)|\,|1-Z|=|1-Z^n|\ge1/2,\qquad
n|1-Z|\le1+nK|P|.
$$
Squaring the latter bound and multiplying by $t$ gives at most
$2(1+K^2)$. Thus $C=8(1+K^2)$ works, including at $P=0$.
The construction loses uniformity when the two roots coalesce.

## Choosing a dyadic scale

[TriangleBalance.lean](../../TDCSG/Walls/TriangleBalance.lean) proves
`balance`. Let $d$ be a positive integer, $0\le x\le M$, $C>0$,
$\varepsilon\ge0$. Suppose $x\le C(M/N^d+N\varepsilon)$ for every
$N=2^k$ with $k\ge0$ integral. For $x>0$, take the first such $N$ with
$xN^d>2(C+1)M$. The previous scale exists since $x\le M$. This yields
$xN^d\le2^{d+1}(C+1)M$ and $x\le2CN\varepsilon$. Consequently
$$
x^{d+1}\le (2C)^d2^{d+1}(C+1)M\varepsilon^d.
$$
The zero-amplitude case follows directly. No division by the residual
is needed.

## Checked examples

[TriangleMajorant.lean](../../scripts/walls/TriangleMajorant.lean) tests the
normalized $3,4,5$ triangle at $X=i$, $Y=(-3-4i)/5$, where $t=1$ is
admissible at every length. At $X=Y=1$, both undamped sums for $q=\pm i$
vanish at length four, despite admissible weight $1/16$. The script also
tests the cubic estimate, exact recovery at zero residual, and failure
without $x\le M$ even for positive mass. A next question is the optimal
dependence of the constant on $|q-\bar q|$ near a flat triangle.
