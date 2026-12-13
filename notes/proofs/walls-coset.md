# Why the right layer has four phases

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $P$ for physical projection, $\varphi=(1+\sqrt5)/2$, and
$\tau=\varphi-1$. The golden step $T$ adds the two neighbouring
coordinates at each position, with indices taken modulo five. On
integer labels of weight zero (coordinate sum zero), $T^2+T=I$
and $P(Ta)=\tau P(a)$.

## The exact finite condition

A [right centre](walls-intrinsic.md) $c=1-2P(a)$ with pair budget
$m$ has $\|a\|_1\le 2m$. In coordinates $z=(c+1)/(2\tau^k)$ it
satisfies $1-P(a)=\tau^k z$. To represent the constant term at weight
zero, put $\Omega=5e_0-(1,1,1,1,1)$. The fifth roots sum to zero, so
$P(\Omega)=5$. Define $b$ by $T^k b=\Omega-5a$.

The [reindexing theorem](../../TDCSG/Walls/Coset.lean)
($\mathrm{rightLayer\_iff}$) gives the following equivalent conditions
on a weight-zero witness $b$ for $z$.

$$
P(b)=5z,\qquad b_j\equiv-3^k\pmod 5\quad\text{for all }j,\qquad
\|T^k b-\Omega\|_1\le10m.
$$

Indeed $T^{-1}=I+T$ triples a common residue, starting from $-1$
for $\Omega-5a$. Conversely $T$ doubles a common residue and
$2\cdot3\equiv1\pmod5$, so $a=(\Omega-T^k b)/5$ is integral and
has weight zero. The length on the left of the budget inequality is
exactly $5\|a\|_1$. The powers of three modulo five repeat as
$1,3,4,2$, so the four classes are disjoint. Projection is injective
at fixed weight, hence their projected points are disjoint too.

## No rational boundary hits

Let $f_j=\tau b_j-(Tb)_j$, $G(b)=\sum_j|f_j|$, and
$S=\{j:f_j\ge0\}$. Each $b_j$ has nonzero residue, so irrationality
of $\tau$ makes every $f_j$ nonzero. Their sum vanishes. Thus
$0<|S|<5$ and $G(b)=2\sum_{j\in S} f_j$. Write
$u=\sum_{j\in S} b_j$ and $v=\sum_{j\in S}(Tb)_j$.

If $qG(b)=10p(2+\tau)$ with integers $p\ge0$, $q>0$, then

$$
q(-u-v)+qu\varphi=5p+5p\varphi.
$$

Comparing coefficients gives $2u+v=0$. For common residue $x$ this
would give $4|S|x=0$ modulo five, which is impossible. This proves
the exclusion even at integral budgets, where the left window can
have [boundary points](walls-decagon.md).

## Each phase occurs

The identity $T^2b=b-Tb$ gives $f_j(Tb)=-\varphi f_j(b)$, so
$G(Tb)=\varphi G(b)$. For phase $s$ take $b=T^{-(s+4n)}\Omega$.
Its residue is $-3^s$ and its gauge tends to zero as $n$ grows.
Every positive rational window therefore contains a point of each
phase in its interior.

## One threshold on a whole ball

Fix $p\ge0$, $q>0$ integral and $m_k=\lfloor pF_{k+2}/q\rfloor$.
For a fixed weight-zero $b$ in any of the four classes, the
[Fibonacci coordinate formula](../../TDCSG/Walls/WindowLimit.lean)
gives

$$
\frac{q\|T^k b\|_1-10pF_{k+2}}{F_k}
\longrightarrow qG(b)-10p(2+\tau).
$$

Indeed $F_{k-1}/F_k\to\tau$ and $F_{k+2}=2F_k+F_{k-1}$. Replacing the
numerator by $q(\|T^k b-\Omega\|_1-10m_k)$ changes it by at most
$18q$, since $\|\Omega\|_1=8$ and rounding loses less than one pair.
The limit is nonzero by the boundary argument. Eventually the exact
cost test therefore agrees with $qG(b)\le10p(2+\tau)$.

For $\|z\|\le R$ we only need labels with $\|P(b)\|\le5R$.
Any label passing the finite cost test satisfies

$$
\|T^k b\|_1\le 10pF_{k+2}+8\le 2(5p+4)F_{k+2}.
$$

The [internal projection bound](../../TDCSG/Walls/WindowPattern.lean)
therefore gives $\|P^\star(b)\|\le2(5p+4)\varphi$, where $P^\star$
replaces each fifth root by its square. The same bound holds for
each candidate passing the limiting test, since it eventually passes
the cost test. Bounding both projections at fixed weight leaves
[only finitely many labels](../../TDCSG/Physics/Lattice.lean), so a
single threshold works for all of them.

At index $k$, keep precisely the right labels of residue $-3^k$.
Taking the union with the [left window](walls-window.md) gives exact
agreement with the uncoloured observable pattern on the ball for all
sufficiently large $k$. The same threshold works for every positive
disk radius because the intrinsic centre criterion is independent of
that radius. See $\mathrm{eventually\_observablePattern\_eq}$ in
[CycleLimit.lean](../../TDCSG/Walls/CycleLimit.lean).
