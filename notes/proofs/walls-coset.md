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
