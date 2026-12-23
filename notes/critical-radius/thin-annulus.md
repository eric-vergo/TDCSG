# Thin annuli and gaps below the critical radius

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

For $n=5$ or $n\ge7$, write $R=r_c(n)$, $q=\exp(-2\pi i/n)$,
$K=\mathbb Q(q)$ and $2m=\varphi(n)$. Let $B\ge R$, so $B\ge1$.
Write $f_k$ for the least radius at which some seed has at least
$k+2$ reachable affine frames. For each $k\ge0$ put
$$
b=2(k+2),\qquad L=6b,\qquad H=2L.
$$
Then
$$
\boxed{1\le 48 B^2 (R^2-f_k^2)(6H^4)^{m-1}.} \tag{1}
$$
In particular, since $R+f_k\le2B$ and $H=24(k+2)$,
$$
R-f_k \ge
\frac{(k+2)^{-4(m-1)}}{96B^3(6\cdot24^4)^{m-1}}.
$$
Lean verifies [both lower bounds](../../TDCSG/CriticalRadius/FrameGap.lean)
for every $B\ge R$. No algebraicity hypothesis on $R$ is needed.
For the bound in the other direction see
[Polynomial convergence](polynomial-convergence.md).

The key is that points close enough to a circle must lie on one exact
circle if their differences have bounded conjugates. This second circle
may have a different centre and radius. Overlapping windows along an
infinite walk force all such circles to agree, which would put infinitely
many cyclotomic integers on a single circle.

## When near contacts lie on one circle

Take any $p\in\mathbb C$, $R\le B$, $B\ge1$, $H\ge1$ and $\delta>0$.
Let $S$ contain at least three distinct points and suppose
$$
R^2-\delta<|p-x|^2,\qquad |p-x|\le R\qquad(x\in S).
$$
Suppose each difference of two points of $S$ is an algebraic integer
of $K$ with absolute value at most $H$ under every embedding. We claim
that $S$ lies on a circle whenever
$$
24B^2\delta(6H^4)^{m-1}<1. \tag{2}
$$
[Geometry in Lean](../../TDCSG/CriticalRadius/ThinAnnulus.lean) ·
[Cyclotomic bounds](../../TDCSG/CriticalRadius/AnnulusSize.lean)

Choose distinct $a,b',c\in S$, set $u=b'-a$, $v=c-a$ and take
$w=x-a$ for arbitrary $x\in S$. Write
$$
\begin{aligned}
C(u,v)&=\bar u v-\bar v u,\\
T(u,v)&=|u|^2v-|v|^2u,\\
D(u,v,w)&=C(u,v)|w|^2+C(v,w)|u|^2+C(w,u)|v|^2 .
\end{aligned}
$$
Both $T$ and $D$ are algebraic integers in $K$. Embeddings commute
with conjugation since $q$ maps to a root of unity. Consequently each
conjugate of $T$ has modulus at most $2H^3$, and each conjugate of $D$
has modulus at most $6H^4$. For either nonzero value $A$, pairing
embeddings by conjugation in the absolute field norm gives
$$
1\le |A|^2(6H^4)^{2(m-1)},\qquad |A|>24B^2\delta
$$
by (2).

Put $z=p-a$ and $E(t)=|z-t|^2-|z|^2=|t|^2-z\bar t-\bar z t$.
For $t=u,v,w$ we have $|E(t)|\le\delta$ and $|t|\le2B$.
Cancelling linear terms gives
$$
\begin{aligned}
T(u,v)&=zC(u,v)+E(u)v-E(v)u,\\
D(u,v,w)&=C(u,v)E(w)+C(v,w)E(u)+C(w,u)E(v).
\end{aligned}
$$
Since $T(u,v)=uv\overline{(u-v)}\ne0$, we must have $C(u,v)\ne0$.
Otherwise $|T(u,v)|\le4B\delta$, contradicting the lower bound.
Also $|D(u,v,w)|\le3\cdot 8B^2\delta$, so $D(u,v,w)=0$.
With $t_0=T(u,v)/C(u,v)$ the same determinant is
$$
D(u,v,w)=C(u,v)(|w-t_0|^2-|t_0|^2).
$$
Thus every $x$ lies on the circle with centre $a+t_0$ and radius
$|t_0|$. The first three points determine it uniquely.

## Overlapping windows along a critical walk

Take an injective walk on pairs $(a_i,c_i)$ at phase $p$, with
$c_i\in\{-1,1\}$, $|p-a_i|\le R$ and
$$
q^{j_i}(a_{i+1}-a_i)=c_{i+1}-c_i
$$
for some integer $j_i$ at each step. The $a_i$ are pulled-back
centres. Such an infinite walk exists by [critical attainment](../../TDCSG/CriticalRadius/Attainment.lean)
and the [switch walk and injective walk theorems](../../TDCSG/CriticalRadius/SwitchWalk.lean).
The same centre $a_i$ occurs at most twice because there are only two
values of $c_i$.

**Every block of $b$ consecutive indices contains an index $i$ with
$|p-a_i|\ge f_k$.** Let $s$ be the largest distance on that block.
At radius $s$ the $b$ physical evaluations $y_i=c_i+p-a_i$ all belong
to one orbit. In fact the switch equation gives
$$
c_i+q^{j_i}(p-a_i)=c_{i+1}+q^{j_i}(p-a_{i+1}),
$$
so one can turn $j_i$ steps about $c_i$ and undo the turns about
$c_{i+1}$. Each $y_i$ occurs at most twice, since $y_i$ and $c_i$
determine $a_i$. This gives at least $b/2=k+2$ orbit points. Each
point is the evaluation at the same seed of a reachable frame, so at
least $k+2$ frames are reachable. Hence $s\ge f_k$ by the
[definition of the threshold](../../TDCSG/CriticalRadius/FrameThreshold.lean).

Suppose (1) fails. Set $\delta=2(R^2-f_k^2)>0$, using
[strictness](../../TDCSG/CriticalRadius/StrictThreshold.lean).
For each integer $s\ge0$ select the centres
$$
S_s=\{a_i:s\le i\le s+L,\ |p-a_i|\ge f_k\}.
$$
These satisfy $|p-a_i|^2\ge f_k^2>R^2-\delta$.
Each difference is a sum of at most $L$ signed doubles of roots
of unity, so it is integral with all conjugates bounded by $H=2L$.
The overlap of successive index windows has $L=6b$ indices, enough
for six disjoint $b$-blocks. Taking a selected index in each of the
first five gives at least three distinct centres in $S_s\cap S_{s+1}$.

Condition (2) follows from failure of (1). The claim gives a circle
through each $S_s$, and the three shared points force equality of
the circles in successive windows. Hence all selected centres lie on
a single circle. There are infinitely many of them by the block
property and the bound of two occurrences per centre. Subtracting
$a_0$ gives infinitely many algebraic integers of $K$ on one circle,
contradicting [finite intersection with a sphere](../../TDCSG/CriticalRadius/OrbitSphere.lean).
This proves (1).

## Finite components after shrinking

There is also a quantitative statement about an individual large
finite switch component. This part is a written proof outside Lean.
Fix $0<\alpha<1$. At any $1\le s\le B$ take $N$ distinct states
forming a connected set. This can be any connected subset of a larger
component. Put
$$
H_N=2N,\qquad
\delta_N=\frac1{48B^2(6H_N^4)^{m-1}},\qquad
t=\sqrt{s^2-\delta_N}.
$$
There is a connected subset of at least $c_{n,\alpha}N^{1-\alpha}$
of these states still active at $t$, for all sufficiently large $N$.
Indeed, any two states are joined inside the set in fewer than $N$
steps. The removed centres satisfy (2) at radius $s$ with $H=H_N$
and $\delta=\delta_N$. If there are at least three distinct removed
centres, translate one to zero and use $u,v$ from the circle proof.
For each translated removed centre $w$ the algebraic integer
$W=C(u,v)w-T(u,v)$ satisfies
$$
W\bar W=T(u,v)\overline{T(u,v)} .
$$
The right-hand side is nonzero and its absolute norm is at most
$(2H_N^3)^{4m}$. The [ideal divisor count](polynomial-convergence.md#counting-boundary-points-and-bounding-repeated-thresholds)
bounds the number of possible $W$ by $O_{n,\alpha}(N^\alpha)$.
Since $C(u,v)\ne0$, this bounds the number of removed centres as well.
The same bound holds when fewer than three centres are removed.

Each removed centre accounts for at most two states. Each state has
degree at most $n$, so deleting $M$ states creates at most $1+nM$
components. The largest remaining component has at least
$(N-M)/(1+nM)$ states, as claimed. On a simple path the same deletion
leaves a consecutive subpath of at least $(N-M)/(1+M)$ states.

## Sparse sets of near contacts at successive scales

Here is a separate algebraicity criterion, also a written proof outside
Lean. Fix a phase $p$ and a translate $\Lambda$ of the ring of integers
of $K$. For each $j\ge0$ take a set $T_j\subseteq\Lambda$ containing
at least three distinct points. Suppose there are numbers $H_j\ge1$
and positive $\delta_j$ tending to zero such that

* for $x\in T_j\cup T_{j+1}$, $R^2-\delta_j<|p-x|^2\le R^2$,
* all conjugates of differences of points in $T_j\cup T_{j+1}$ have
  absolute value at most $H_j$,
* $24B^2\delta_j(6H_j^4)^{m-1}<1$.

Then **$R^2\in K$**. The sets need not be consecutive blocks of a
walk. Only the differences within each successive pair of sets are
bounded, so the hypotheses do not impose a bound on the lengths of
paths between visits.

Indeed $T_j\cup T_{j+1}$ lies on one circle by (2). Successive unions
share three distinct points, so all sets lie on one circle. This circle
meets $\Lambda$ in a finite set. Each point with $|p-x|<R$ drops out
permanently once all remaining widths are below $R^2-|p-x|^2$. Thus every sufficiently late
$T_j$ consists of exact contacts. Translating three distinct contacts
by the negative of the first gives the points $0,u,v$ above, with
$u,v\in K$. Their centre $T(u,v)/C(u,v)$ belongs to $K$, which is
closed under conjugation. Its squared modulus is $R^2$.

If these are pulled-back centres of reachable active tests at the same
seed and their contact vectors have zero in their convex hull, the tests
also give [finite isolation](isolation-radii.md). Three contacts alone
suffice for the field conclusion.

For example, fix $x_0\in\Lambda$ and a constant
$$
0<c<\frac1{24B^2(6\cdot4^4)^{m-1}}.
$$
At a transcendental $R$, infinitely many dyadic scales $H=2^j$
must have at most two distinct $x\in\Lambda$ satisfying both
$$
\max_{\sigma:K\hookrightarrow\mathbb C}|\sigma(x-x_0)|\le H,\qquad
0\le R^2-|p-x|^2<cH^{-4(m-1)} .
$$
Otherwise take all such points as $T_j$ for sufficiently large $j$.
Differences within successive sets have conjugates bounded by $4H$,
and the criterion applies with $\delta_j=cH^{-4(m-1)}$.
Whether the required sets exist at every unresolved critical radius
remains open.
