# Critical heights affine in the radius

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $K=\overline{\mathbb Q}\cap\mathbb R$ and $R=r_c(n)$ with $n>0$.
Suppose a [switch walk](../../TDCSG/CriticalRadius/SwitchWalk.lean) at $R$
visits infinitely many distinct positions and has only finitely many
signed heights in a unit direction $V$. If **one height is $AR+B$ with
$A,B\in K$, then $R$ is algebraic**. This is
[the affine height theorem](../../TDCSG/CriticalRadius/AffineHeight.lean)
in Lean.

The [odd-degree theorem in Lean](../../TDCSG/CriticalRadius/OddHeight.lean)
allows any odd degree over the field of rational functions in $R$ with
coefficients in $K$. Its change of radius also gives an argument from
the positive width relation. The
[degree bound](height-degree.md) and the
[argument using signed coefficients](#rational-functions-with-signed-coefficients)
are written proofs.

## The affine height theorem in Lean

Write $p$ for the seed, $a_j$ for the switch positions and $c_j$
for the physical centers, each equal to $1$ or $-1$. Thus
$|a_j-p|\le R$ and each step satisfies
$\zeta^k(a_{j+1}-a_j)=c_{j+1}-c_j$ for some integer $k$,
where $\zeta=\exp(-2\pi\mathrm i/n)$. The heights are the numbers
$\operatorname{Im}((a_j-p)/V)$. Infinitely many positions
and finitely many heights give two distinct positions at equal height.
Their difference is a nonzero real multiple of $V$. It is algebraic
since each switch displacement is algebraic. Its norm is algebraic too,
so normalizing this difference gives $\pm V$. Thus $V$ is algebraic
and the heights
[have algebraic differences](../../TDCSG/CriticalRadius/SliceRelation.lean).
If one is $AR+B$, every height is $AR+b_i$ with $b_i\in K$.

When $A=0$ apply the
[algebraic height criterion](../../TDCSG/CriticalRadius/HeightField.lean).
Otherwise change the signs of all heights if necessary to write them as
$aR+b_i$ with $a>0$. The
[signed width relation](../../TDCSG/CriticalRadius/SliceRelation.lean)
gives finitely many distinct such heights strictly between $-R$ and $R$
with
$$
 \sum_i q_i w_i=C\in K,\qquad
 w_i=\sqrt{R^2-(aR+b_i)^2},\qquad
 q_i\in\mathbb Q\setminus\{0\},\qquad \sum_i q_i=1 .
$$
The coefficients may have either sign and $C$ may vanish.

Choose $m$ maximizing $|b_m|$. If $b_m=0$, all offsets vanish and the
relation gives $C^2=(1-a^2)R^2$, with $1-a^2>0$. Otherwise set
$Q_i(t)=t^2-(at+b_i)^2$. We find a simple real zero $u$ of $Q_m$ at
which every other $Q_i$ is positive.

* For $0<a<1$ take $u=b_m/(1-a)$. Then $au+b_m=u$. For $i\ne m$,
  $|au+b_i|\le a|u|+|b_m|=|u|$. Equality would require $b_i$ to
  have the sign of $u$ and the magnitude of $b_m$, forcing $b_i=b_m$.
* For $a\ge1$ all $b_i<0$, since $aR+b_i<R$. Take
  $u=-b_m/(1+a)$. Then $0<u<R$ and $au+b_m=-u$. For $i\ne m$,
  $b_i>b_m$ gives $au+b_i>-u$, while
  $(a-1)u+b_i\le(a-1)R+b_i<0$ gives $au+b_i<u$.

In either case the derivative of $Q_m$ at $u$ is $\pm2b_m\ne0$.
On some open interval beside $u$, just $Q_m$ is negative. If $R$ were
transcendental we could take $t$ transcendental in that interval.
The [polynomial radical separator](../../TDCSG/ForMathlib/RadicalVelocity.lean)
gives a rational-linear map vanishing on $K$ whose value on $w_i$ is
zero exactly when $Q_i(t)\ge0$. Applied to the relation it leaves
one nonzero summand, a contradiction. The argument permits $u<0$
because $t$ is a field parameter, with no geometric radius constraint.

## Consequences for infinite seeds

Let $x$ have infinite orbit at $R$. Suppose it does not admit
arbitrarily short independent frame shifts. All sufficiently short
shifts then lie in a single direction $V$. The
[finite height argument](../../TDCSG/Family/SegmentLine.lean)
applies to the normalized walk starting at a physical disk center $c$.
Its first height is $\operatorname{Im}((c-x)/V)$, so it suffices that
$\operatorname{Im}(x/V)$ be affine in $R$ over $K$. In particular this
holds for $x=Ra+b$ with complex algebraic $a,b$. At a disk boundary
it suffices that the radial direction $(x-c)/R$ be algebraic.

These [frame consequences](../../TDCSG/Family/FrameReturnTube.lean)
also give a statement for the
[orbit limits](segment-chains.md#lines-and-tubes)
$D_R(x)=\bigcap_{s>R}\overline{O_s(x)}$. If $R$ is transcendental
and $D_R(x)$ contains any point affine in $R$ over the complex
algebraic numbers, that point has independent small shifts at $R$.
Prepending frames that approximate it gives independent small shifts
at $x$ at every larger radius. Consequently, for each $y\in D_R(x)$ a
single linear factor $\alpha$ with $\alpha^n=1$ works for every $t>R$.
The frame endpoints from $x$ at $t$ with factor $\alpha$ are dense
throughout the closed ball of radius $t-R$ about $y$.

### A single orbit closure

Let $x$ have infinite orbit at $R$ and suppose independent small
shifts at $x$ fail at some $s\ge R$. The
[single-closure theorem in Lean](../../TDCSG/Family/OddFrameHeight.lean)
states that **$R$ is algebraic** if the closure $\overline{O_s(x)}$
contains a point $y$ whose two coordinates belong to one common real
extension $F$ of odd finite degree over $K(R)$. This includes $y=x$,
and it includes the case $F=K(R)$ of rational functions of the radius.
In particular, a point $y=Ra+b$ with complex algebraic $a,b$ suffices.

Take the unit direction $V$ of all shifts at $s$ shorter than some
$\delta>0$. Every such short shift at $R$ is also a shift at $s$, so
the critical walk at $x$ has finitely many heights in direction $V$,
and $V$ is algebraic. To see how the same direction controls $y$,
cover the bounded orbit at $s$ by finitely many balls of radius
$\delta/2$. Group reachable frames by ball of the endpoint and linear
factor. There are only finitely many factors since $\alpha^n=1$.
For two frames $z\mapsto\alpha z+d$ and $z\mapsto\alpha z+e$ in one
group, the shift
$$
 u=\frac{e-d}{\alpha},\qquad e=d+\alpha u,\qquad
 |u|=|(\alpha x+e)-(\alpha x+d)|<\delta
$$
is a real multiple of $V$. Thus, choosing one representative per
group, the lines $\alpha(x+\mathbb R V)+d$ cover the orbit. Their
finite union is closed, as in
[the frame line cover](../../TDCSG/Family/FrameReturnTube.lean).

Write $y=\alpha(x+tV)+d$ for some real $t$ on one of these lines.
Both $\alpha$ and $d$ are algebraic. Taking imaginary parts eliminates
the unknown $t$ and gives
$$
 \operatorname{Im}\frac{x}{V}
 =\operatorname{Im}\frac{y-d}{\alpha V}\in F.
$$
The first height of the normalized walk is
$\operatorname{Im}(c/V)-\operatorname{Im}(x/V)$ with $c=\pm1$, so it
also lies in $F$. Its degree over $K(R)$ divides $[F:K(R)]$ and is
odd. The [odd-degree theorem](#odd-degree-over-the-radius) applies.

For the affine case $y=Ra+b$, the projection reads
$$
 \operatorname{Im}\frac{x}{V}
 =R\operatorname{Im}\frac{a}{\alpha V}
  +\operatorname{Im}\frac{b-d}{\alpha V},
$$
which also gives the affine frame height criterion directly.

## Odd degree over the radius

If one height $Y$ has odd degree over $K(R)$, then $R$ is algebraic.
In particular this holds if $Y\in K(R)$.
Both statements are formalized in [OddHeight](../../TDCSG/CriticalRadius/OddHeight.lean).
By the [height field theorem](../../TDCSG/CriticalRadius/HeightField.lean),
$Y$ is algebraic over $K(R)$, and all heights differ by elements of
$K$, so the degree is finite and independent of the chosen height.

### The positive relation

A written proof uses a relation with **nonnegative** integer
coefficients $n_i$, at least one positive, on strictly positive
half-widths
$$
 w_i=\sqrt{R^2-(Y+h_i)^2},\qquad h_i\in K,\qquad
 C=\sum_i n_iw_i\in K,\qquad C>0.
$$
Here is why the hypotheses of the
[endpoint multiplicity theorem](interval-deformation.md#statement)
hold. Use a finite label for each pair of height $Y+h_i$ and physical
center $c_i$ occurring along the walk. For each observed switch type
$i\to j$, record the horizontal shift
$s=\operatorname{Re}((a_{k+1}-a_k)/V)$. The possible displacements
are differences of physical centers divided by $n$th roots of unity.
Thus there are finitely many shifts, all algebraic. At radius $r$ and
offset $y$, use the window
$$
 \{v\in\mathbb R:v^2+(y+h_i)^2\le r^2\}
$$
on label $i$, joining $(i,v)$ to $(j,v+s)$ whenever both are present.

At $(R,Y)$ the walk yields an infinite component. At **every** $(r,y)$
with $0\le r<R$, all components are finite. Indeed evaluate a vertex
as $c_i-V(v+\mathrm i(y+h_i))$. This map is injective on each label.
For a switch with factor $\zeta^k$, the difference
$V(s+\mathrm i(h_j-h_i))$ multiplied by $\zeta^k$ equals $c_j-c_i$.
The turn by $\zeta^k$ about $c_i$ therefore sends the source evaluation
to the same point as the turn by $\zeta^k$ about $c_j$ sends the target
evaluation. Both turns are active, so an infinite component would give
an infinite physical orbit below $R$. This is the
[parallel slice construction](../../TDCSG/CriticalRadius/ParallelSlices.lean).

The graph is locally finite. An infinite component contains an
injective ray, whose tail avoids the finitely many singleton vertices.
Delete singleton and empty labels at $(R,Y)$. The remaining system still
has an infinite component there and the same finiteness below $R$.
The endpoint multiplicities yield the displayed relation. Alternatively,
the [positive width relation from inward velocities](inward-velocities.md#positive-width-relation)
applies directly. Any positive uniform shortening of the finitely many
positive half-widths fits inside the windows at a common smaller radius
with $y=Y$.

### Taking a real image of the height

Suppose $R$ is transcendental, and choose a positive transcendental
real number $t$. The isomorphism $K(R)\to K(t)$ fixing $K$ and
sending $R$ to $t$ takes the minimal polynomial of $Y$ to an irreducible
polynomial of odd degree. It has a real root $Y_t$, so the isomorphism
extends to a real embedding of $K(R,Y)$ sending $Y$ to $Y_t$. Extend
further to a complex embedding $\sigma$ of the field obtained by
adjoining the finitely many widths. Then
$$
 \sigma(w_i)^2=t^2-(Y_t+h_i)^2.
$$
If the right side is negative, the image is purely imaginary.
Otherwise the absolute value of its real part is at most $t$.

In Lean, first handle a singleton slice. Its signed height is $R$ or
$-R$, and either is covered by the affine height theorem. With all
widths positive, choose $t<\min_i w_i$. The rational-linear map
$D=\operatorname{Re}\sigma-\mathrm{id}$ annihilates the algebraic shifts
and has $D(w_i)<0$ for every slice. Extend it to all real numbers by
linearity on a complementary rational subspace. The
[inward persistence theorem](../../TDCSG/CriticalRadius/IntervalInwardPersistence.lean)
gives an infinite component after a positive uniform erosion of the
windows. Those windows fit in a smaller disk, contradicting criticality.
[Radical velocities](../../TDCSG/ForMathlib/OddRadicalVelocity.lean)

For the written proof with the positive relation, choose
$t<C/\sum_i n_i$. Since $\sigma$ fixes $C$, taking real parts gives
$$
 C=\sum_i n_i\operatorname{Re}\sigma(w_i)\le t\sum_i n_i<C.
$$
The [nonzero signed relation](inward-velocities.md#positive-width-relation)
also suffices. If $\sum_i q_iw_i=C\in K$ with $C\ne0$, take
$0<t<|C|/\sum_i|q_i|$. The same bound yields
$|C|\le t\sum_i|q_i|<|C|$.

## Rational functions with signed coefficients

There is also an independent written argument for $Y\in K(R)$ using
only the signed relation already proved in Lean. Assume $R$ transcendental
and write $Y=F(R)$ for $F\in K(X)$. A constant $F$ is covered by the
algebraic height criterion. For nonconstant $F$ write the radicands on
the support of the relation as
$$
 Q_i(X)=X^2-(F(X)+h_i)^2
$$
with distinct $h_i\in K$. For one term the relation makes $Q_i(R)$ a
positive algebraic constant, hence $Q_i(X)$ is identically that constant
by transcendence. This is impossible since $Q_i(t)\le t^2$ for arbitrarily
small regular real $t$.

For two or more terms, let $u$ be the supremum of the $t\in(0,R)$
where $F$ has a pole or some $Q_i(t)<0$. This set contains
$(0,(\max h_i-\min h_i)/2)$, since an interval of length $2t$ cannot
contain all the translated heights there. At $R$ all radicands are
positive, so $0<u<R$. A pole at $u$ would give negative radicands
just above it. Continuity therefore gives $Q_i(u)\ge0$ for all $i$.
Only the two extreme heights can meet $\pm u$. Just below $u$ there
is an open interval with at least one negative radicand and all
nonextreme radicands positive.

Take a transcendental $t$ in that interval and transport the widths
to $\mathbb C$ as above with $Y_t=F(t)$. One negative radicand is
impossible by taking imaginary parts. If exactly two are negative,
their images are purely imaginary and must cancel with their rational
coefficients. Squaring gives
$q_i^2 Q_i(t)=q_j^2 Q_j(t)$, hence $Q_i=kQ_j$ identically for
$k=(q_j/q_i)^2>0$. For $k=1$ this makes $F$ constant. Otherwise
$$
 \left(F(X)+\frac{h_i-kh_j}{1-k}\right)^2
 = X^2+\frac{k(h_i-h_j)^2}{(1-k)^2}.
$$
The right side has two simple complex roots. A square of a rational
function has even order at each zero, completing the contradiction.
