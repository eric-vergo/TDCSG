# Testing a full fivefold photograph against Penrose vertices

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Turn either closed disk about $-1,1$ by a clockwise fifth-turn or its
inverse, fixing the exterior. At radius $r$ write $D_N(z)$ for **all**
distinct endpoints of at most $N$ letters from $z$. Center the observer
at $z$. A match in a closed ball of radius $L$ with error $e$ requires
each point of either set in that ball to have a partner within $e$ in
the other set. Partners may be outside the ball. Neither multiplicity,
order, orientation labels nor tile edges are observed.

Translated witnesses give quantitative bad-site and edit bounds in a
fixed physical crop. [Crop counts and edit bounds](walls-golden-crop.md)

There are two tests.

* Fix $R=\sqrt{3+\varphi}$, $r>R$ and $0\le3\rho<r-R$. For some
  $B\ge1$ and every sufficiently large $N$, uniformly for $|z|\le\rho$,
  **no** full Penrose vertex set matches in radius $20B/N$ with error
  $2/(10^6B^2N)$. The test needs at most nine positive sites. The scale
  is chosen before the seed. The constants depend on $r,\rho$.
* At zero there is a simpler test as soon as a specified diagonal
  $b$ occurs. Radius $45|b|$ and error $1/(100N)$ suffice. The
  obstruction uses two positive sites and the absence of a displacement.
  It works for every depth containing the pair. At fixed $r>R$ we can
  take $|b|$ comparable to $1/N$.

Lean proves the normalized nine-site test, its depth and scale bounds,
and the two-site test. See
[arithmetic](../../TDCSG/Walls/GoldenPairBasic.lean),
[finite geometry](../../TDCSG/Walls/GoldenPair.lean),
[moving seeds](../../TDCSG/Walls/GoldenPairOrbit.lean),
[the forbidden pair](../../TDCSG/Walls/GoldenPairZero.lean) and
[inflation and noise](../../TDCSG/Walls/GoldenPairInflation.lean).
The namespace is `TDCSG.Five.GoldenPair`. Coordinate conversion,
reflections, the larger seed region below, the choice of diagonal at
each depth and the limiting frequency calculations are written arguments.
The [correlation guide](walls-golden-correlation.md) links the Lean proofs
of the finite character factors, strict overlap and crop injection,
and gives a written derivation of the full diffraction measure.

A complete crop uses every vertex of a generic [four-window
model](walls-penrose-window.md) or either [one-sided
limit](walls-observer-penrose.md) in the ball. Translation and
nonzero complex scaling are arbitrary. Reflection poses no extra
restriction. Complex conjugation sends index $i$ to $-i$, preserves
weight, conjugates both projections and permutes the pentagon vertices.
It conjugates the internal shift and preserves the real one-sided shifts.
A Hausdorff match of two restrictions to the same ball implies the local
match used here. A prescribed subset of an orbit can still contain an
entire scaled [Penrose patch](physics-single-seed.md). Single-sided
matching, a crop retaining selected tiles, and an image of a single
trajectory are different tests.

## Nine sites at inverse depth

Put $\zeta=e^{2\pi i/5}$, $O=\mathbb Z[\zeta]$, $E=\zeta-\zeta^2$,
$M=2EO$, $\tau=\varphi-1$ and $K_i=\sum_{j<i}\zeta^j$ for $0\le i<5$.
The star sends $\zeta$ to $\zeta^2$ and $\varphi$ to $-\tau$.
The residue in $O/EO=\mathbb F_5$ is label weight modulo five.
Indeed, setting $\zeta=1$ in the cyclotomic polynomial leaves five.
Changing an integral label by a constant vector has no effect in
either plane. Cyclic convolution multiplies both projections and
the weights. For $a\ne0$ in $O$, $|a||a^\star|\ge1$ because its
square is a positive integer. In Lean `norm_product` uses the two
conjugate squared norms from [ZoomScale](../../TDCSG/Walls/ZoomScale.lean).

Use the closed central patch of radius $2\rho<\sigma<r-\rho-R$
in the [strict word bound](walls-depth-window.md) at $r-\rho$.
Let $C$ be its length constant, $A=100(C+1)$ and $B=4A+12$.
For $N\ge A$ choose $k$ by
$$
 A\varphi^k\le N<A\varphi^{k+1},\qquad h=2E\tau^k .
$$
We have $hO=M$, $2\le |h|\varphi^k\le4$ and
$2\varphi^k\le|h^\star|\le4\varphi^k$. Thus
$2\le N|h|\le8A\le2B$. Take also $N\ge64A/(\sigma-2\rho)$
so $2\rho+8|h|\le\sigma$.

Normalize $X=(D_N(z)-z)/h$. Choose a vertex $\ell$ of the unit
one-sided set within $\varphi-1$ of $-(\zeta-1)(z+1)/h$, using
[rhomb coverage](../../TDCSG/Walls/RhombRadius.lean).
Its star norm is at most three. Put $p=(\zeta-1)(z+1)/h+\ell$.
Then `moving_witnesses` gives
$$
 \{0,1,2,3,4\}\cup\{K_i p:0\le i<5\}\subseteq X
 \subseteq\{K_i p+n:0\le i<5,\ n\in O,\ |n^\star|\le B\}.
$$
In particular $|p|\le2$. A collision of witnesses, even $p=0$, is allowed.

For the first inclusion write $hx=(\zeta^i-1)(z+1)+ha$ using
$i=0,a=j$ or $a=K_i\ell$. We have $|x|\le8$ and $|a^\star|\le12$.
The affine constant $b=\zeta^i-1+ha$ satisfies $|b|\le2\rho+8|h|$,
$|b^\star|\le2+48\varphi^k$. Its class places it in the orbit
of zero at $r-\rho$. The strict word realizing it has length at most
$C(\lceil50\varphi^k\rceil+1)\le N$. Disjointness of the five
zero-seed classes forces slope $\zeta^i$. Replay at $z$ increases
each active test distance by at most $\rho$ and gives $z+hx$.

Conversely delete idle letters. The affine constant still has form
$b=\zeta^i-1+ha$ with $|b^\star|\le2N$ by the active letters alone.
Thus $|h^\star||a^\star|\le2N+2$, so $|a^\star|\le4A$.
Take $n=a-K_i\ell$. No star map is applied to the seed.

## Why the finite test works

Suppose $X$ matches $t+dS$ within $\eta=1/(10^6B^2)$ on radius ten.
Here $S$ has a unit rhomb tiling and any two points belong together
to some four-window model. Both hypotheses are proved for the generic
and one-sided sets. Fix a vertex near zero. Relative to it all the
candidate differences are $da$ with $a\in O$, $|a^\star|\le4$, and
one common missing residue. The reference label has well-defined
weight modulo five, even if the common window varies with the pair.

Write $s=|d|$. The vertices near zero and one differ, so $s\le
4(1+2\eta)\le5$. Also $s\ge1/(1000B)$. Otherwise use coverage
within $s$ at $j/(20B)$ for $0\le j\le5$ and reverse-match each
vertex. After multiplication by $20B$ the six matches are within
$1/10$ of distinct integers. They are distinct and pairwise closer
than $1/(2B)$ before multiplication. Two must share one of the five
outer classes, contrary to the norm product bound.

A residual $dc$ with $|dc|\le38\eta$ and $|c^\star|\le21B$ vanishes,
since otherwise $s\le798B\eta$. Let $da,db$ denote differences
matching $1,p$ from our reference. Each has error at most $2\eta$.
For $j$ and $K_i p$ the corresponding differences equal $dja$ and
$dK_i b$ exactly. Indeed each residual is at most $10\eta$ and the
star bound is $4+4\cdot4=20$. Reducing gives $j[a]$ and $i[b]$.
Both sequences omit a residue, forcing $[a]=[b]=0$.

Take an actual incident edge $de$, $e=\pm\zeta^j$. Its far vertex
is within $s+\eta$ of zero. Reverse matching gives $K_i p+n$ with
$|n|\le14$. For $c=e-K_i b-na$ the physical residual is at most
$2(1+4+14)\eta$ and $|c^\star|\le1+16+4B\le21B$. Hence $c=0$,
contradicting $[e]\ne0$. This is `nine_site_test`.
For exact data the six small-scale probes are unnecessary.
In physical coordinates divide both sets by $h$ after subtracting $z$.
Radius $20B/N$ contains the normalized radius-ten test and the stated
error becomes at most $\eta$. The argument avoids a limit or any
assumption that the five physical classes stay separated.

## Larger seed region and a change of observer

The written extension covers **every** $0\le\rho<r-R$ around the
original seed. Choose $\rho<\sigma<r-R$ and a smaller positive
$\rho_0<\sigma$ with $3\rho_0<r-R$. By density of $M$ and compactness
choose finitely many $m\in M$ such that every seed in the closed
$\rho$-ball has $w=z+m$ in the open $\rho_0$-ball. Density also
follows by rounding in two nonparallel directions of $hO$ as $h\to0$.
The [translation lens](physics-single-seed.md) supplies words for
both signs of every $m$, valid whenever both ends lie in the
$\sigma$-ball. Bound their individual lengths by $L$.

Take $n=N-2L\ge\max(1,4L)$ large enough for the construction at $w$.
In radius $11|h|$ all translated endpoints remain in the lens for
large $N$, uniformly in the seed. For the centered sets there,
$$
 D_n(w)-w\ \subseteq\ D_N(z)-z\ \subseteq\ D_{n+4L}(w)-w .
$$
For the first inclusion follow the translation to $w$, the word,
then translate back. For the second prepend the opposite translation
and append its inverse. Restrict the middle normalized set to radius
eleven. It retains the nine sites and every possible reverse partner
for radius ten. In the outer estimate replace $2n+2$ by
$2(n+4L)+2\le6n$. This gives $|a^\star|\le6A$, so $B'=8A+12$
suffices. Since $N\le2n$, radius $40B'/N$ and error
$2/(10^6(B')^2N)$ suffice.

If an arbitrary seed $z$ reaches a fixed smaller-core point $w$
in $L$ letters, instead observe at **$w$**. Then
$D_{N-L}(w)\subseteq D_N(z)\subseteq D_{N+L}(w)$ globally,
using the inverse path. The same estimates apply for $n=N-L\ge2L$.
This argument alone says nothing about a crop centered at the old seed.

## A missing enlarged pair at zero

Use $b_j=(\zeta^2-1)\tau^{3j}$. Since $\tau^3=1+2(\tau-1)$ and
$\zeta^2-1\in EO$, this is in $\zeta^2-1+M$. It tends to zero,
hence belongs to the supercritical orbit eventually
(`eventually_diagonal`). In contrast, modulo $2O$,
$$
 \varphi^4 b_j\equiv\varphi b_j\equiv\zeta .
$$
Use $\varphi=-\zeta^2-\zeta^3$ and $\varphi^4=3\varphi+2$.
Every orbit difference at zero reduces to a difference of two
fifth roots. A singleton cannot occur since its difference with
such a pair has odd weight and at least one unused coordinate.
The only binary relation is the all-ones vector. For example at
$r\ge1$ two inverse left turns give $b_0=\zeta^2-1$.
Even this pair has both enlargements forbidden at every radius.

For $b=b_j\in D_N(0)$ every proposed enlarged difference has
residual $c=y-x-\varphi^4 b\ne0$. Each of $x,y,b$ has star norm at
most $2N$, hence $|c^\star|\le5N$. Thus $5N|c|\ge1$
(`forbidden_margin`). At fixed $r>R$ use the central patch length
constant $C$ at zero. Choose $j$ maximal with
$\varphi^{3j}\le N/(4(C+1))$. For large $N$, $b_j$ is in the patch,
$|b_j^\star|\le2\varphi^{3j}$ and
$C(\lceil2\varphi^{3j}\rceil+1)\le N$. Maximality gives both
bounds of order $1/N$ for its physical length.

### Keeping inflation inside the crop

The general existence of inflation centers has precedents in
[Cotfas on Penrose self-similarities](https://arxiv.org/abs/math-ph/0403062)
and [Penrose-type tilings](https://arxiv.org/abs/0710.3845).
Here the particular translation bound and the handling of ties
matter. Write $F=\varphi^4$, $T=F^\star=\tau^4\le3/20$ and
$v=FE$. For any two targets $t,w$ find $a\in EO$ with
$|a-t|\le9$, $|a^\star-w|\le49/100$. First take $a_0\in EO$
with star within $1/400$ of $w+v^\star/3$ by
[internal density](../../TDCSG/Walls/StarCodeLens.lean).
Then pick a vertex $y$ of the generic shift $1/3$ within $5/8$
of $(t-a_0)/v$. Put $a=a_0+vy$. Use $|v|\le14$,
$|v^\star|\le3/10$ and $|y^\star+1/3|\le13/8$.

For internal shift $u$ take $w=(T-1)u$. For all shifts $u'$ within
$1/100$ of $u$, every accepted $x$ satisfies
$$
 |(a+Fx)^\star+u'|\le49/100+(3/20)(13/8)+(23/20)/100
 <3/4<\varphi/2.
$$
Thus the result is strictly inside the same layer, since $F\equiv1$
modulo $EO$. This proves `inflate_window` and `inflate_side` with
one translation for all vertices, including singular ties.

For $p,q$ in a similarity of scale $s$, $s\le4|q-p|$ for distinct
vertices. Target the translation fixing the first vertex under
inflation. Both enlarged points lie within $(36+7)|q-p|$ of $p$.
For a coincident pair simply reuse that vertex. If the matches of
$0,b$ have error $\eta\le1/(100N)$, both enlarged points lie within
$43|b|+87\eta\le45|b|$ since $2N|b|\ge1$.
Their reverse matches yield $|c|\le2(1+F)\eta\le16\eta$,
impossible. This is `pair_test`. If a third noisy photograph is
compared to both sets, add the two error allowances and enlarge
the intermediate crop by the first matching error in each direction.

## Pair frequencies in an infinite zoom

Use the [golden zoom hypotheses](walls-depth-decagon.md#golden-zoom-and-a-density-constant)
at a left-continuity radius, preserving the five affine classes.
Let $W=\lambda K_r$ and $V=\operatorname{covol}(\Lambda_M)$.
Count ordered pairs at vector $h$ per unit physical area in expanding
disks. This limit concerns an infinite zoom, not one finite-depth
cloud. For $h\notin EO$ the answer is zero. For $h\in EO$ it is
$$
 \gamma(h)=\frac{|W\cap(W-h^\star)|}{V}
 \begin{cases}
 5 & h\equiv0\pmod{2O},\\
 2 & h\equiv\zeta^i+\zeta^j\pmod{2O},\ i\ne j,\\
 0 & h\equiv\zeta^i\pmod{2O}.
 \end{cases}
$$
Indeed $EO\cap2O=M$ by coprimality. The sixteen binary classes are
zero, ten unordered pairs and five singletons. Each allowed ordered
class pair gives one coset with the intersection window. Apply the
fundamental-cell count in the linked proof. Arbitrary choices on
either window boundary change a zero-density set. Requiring both
ends in the disk only loses a fixed-width rim of zero relative area.
On bounded displacement sets both projections are bounded, so only
finitely many candidates occur. This proves convergence of the
point measures against compactly supported continuous functions.
The calculation is an instance of the window covariogram method of
[Baake and Grimm](https://arxiv.org/abs/math/0610411).

For $h=(\zeta^2-1)\varphi^{6j}$, $h^\star\to0$ and
$\varphi^6\equiv1\pmod{2O}$. Hence $\gamma(h)>0$ for large $j$
while $\gamma(Fh)=0$. For the four-window models, the same counting
proof applies with each ordered pair of layers and its own window
intersection. Inflation injects the pairs in a disk of radius $L$
into those in a disk of radius $FL+O(1)$, hence
$\gamma(Fh)\ge F^{-2}\gamma(h)$. The inequality is invariant under
similarities. The two families therefore differ already in their
unweighted vector autocorrelations.

At a dual lattice vector $(k,k')$ of $\Lambda_M$ the finite class
sum has squared modulus $25,9$ or $1$. Indeed the phase
$\exp(2\pi i(k\cdot x+k'\cdot x^\star))$ on $EO$ descends to
$EO/M\simeq O/2O$. Transfer this character to $O/2O$ by reduction modulo $2O$.
On the five root residues there its signs have product one.
The offset of each affine class reduces to $\zeta^i-1$, so the sign of
the residue of $-1$ factors out of the class sum. The remaining
sum is $5,1$ or $-3$ for zero, two or four negative signs.
This finite factor alone does not determine a diffraction peak.
For the normalized disk average of $\exp(-2\pi i k\cdot x)$,
split by class, factor out the conjugate class sign and average
$\exp(2\pi i k'\cdot x^\star)$ over $W$ with divisor $V$.
The same cell count proves this by approximating the continuous
weight uniformly on $W$ by step functions on small rectangles.
The window integral can vanish. This computes amplitudes at the
indicated vectors without asserting a spectral decomposition.
