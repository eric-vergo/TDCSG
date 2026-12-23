# Drift, return spacing and folded potentials

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Written proofs outside Lean. Fix a matching order admitting an infinite
group, put $R=r_c(n)$, $q=\exp(-2\pi i/n)$ and
$[\mathbb Q(q):\mathbb Q]=2m$. We use the
[switch graph](strict-bridges.md) on $(z,c)$ with $c=\pm1$ and
$|z|\le R$. An edge changes $c$ to $-c$ and adds $2cw$ to $z$, for
$w$ a power of $q$. A path law is a shift-invariant Borel probability
measure on two-sided walks, recording positions, layers and edge choices.
All displacements belong to $\Lambda=2\mathbb Z[q]$.

* At every unresolved order, the root distribution of any path law
  supported on injective walks gives zero mass to every set of
  $\sigma$-finite Hausdorff measure in dimension $1/(m-1)$. This strengthens
  the [size bound for minimal sets](planar-core.md), including the conclusion
  about infinite projections.
* For any additive height the least possible error in the
  [folded potential equation](folded-potentials.md), interpreted as an
  infimum, equals half the maximum average switch drift. The infimum is
  unchanged if only polynomials are allowed.
* If all injective path laws have zero drift, both
  [power bounds on the frame thresholds](polynomial-convergence.md)
  improve to strict asymptotic comparisons.
* In the [open parts](planar-forest.md) of a hypothetical transcendental
  critical system, there are only countably many possible hyperplanes
  of independent heights with a common positive-area set of positive
  conformal densities. Each gives a subgroup of rank at most three
  controlling returns to a positive-area compact set.

## Return spacing at the norm exponent

Let $m\ge3$ and $a=1/(m-1)$. We prove a slightly more general assertion.
Use a compact set of positions in $\mathbb C$, a finite set of layers and
a finite step alphabet in $\mathbb Z[q]$. Suppose that a path law $\mu$
gives full measure to walks without repetitions of a position-layer pair.
Write $\nu$ for the law of the position at index zero. Then
$$
 \nu(A)=0\qquad\text{if }A\text{ has }\sigma\text{-finite }\mathcal H^a\text{ measure}.
 \tag{1}
$$
We use outer measure if necessary. In particular even a countable cover
of the support by sets of finite $\mathcal H^a$ measure is impossible.

Choose one embedding $\sigma_j$ of $\mathbb Q(q)$ from each conjugate
pair, with $\sigma_1$ the physical embedding. For a nonzero step sum $v$
of at most $L$ terms the norm gives
$$
 1\le |v|\prod_{j=2}^m|\sigma_j v|,\qquad
 |\sigma_j v|\le BL
 \tag{2}
$$
for a constant $B\ge1$. The first inequality holds for any nonzero
algebraic integer in the field.

By the pointwise ergodic theorem applied to the finitely many conjugates
of the step function, on a set of full measure
$$
 \frac{\sigma_j(z_k-z_0)}k\longrightarrow b_j
 \quad(2\le j\le m).
$$
The limits can depend on the walk. By Egorov's theorem take a measurable
set $E$ of injective walks of measure arbitrarily close to one where all
convergences are uniform. Fix a single layer and let $\nu_E$ denote the
position measure restricted to walks in $E$ rooted on this layer, without
renormalizing.

Fix $D>0$. For any walk in $E$, consider all returns to the root layer
with $0<k\le D r^{-a}$ and $|z_k-z_0|\le2r$. For all sufficiently
small $r$, uniformly over these walks, the displacements of any two
such returns are rational multiples of one another.

Indeed, put $T=r^{-a}$ and let $v$ be any of these displacements.
Injectivity and (2) give
$$
 k\gg T,\quad |v|\asymp r,\quad |\sigma_j v|\asymp T\quad(2\le j\le m),
$$
where the constants may depend on $D$ and the alphabet. The lower
bounds follow by using the upper bounds on every other factor in (2).
For two such displacements $v,v'$ the ratio $v'/v$ belongs to a fixed
finite set. All its conjugates are bounded and its denominator can be
cleared by $|N(v)|$, a bounded positive integer by the same estimates.
There are finitely many algebraic integers of bounded degree with all
conjugates bounded, by the coefficient bounds on their monic polynomials.

If the claim fails along $r\downarrow0$, pass to a subsequence with
a fixed nonrational ratio $u=v'/v$ and $k'/k\to t>0$. Uniform convergence
on $E$ and the lower bounds give
$$
 \sigma_j u=t\qquad(2\le j\le m).
$$
In fact the two step averages on each walk approach the same $b_j$
with vanishing error, and the denominator average stays away from zero.
The conjugate embeddings also take the value $t$, as it is real. Thus
$2m-2>m$ embeddings agree on $u$. Any given value can occur only
$2m/[\mathbb Q(u):\mathbb Q]$ times, by extension of embeddings in
characteristic zero. This proves the claim, including for composite $m$.

Now count times $0\le i\le\lfloor DT\rfloor$ at which the shifted walk
belongs to $E$, is rooted on the specified layer, and has position in a
given ball of radius $r$. If there are $l\ge2$ such times, start at the
first of them. The other displacements are rational multiples of one
another. The subgroup they generate is cyclic, say $\mathbb Z p$ with
$p\in\mathbb Z[q]$. Among the $l$ distinct integer coefficients,
including zero, one has absolute value at least $(l-1)/2$. Hence
$$
 |p|\le \frac{4r}{l-1},\qquad
 |\sigma_j p|\le \frac{2BDT}{l-1}\quad(2\le j\le m).
$$
Applying (2) to $p$ yields $(l-1)^m\le4(2BD)^{m-1}$. This is a bound
on the count along *any* walk, since only the shift to its first counted
time needs to be in $E$. Taking expectations by stationarity gives
$$
 \limsup_{r\downarrow0}\sup_x \frac{\nu_E(B(x,r))}{r^a}
 \le D^{-1}+C D^{-1/m}
$$
with $C$ independent of $D$. Let $D$ tend to infinity. Covering a
set of finite $\mathcal H^a$ measure by sets of small diameter, each
contained in a ball of comparable radius, now gives zero $\nu_E$ mass.
The same holds for countable unions. Sum over layers and let $\mu(E)$
approach one. This proves (1) without assuming nonzero drift or
ergodicity.

### Applications to compact sets of positions

A simple infinite ray on a compact set with finite step alphabet supplies
such a law. Average its forward shifts, pass to a weak limit and take
the two-sided stationary extension, or center finite blocks at uniformly
chosen indices of longer and longer prefixes. The fraction within any
fixed distance of a prefix end tends to zero. Injectivity is preserved
because a repetition on a fixed finite block is determined by the
discrete layers and steps.

Thus every patch in [Theorem 3 of the smooth patch note](planar-core.md#a-size-bound-without-any-curve-hypothesis)
has non-$\sigma$-finite $\mathcal H^a$ measure, and so does each of its
stated projections when there is no finite line cover. Indeed the proof
there puts a simple ray in the closure of a smaller patch, or in its
projection after identifying equal images and taking a simple ray in
the resulting graph. For a projection $P(z)=\operatorname{Im}(\bar u z)$
with $u\in\mathbb Z[q]$, multiply by $2i$ so that the increments are
$\bar u v-u\bar v\in\mathbb Z[q]$. These scalings preserve
$\sigma$-finiteness. This application uses a law of the projected simple
ray. The projection of the original law need not be supported on simple
walks.

## The best folded potential error

Let $h:\mathbb Z[q]\to\mathbb R$ be additive. Define
$$
 b(h)=\max_\mu \int h(z_1-z_0)\,d\mu
$$
over path laws supported on injective walks at $R$. Such laws exist by
attainment and the ray construction. The injective walks form a compact
shift-invariant set by the discrete repetition test, and the integrand
is a function of the edge symbol. Compactness of invariant probabilities
gives the maximum. Reversing walks shows $b(h)\ge0$.

For $s\ge R$ set
$$
 e_s(F)=\max_{w}\ \sup_{|x|,|w-x|\le s/2}
   |F(x)+F(w-x)-h(w)| ,
$$
with $w$ ranging over powers of $q$. Then
$$
 \boxed{\displaystyle
 \inf_{F\ \mathrm{bounded\ on}\ |x|\le R/2} e_R(F)
   =\inf_{F\in\mathbb R[X,Y]} e_R(F)=\tfrac12 b(h).}
 \tag{3}
$$
Here $X,Y$ stand for the two real coordinates of $x$.

In fact a polynomial can achieve any error bound strictly above $b(h)/2$
on some slightly enlarged disk. At prime order the unit weight
$1_{w=1}$ has the same infimum as the additive weight
$h(q^j)=1_{q^j=1}-1/n$, since adding a constant to the weight adds half
that constant to a potential. This $h$ exists because the prime
cyclotomic polynomial gives the only rational relation up to multiples.

### Finite path gains

The maximal $h$-gain divided by length on paths of length $k$ at $R$
tends to $b(h)$, even allowing repetitions. For the lower bound integrate
along a maximizing law. For the upper bound, if gains exceed
$(b(h)+\epsilon)k$ along unbounded lengths, delete loops, preserving
total displacement. The remaining lengths still tend to infinity by
bounded gains per step. Centering at uniformly chosen indices and passing
to a limit gives an injective path law with average gain at least
$b(h)+\epsilon$, impossible.

Fix $\gamma>b(h)$. Choose $L$ so every length-$L$ path gains at most
$\gamma L$ in absolute value, using reversal. This still holds on some
enlarged disk of radius $s>R$. There are finitely many length-$L$ step
patterns, and any one possible at radii decreasing to $R$ is possible at
$R$ by compactness. This reasoning even allows sufficiently small errors
in each position increment, when the gain is computed from the prescribed
steps and the layers are exact.

For a state $u$ at $s$ put
$$
 P(u)=\sup_{\pi\ \mathrm{from}\ u}
   \big(-h(d_\pi)-\gamma |\pi|\big),
$$
where $d_\pi$ is total displacement and $|\pi|$ is length. One can
drop terminal blocks of length $L$ without lowering the expression.
Thus $P$ is a bounded Borel function, a finite maximum over admissible
patterns of length less than $L$, including the empty path. Prepending
an edge and using its inverse gives
$$
 |P(z+2cw,-c)-P(z,c)-2c h(w)|\le\gamma. \tag{4}
$$

### Passing between coordinates

For every bounded $F$ the function $P(z,c)=-2cF(-cz/2)$ satisfies
(4) at $R$ with $\gamma=2e_R(F)$. Telescope over paths and use the
finite path gain limit. This gives the lower bound in (3) without
measurability of $F$.

Conversely take $P$ constructed at $s$. Convolve both layers in $z$
with the same continuous nonnegative kernel of integral one supported
in the disk of radius $(s-R)/3$, extending $P$ by zero outside $s$.
On the disk of radius $t=(s+R)/2$ the resulting continuous functions
still satisfy (4), since each common translation of an edge in the
convolution lies in the disk of radius $s$. Denote them by $Q$ and put
$$
 F(x)=\tfrac14\big(Q(2x,-1)-Q(-2x,1)\big).
$$
Apply (4) for both $c$ at $z=-2cx$. The target has position $2c(w-x)$,
so $e_t(F)\le\gamma/2$. Uniform polynomial approximation on the closed
disk, with arbitrarily small error, proves (3) and the enlargement claim.

### A maximizing law with no shorter strict connections

When $b(h)>0$ one can choose a maximizing law whose support consists
of walks with the following property. Between the ends of any finite
segment, no shorter path using only positions of norm less than $R$
exists. Take long paths of nearly maximal gain per step and replace
each by a shortest path with the same endpoints. Their lengths still
tend to infinity and their limiting gain per step is $b(h)$ by the
finite path bound. A stationary limit of their centered blocks gives
the law. A shorter strict path between two segment endpoints would
persist for nearby segments of the same step pattern by common
translation. This open condition has zero limiting mass.

## Zero drift and the frame thresholds

Suppose $b(h)=0$ for every additive $h$. Equivalently all invariant
injective path laws have zero average for every conjugate displacement.
For this equivalence use the real and imaginary parts of the embeddings,
which span the real dual by the invertibility of the embedding matrix
of a number field. Let $f_k$ be the least radius for $k+2$ reachable
affine frames and $p=4(m-1)$. Then
$$
 k^p(R-f_k)\longrightarrow\infty,\qquad
 k^{1/p}(R-f_k)\longrightarrow0. \tag{5}
$$

Indeed all conjugate displacements are $o(N)$ uniformly on paths of
length at most $N$, even on approximate paths whose maximal per-step
position error tends to zero with $N$. Here positions lie in the closed
radius-$R$ disk, and we sum the prescribed steps. Apply the length-$L$
bound above for each real and imaginary part, with arbitrarily small
$\gamma$, splitting off a remainder of length less than $L$.

In the [overlapping windows argument](thin-annulus.md#overlapping-windows-along-a-critical-walk),
differences within a window of length $12(k+2)$ therefore have a common
bound $H_k=o(k)$ on all conjugates, with $H_k\ge1$. The same circle
argument gives
$$
 1\le48 B^2(R^2-f_k^2)(6H_k^4)^{m-1}
$$
for any fixed $B\ge R$. This proves the first limit.

For the other limit, take the [cell quotient of a subcritical component](polynomial-convergence.md#short-generators)
at radius $r<R$, writing $\eta=(R-r)/B$. The number of available
cells is $M\asymp\eta^{-2}$, with the layer recorded. Each short
period there is a sum of at most $M$ prescribed steps on an approximate
path with maximal per-step error $O(\eta)$. Use the actual source of
each edge occurrence as the next position, closing up at the initial
source. Its discrepancy from the preceding target is bounded by the
cell diameter. Thus every conjugate of every short period is bounded by
a common $T=o(M)$ with $T\ge1$. In the [cell count](polynomial-convergence.md#counting-states)
replace $2M$ in the conjugate bound by $T$ and $8M^2$ by $2T^2$.
The rank-zero, rank-one and rank-two counts are respectively
$$
 O(M),\quad O(M(1+\eta T^{m-1})),\quad O(M\eta^2 T^{2(m-1)}).
$$
All are $o(\eta^{-p})$. At $r=f_k<R$ a switch component has at least
$(k+2)/n$ states by the [frame count](polynomial-convergence.md#from-components-to-frames).
As $f_k\to R$, this proves the second limit.

## Which heights can have common positive densities?

Use the hypotheses and notation of [the open-part argument](planar-forest.md).
In particular $P$ is a bounded open part with dense strict components,
$H$ is its return displacement group of rank $d\ge4$, and the corrected
displacement from $x$ to $y$ is $v=y-x+a_i-a_j\in H$ for their
connected patches $P_i,P_j$. Write $H_{\mathbb R}=H\otimes\mathbb R$,
and let $p:H_{\mathbb R}\to\mathbb R^2$ be linear extension of physical
position. On $H$ this map is injective.

Suppose the two physical coordinates and $d-3$ further independent
heights $h_i$ have positive conformal densities on a common set of
positive area. Write
$$
 F=(p,h_1,\ldots,h_{d-3}):H_{\mathbb R}\to\mathbb R^{d-1}.
$$
Then there exists a rational subspace $V\subset H_{\mathbb R}$, meaning
one spanned by elements of $H$, of dimension two or three, with
$$
 \ker F=V\cap\ker p. \tag{6}
$$
Consequently the span of the heights, the annihilator of $\ker F$,
is one of a countable list of hyperplanes specified by $H$ and $p$ alone.
Moreover there is a positive-area compact set $A$ in a single patch
such that **all** displacements of paths between points of $A$ lie in
$H\cap V$. This subgroup has an integer height proper jointly with
planar norm.

### A compact graph of logarithms

Use the [density identities](planar-forest.md#the-exceptional-heights-for-area),
discarding the saturated null sets where they may fail. Also discard all
$\Lambda$-translates of the boundary circle, a countable union of null
sets. Every closed switch path from a remaining position is strict. Take
a compact positive-area subset $A$ in a single patch on which the logarithms of
the $d-3$ densities $f_i$ are finite and continuous as functions on
$A$, by Lusin's theorem. Put
$$
 D(x)=(x,\log f_1(x),\ldots,\log f_{d-3}(x)),\qquad G=D(A).
$$
For every strict path between points $x,y\in A$, its displacement $v$
satisfies $D(y)-D(x)=F(v)$.

Choose an integer height $g:H\to\mathbb Z$ onto and independent of
the components of $F$, by taking a suitable coordinate in a lattice
basis. Then $L=F(\ker(g|_H))$ is a full lattice in $\mathbb R^{d-1}$
since $(F,g)$ is invertible over $\mathbb R$. Choose $u\in H$ with
$g(u)=1$ and put $\theta=F(u)$. On the torus
$\mathbb T=\mathbb R^{d-1}/L$, with quotient map $\pi$, we have
$$
 \pi D(y)=\pi D(x)+g(v)\pi\theta. \tag{7}
$$

There are finite subcritical components $C$ in $P$ with $|C|\to\infty$
and $|C\cap A|\ge\alpha |C|$ for some $\alpha>0$. Indeed take radii
increasing to $R$. The components meeting $A$ become uniformly large
by compactness and persistence of arbitrarily many strict paths with
distinct ends from each root. At each such radius average $1_A$ over
each finite component. The integral stays $|A|$ by the finite translation
argument in [the height drift construction](planar-forest.md#a-consequence-in-the-case-of-d-3-further-heights),
so $\alpha=|A|/(2|P|)$ suffices.

For $x\in C\cap A$ take the displacements $v$ to every $y\in C\cap A$.
They have $|g(v)|\le B_0|C|$ for a fixed positive integer $B_0$, since
a simple path in $C$ suffices and the corrected steps have finitely many
possibilities. At any one value of $g(v)$ there are at most $N$ choices
for $v$, uniformly, since $F(v)\in G-G$ is bounded and $(F,g)$ is
invertible on lattice coordinates. Equivalently compare two choices at
the same height and bound their difference using $G-G$. By (7) a fixed
positive fraction of the integers $|k|\le B_0|C|$ therefore satisfy
$$
 \pi D(x)+k\pi\theta\in\pi G. \tag{8}
$$

### The torus rotation

Use lattice coordinates $L=\mathbb Z^{d-1}$ and let $W$ be the common
kernel of the integer linear forms $l$ with $l(\theta)\in\mathbb Q$.
It is rational, and $\theta\in W+\mathbb Q^{d-1}$ by solving the
finitely many equations for a basis of these forms. Write
$\theta=w+b$ with $w\in W$, $b$ rational. We have $\dim W\ge1$.
Otherwise some nonzero multiple of $\theta$ belongs to $L$, giving
a nonzero element of $H$ in $\ker F$, contrary to injectivity of $p$
on $H$.

The averages of $k\pi\theta$ over centered integer intervals of
increasing length converge in distribution to an average of uniform
probabilities on finitely many translates of $\pi W$. To see this,
split into residue classes modulo a denominator of $b$. On each class
the $W$-part is uniform in the limit on $W/(W\cap L)$. Indeed every
integer character nonconstant there has $l(w)$ irrational by definition
of $W$, so its averages tend to zero by geometric summation. The
constant characters and uniform approximation by trigonometric
polynomials give the assertion.

Pass to a subsequence with $D(x)$ converging in $G$. The translated
empirical distributions in (8) consequently have a weak limit of the
same form with the extra fixed translation. Since $\pi G$ is closed,
(8) gives positive mass there. Lifting from the torus, some translate
of $W$ meets $G$ in positive $\dim W$-dimensional volume, since only
countably many lattice translates are involved. Projection to the first
two physical coordinates must be injective on $W$. Otherwise every
fiber in this affine space would have positive dimension and meet the
graph in at most one point, contradicting Fubini's theorem. In particular
$1\le\dim W\le2$.

Return to the original coordinates and set $V=F^{-1}(W)$. This space
has dimension $1+\dim W$. It is rational since the images under $F$
of a basis of $H$ consisting of a basis of $\ker(g|_H)$ and $u$ are
rational modulo $W$ in the lattice coordinates above. More explicitly,
linear equations for $W$ with integer coefficients in those coordinates
pull back to rational equations on that basis. Injectivity of physical
projection on $W$ proves (6). The image of $H$ under the pulled-back
equations is discrete by clearing denominators. Boundedness of $F(v)$
for $v$ between points of $A$ thus leaves finitely many cosets of
$H\cap V$. In fact shrink $A$ to a positive-area compact subset on
which the diameter of $D(A)$ is sufficiently small, using continuity
and a finite closed cover. All values of the equations on $F(v)$ then
lie too close to zero to be nonzero. Thus every return displacement
between points of the smaller set belongs to $H\cap V$. On $V$ the map
$(p,g)$ is injective by (6), proving the properness claim.

## Scope

The compact graph argument controls the coset at returns to $A$. It
gives no bound on intervening excursions. A uniform length bound between
successive visits along one infinite simple path would give finitely
many cosets along the entire path, implying algebraicity by
[strip persistence](strip-persistence.md). Positive frequency by itself
does not supply that bound. Neither (1) nor (3) excludes a singular
law on a set with empty interior. These results leave algebraicity at
the unresolved orders open.
