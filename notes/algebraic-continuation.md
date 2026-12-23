# Algebraic continuation of two disk rotations

Eric Vergo and OpenAI GPT-6.3 Astra

**Abstract.** A product of rotations gives an isometry of the plane. Where
can one execute that isometry while respecting a disk constraint at every
step? For equal orders $n=5$ or $n\ge7$, we prove that legal local motions
extend across connected endpoint overlaps precisely up to $\sec(\pi/n)$
and strictly above the universal infinitude radius. Between these ranges
the identity theorem for analytic invariants yields more symmetries than
the moves realize. We determine the resulting analytic hull, including
the exact affine label of every arrow. At the fivefold upper endpoint,
eight points account for the entire discrepancy. We also study the cost of
a prescribed motion, construct disk systems in which the infimum is missed,
and distinguish transport by rotations from continuation of analytic germs.

## 1. Three actions and the main theorems

Write $L=-1$, $M=1$, $q=\exp(-2\pi i/n)$ and

$$
 A(z)=L+q(z-L),\qquad B(z)=M+q(z-M).
$$

Let $\Omega_r$ and $K_r$ be the unions of the open and closed radius-$r$
disks about $L,M$, respectively. Assume $r>0$. Execute words from left to
right, allowing inverse letters. Use $G_w$ for the global affine function
of a word and $\Gamma=\langle A,B\rangle$ for the group of these functions.
A letter may be executed when its input belongs to its own disk. Call the
word *strict* for open tests and *active* for closed tests. A strict word
is active at some smaller positive radius, by finiteness.

[Hearn, Kretschmer, Rokicki, Streeter and Vergo](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf)
study permutations which fix everything outside the chosen closed disk.
Erasing inactive letters along a trajectory preserves its endpoint.
Here we also prescribe the global function of the letters actually executed.
Even an endpoint equal to the source can carry a nontrivial rotation.

For $g\in\Gamma$, the following three source domains on $\Omega_r$ describe
the distinction.

1. The **ambient** domain is $E_g=\Omega_r\cap g^{-1}\Omega_r$.
2. The **strict** domain $D_g$ consists of seeds admitting *some* strict
   word $w$ with $G_w=g$. Retain the label $g$ when changing words.
3. The **analytic hull** $H_g$ is generated from the strict domains by
   composition, inversion and the following extension rule. A connected
   open subset of $E_g$ meeting $H_g$ lies in $H_g$.

Throughout, a closed orbit means an orbit computed with closed disk
tests. Its topological closure is a separate operation.

We call the study of extending a fixed label by changing its word
*algebraic continuation*. This terminology is local to this account.
All three actions allow the empty word. When working on the whole plane
we include the identity everywhere. Unrepresented functions have empty
domains. Write $C_g$ for the closed-test analogue of $D_g$ on the plane.

The arrows $(g,x)$ with $x\in D_g$ form a groupoid, meaning that one can
compose arrows with matching endpoints and reverse any arrow. The source
domains are open. This is a partial group action in the sense of
[Abadie, §2](https://arxiv.org/pdf/math/0007109). Two Euclidean motions
agreeing near a point coincide globally, so the label records precisely
the germ of the local motion. See the [literature discussion](continuation-literature.md)
for the pseudogroup interpretation and its relation to completeness.

**Theorem 1 (extension).** Suppose $n=5$ or $n\ge7$. Put
$\alpha=\sec(\pi/n)$ and let $T$ be the least positive radius at which
every seed of $K_r$ has infinite closed orbit. The following are equivalent.

1. **Fullness.** For each $g$, $D_g$ fills every component of $E_g$ that it meets.
2. **Completeness.** For every $x,y\in\Omega_r$ there are neighborhoods
   $U,V$ of $x,y$ in $\Omega_r$ such that, simultaneously for all labels,
   $z\in U\cap D_g$ and $gz\in V$ imply $U\subseteq D_g$.
3. $0<r\le\alpha$ or $r>T$.

**Theorem 2 (exact domains).** Suppose $n=5$ or $n\ge7$.
For every $g\in\Gamma$ other than the identity,

$$
\begin{aligned}
r>\alpha &\implies H_g=E_g,\\
r>T &\implies D_g=E_g,\qquad C_g=K_r\cap g^{-1}K_r .
\end{aligned}
$$

For $r\le\alpha$ the hull coincides with the strict action. For
$r>\alpha$, every invariant real analytic function on $\Omega_r$ with
values in a real normed space is constant. This includes holomorphic
functions and, by real analyticity, real-valued harmonic functions.

The formal statements are [`full_iff` and `complete_iff`](../TDCSG/Continuation/FullClassification.lean),
[`hull_iff`](../TDCSG/Continuation/AnalyticHullExact.lean),
[the endpoint theorems](../TDCSG/Continuation/AttainmentExact.lean)
and [analytic rigidity](../TDCSG/Continuation/AnalyticRigidity.lean).
We use the [supercritical orbit theorems](supercritical-radii.md),
including $T\ge2$ and universal closed density at radii strictly above $T$.

**Theorem 3 (the fivefold endpoint).** For $n=5$ set

$$
 \varphi=(1+\sqrt5)/2,\quad R=\sqrt{3+\varphi},\quad
 S=2\sqrt{4-\sqrt5}=T,\quad Q=i\tan(\pi/5).
$$

Let $N=\{\pm A^j Q:0\le j<5\}$. At $r=S$ the closed formula in
Theorem 2 holds. For every represented nonidentity label,

$$
 x\in D_g \iff x,gx\in\Omega_S\ \text{ and }\ (x\in N\iff gx\in N).
$$

The eight points of $N$ form one strict orbit. Every other open seed has
strict orbit dense in $K_S$. Every seed of $K_S$ has dense closed orbit.
See [`five_strictDomain_iff`](../TDCSG/Continuation/FiveExact.lean)
and [`five_exceptional_set`](../TDCSG/Continuation/Five.lean).

The table gives the fivefold regimes. Density means density in $K_r$.
The lower-range existence of nonconstant holomorphic invariants uses
the [written quotient argument](proofs/analytic-radius.md), distinct
from the formal proof of constancy above $\alpha$.

| Radius, with $\alpha=\sqrt5-1$ | Strict action on $\Omega_r$ | Closed orbits in $K_r$ | Analytic invariants |
|---|---|---|---|
| $0<r\le\alpha$ | Full, at most two blocks suffice | All finite | Nonconstant examples |
| $\alpha<r<R$ | Incomplete, all orbits finite | All finite | Constant |
| $R\le r<S$ | Incomplete, no dense orbit | Infinite at zero, finite on an open ball | Constant |
| $r=S$ | Incomplete, exactly $N$ fails density | All dense | Constant |
| $r>S$ | Full, all orbits dense | All dense | Constant |

The [critical radius theorem](../TDCSG/CriticalRadius/Five.lean)
concerns the first infinite closed orbit. At $R$ the strict orbit is a
union of finite orbits at smaller radii. Finiteness of each member of
that union alone gives no bound on the union.

## 2. The infimal radius

For $w=(l_1,\ldots,l_m)$ set $x_0=x$, $x_i=l_i(x_{i-1})$ and write $c_i$
for the center of $l_i$. Define

$$
 C_w(x)=\max\bigl(\{0\}\cup\{|x_{i-1}-c_i|:1\le i\le m\}\bigr),\quad
 \rho_g(x)=\inf_{G_w=g} C_w(x),\quad
 d(x,y)=\inf_{G_w(x)=y} C_w(x).
$$

An empty infimum is infinite. A prefix is an isometry, so its test pulls
back to a disk and the domain of one word is convex. Each test distance is
1-Lipschitz in the seed. Taking a maximum and then an infimum over the same
words at both seeds proves the same bound for finite $\rho_g$. Reversal
preserves each test distance and concatenation takes the larger cost, giving

$$
 \rho_{g^{-1}}(gx)=\rho_g(x),\qquad
 \rho_{f\circ g}(x)\le\max\{\rho_g(x),\rho_f(gx)\}.
$$

The endpoint function $d$ is an extended ultrametric. Reversal gives
symmetry, concatenation gives the strong triangle inequality, and a first
step moving $x$ costs at least the smallest positive distance to a center.
Hence its open balls are exactly strict orbits. See the [cost calculus](proofs/continuation-radii.md)
and [endpoint formalization](../TDCSG/Continuation/RadiusEndpoint.lean).

We have $x\in D_g\iff\rho_g(x)<r$. The inequality $\rho_g(x)\le r$ says
that every larger radius admits a witness. At equality, membership in
$C_g$ requires attainment. If the closed orbit at $r$ is finite, take
the smallest positive excess over $r$ among all distances from its points
to the two centers. With no positive excess any positive gap works.
Increasing $r$ by less than this gap allows no first new step. Thus if either
infimum is $r$, it is attained.
[Attainment](../TDCSG/Continuation/Attainment.lean) formalizes the
argument for labels. The endpoint conclusion follows by the same gap.
At the other extreme Theorems 2 and 3 give closed witnesses by passing
the two endpoint inequalities to the limit. For endpoint cost, a witness
at any larger radius supplies a represented label taking $x$ to $y$.
Consequently a fivefold failure of attainment would require an **infinite
closed orbit at a radius in $[R,S)$**.

A single nonempty word works on an open ball $B(x,h)$ of radius $h>0$
at closed radius $r$ exactly when $C_w(x)\le r-h$. Each prefix maps that
ball onto a ball of the same size. For a nonidentity $g$ the supremum of
possible sizes, adjoining zero, is $\max(0,r-\rho_g(x))$. A positive
supremum is realized exactly when the infimum is attained. Allowing the
word to vary can strictly increase the size. For $n=5$, $g=A$, $x=0$ and
$r\ge4$, the first test forces $h\le r-1$ and $A$ attains it. On the
closed ball of radius $r-1$ the only possible left contact is the real
point $r-1$. It and its image lie strictly in the right disk, using
$\cos(2\pi/5)>1/4$. Theorem 2 and compactness enlarge the ball inside
$D_A$. See [`fifth_switching_gain_of_four_le`](../TDCSG/Continuation/AttainmentExact.lean).

## 3. Small radii and the meaning of completeness

A relatively open subset of $E_g$ fills each component it meets exactly
when it is relatively closed, since the components are open. Under fullness
take equal-radius balls about $x,y$ so that the first ball and the triple
of the second lie in $\Omega_r$. An isometry taking one point of the first
into the second takes all of the first into the triple. Fullness applies
on that ball. Conversely use completeness at $x,gx$ for a limit point
$x$ of $D_g$ in $E_g$. Nearby realizations have targets near $gx$ and
therefore give a realization at $x$. This proves the equivalence of the
two extension properties [in Lean](../TDCSG/Continuation/GermFullness.lean).

Let $r\le\alpha$ and $a=\cos(\pi/n)$. A nontrivial power of a turn cannot
send a point of the open lens back to the lens. Indeed for slope $u\ne1$
and distance $t<r$ to its center, adding the two squared tests against
the opposite center and using $|1+u|\le2a$ gives $t^2+4-r^2<4ta$.
But $a\ge3/4$ gives

$$
 t^2+4-r^2-4ta=(r-t)(4a-r-t)+4(1-ra)\ge0.
$$

Merge consecutive powers at a center and erase identity blocks. A middle
block in a three-block word would return to the lens. Thus only one or
two blocks remain for nonidentity labels. For one block the source disk
and the piece with both endpoints in the other disk are disjoint open
sets covering $E_g$. For two blocks about distinct centers $c,d$ the
word domain is the piece starting in the $c$ disk and ending in the $d$
disk, since the last turn preserves the latter. No point there can start
in the $d$ disk or end in the $c$ disk, by the lens argument applied to
the first or second block. Its complement in $E_g$ is therefore open.
Each word domain fills components, and taking their union proves fullness.
See [the two-block reduction](../TDCSG/Continuation/RadiusShort.lean)
and [small-radius theorem](../TDCSG/Continuation/RadiusLow.lean).
Under fullness all hull rules preserve strict realization by induction.

## 4. How the hull gains small translations

Suppose $r>\alpha$. A real analytic invariant satisfies $f\circ A=f$ on the
open left disk and $f\circ B=f$ on the right. A strict word persists on a
neighborhood, giving equality of germs. Composition and inverse preserve
these equalities. The real analytic identity theorem gives precisely
the extension rule in §1, so every hull arrow respects the invariant.
See [`Invariant.hull`](../TDCSG/Continuation/AnalyticHull.lean).

Call $t$ a period if translation by $t$ belongs to the hull wherever
both endpoints lie in the open left disk. One instance suffices by
convexity of the overlap. Rotation about $L$ and inversion preserve the
set of periods. We can add two periods $s,t$ as soon as some
$x,x+s,x+s+t$ lie in that disk. This last restriction controls the proof.

Set $u=q^{-1}$, $p=-i\tan(\pi/n)$ and $d=p-L$. Then
$(1+u)d=2$ and $|d|=\alpha$. Execute $B$ then $A^{-1}$ at $p$.
The intermediate point is $-p$ and the displacement is $t=2(u-1)$.
In coordinates about $L$ the endpoint is $d+t=u^2d$. Hence $t$ is a
period. To shrink it, use the triangle

$$
 d,\quad d+t,\quad d+t+vt,\qquad
 v=\begin{cases}u^2& n=5,\\ -u^{-1}& n\ge7.\end{cases}
$$

For five the last vertex is $u^4d$. Otherwise it is
$(u^2-u+u^{-1})d$, with squared scale factor
$1+4(\operatorname{Im}u)^2(1-2\operatorname{Re}u)\le1$.
In both cases $0<|1+v|<1$. Scale the triangle by $(1+v)^k$.
All three vertices stay inside the disk and the two successive sides
are $(1+v)^kt$ and its signed rotation by $v$. Induction by the addition
rule gives every $(1+v)^kt$ as a period.
[The triangle calculation](../TDCSG/Continuation/AnalyticContraction.lean)
is where the restriction on orders enters.

With a small period of length $a$, take a rotated step toward the center
within angle $\pi/n$. At distance $D\ge2a$ the next squared distance
is at most $D^2-Da+a^2\le D^2-a^2$. Thus any two points of the disk
can be moved to within $2a$ of its center. Subtract the displacements
of the two walks to move the first within $4a$ of the second, choosing
$4a$ smaller than the latter's boundary margin. The addition rule applies
because that final point is inside. Negation exchanges the disks.
In particular every open seed approaches zero by hull translations.
Continuity there proves rigidity. See [the approximation argument](../TDCSG/Continuation/AnalyticApproach.lean)
and [its transfer to both disks](../TDCSG/Continuation/AnalyticHullDensity.lean).

## 5. From small translations to prescribed affine maps

**Recentering lemma.** Let $1+6\delta\le r$ with $\delta>0$. Suppose
translations by $q^j v$ are available throughout $K_{1+5\delta}$ for
some $0<(2n+1)|v|\le\delta$. Assume strict letters, composition and
reversal of translations are available. Then every represented map whose
source and target have norm at most $\delta$ is available at its source.

*Proof.* Put $\Lambda=\sum_{j=0}^{n-1}\mathbb Z q^jv$. A displacement
in $\Lambda$ joining two points in a ball of radius $b$ can be walked in
signed steps inside the concentric closed ball of radius $b+2n|v|$.
Interpolate the integer coefficients from zero to their desired values
with at least as many subdivisions as their largest absolute value.
Rounding down at each subdivision deviates from the straight segment by
at most $n|v|$. Each coordinate changes by at most one per subdivision,
so executing its changes successively costs at most another $n|v|$
in deviation. This estimate is independent of the coefficients.
See [`bounded_lattice_walk`](../TDCSG/Continuation/AttainmentWalk.lean).

Start with any word for the desired map. After each letter, choose a
displacement in $\Lambda$ bringing the current point back within
$2|v|\le\delta$ of zero. Existence follows by the decreasing squared
distance argument of §4 applied in the plane. The two ends of this
correction are within $1+\delta$ of the letter's center, the first by
rotation and the second by the triangle inequality. The walk bound
puts all steps within the region of availability. Each intervening letter
rotates the accumulated displacement by $q$ or $q^{-1}$, preserving
$\Lambda$. The modified affine function therefore differs from the
desired one by a single translation in $\Lambda$. Both final points
are small, so the same walk estimate removes this translation exactly.
This proves the [lemma](../TDCSG/Continuation/AttainmentRecenter.lean).

If motions $a,b$ take $x,gx$ respectively into the small ball, apply
the lemma to $b\circ g\circ a^{-1}$ at $ax$, then prepend $a$ and append
$b^{-1}$. In the hull take $\delta=(r-1)/7$. Section 4 supplies both
descents and the common small steps, using the spare $\delta$ of room
and symmetry between disks. Conversely each hull rule preserves
representability and the endpoint condition for nonidentity maps.
This proves the hull formula, including cases where the overlap has
several components. See [the exact-domain proof](proofs/continuation-exact.md).

### Common strict translations

To use the lemma for actual moves, suppose the closed orbit of $L$ is
infinite at $t<r$, and every point of a compact $K$ approaches $L$ by
strict words at $r$. Infinitely many distinct endpoints in a bounded
set have one common slope. Two arbitrarily close ones give active
maps $f,h$ at $L$ satisfying $f(z)=h(z+v)$ with $v$ arbitrarily small
and nonzero. Precompose both with powers of $A$, which fixes $L$, to
get all rotated displacements. For $z,z+v\in B(L,r-t)$ run $f$ at $z$
then reverse $h$ from the common endpoint. Perturbing the seed changes
each prefix image by the same distance. This proves strict legality.

For each $x\in K$ choose a strict map $a$ carrying it into that ball.
The conditions that $a$ work for both $x,x+d$ and land both inside
the ball are open in $(x,d)$. Taking their union over $a$ covers
$K\times\{0\}$. Compactness gives a uniform bound $|d|<\eta$.
Choose $|v|<\eta$ and take $d=q^jv$. The images differ by another
rotated displacement. Conjugate its translation back by $a$.
Thus a **single** $v$ works at every seed, with words depending on the seed.
See [`compactTranslations`](../TDCSG/Continuation/CommonTranslations.lean).

For $r>T$ take $t=T$, $\delta=1/100$ and $K=K_{1+1/20}$.
Closed density at a radius strictly between $T$ and $r$ containing a
given open seed gives strict approximation of $L$ and zero at $r$.
For closed seeds use closed density at $r$ itself. Recentering and the
two descents prove the strict and closed formulas of Theorem 2.
This also gives fullness above $T$.

### Necessity of the strict upper inequality

Suppose $r>\alpha$ and fullness holds. Every hull arrow is strict.
The approximation argument in each disk then gives dense strict
orbits throughout $\Omega_r$ by way of their overlap. In detail the
closure contains zero and is invariant under strict steps, since each
step is legal on a neighborhood. From zero both disks are accessible
to arbitrary precision. In particular $r>2$, since otherwise $L$ is
strictly fixed.

Choose a common nonzero shift $|v|<1/(8n+8)$ and all its rotations
on the closed half-unit ball. For each direction the strict domains at
smaller radii form an increasing open cover. Compactness and finiteness
of the directions give **one** $t<r$ working throughout. The walk bound
now realizes every element of $\Lambda$ of norm at most $|v|$ from zero
at $t$. Take $w=-u^2$ for five or $w=u^{-1}$ otherwise.
The vectors $(1-w)^jv$ belong to $\Lambda$ and have strictly decreasing
positive norms. This gives [infinitude at zero below $r$](../TDCSG/Continuation/AttainmentContraction.lean).

Let $\tau(x)$ be the least closed radius of infinitude at $x$.
Its [1-Lipschitz bound](../TDCSG/CriticalRadius/SeedThreshold.lean)
follows from perturbing paths, retaining infinitely many endpoints
of one slope. Maximize it on $K_2\subset\Omega_r$ at $p$.
Strict density takes $p$ to some $y$ of norm $<r-t$ at a radius
$s<r$. Consequently

$$
 \tau(p)\le\max\{s,t+|y|\}<r.
$$

At radius $b=\max(2,\tau(p))$ every point of $K_2$ has infinite
orbit. [Descent](../TDCSG/Supercritical/Descent.lean) takes each seed
of $K_b$ into $K_2$ at $b$, giving $T\le b<r$. This proves Theorem 1.

## 6. The eight exceptions

The [fivefold triangle proof](proofs/continuation-five.md) reduces open
seeds at $S$ by descent and symmetry to the triangle with vertices
$L,0,Q$. Join the edge midpoints. Each of the four resulting triangles
has one word into the closed half-unit ball. In doubled coordinates
the squared radius is $80-32\varphi$. The [exact vertex checks](../TDCSG/Supercritical/FiveCover.lean)
pass at $79-32\varphi$ except at $Q$, where only the second test of
the word beginning $B,A$ is tight. Convexity at each prefix makes
every other seed of the triangle strict. The strict orbit of $Q$ is
$N$, by taking the union of the closed orbits just below $S$.
The half-unit ball supports strict approximation throughout that ball
by the critical chord with margin $S-R>1/2$. Its orbit closures thus
contain generic seeds avoiding every pulled-back rim, whose closed
orbits are dense and already strict. This proves the density assertion
of Theorem 3. The [one-letter exit](../TDCSG/Continuation/FiveExit.lean)
at $B(Q)$ attains $\rho_A(B(Q))=S$ and leaves $N$.

The compact set $K_{1+1/20}$ avoids $N$, since the smaller distance
of each necklace point to a center is $\sqrt5-1$. A strict descent of
$L$ to the half-unit ball transfers infinitude at zero to $L$ at a radius
below $S$, again using $R+1/2<S$. Thus the [common translations](proofs/continuation-shifts.md)
apply. Recentering proves the closed formula everywhere in $K_S$ and
the strict formula when both endpoints avoid $N$. Crossing from $N$
to its complement in either direction is impossible strictly.

For **both endpoints in $N$**, take strict paths from the source to
$Q$ and from $Q$ to the target, with slopes $a,b$. The loop $A,B$ at
$Q$ has slope $q^2$, a primitive fifth root. Insert $k$ copies so that
$bq^{2k}a$ equals the prescribed slope. The value at one point and
the slope determine the entire map. This [primitive loop argument](../TDCSG/Continuation/FiveExact.lean)
completes Theorem 3.

## 7. Holonomy and analytic continuation

A strict arrow $g(z)=y+u(z-x)$ transports a holomorphic germ $[f]_x$
to $[f\circ g^{-1}]_y$. Substitution multiplies Taylor coefficient $k$
by $u^{-k}$. Comparing paths with their reverses shows that transport
depends only on the endpoint exactly when all loops at $x$ fix the germ.
At $Q$ for $n=5$ the loop of §6 is strict precisely for $r>\sqrt5-1$.
In that range path independence is equivalent to having Taylor support
in $5\mathbb N$. Thus $(z-Q)^5$ is fixed while $z-Q$ changes.
See [Taylor transport](../TDCSG/Continuation/GermTaylor.lean)
and [the corner calculation](../TDCSG/Continuation/Holonomy.lean).

At a transcendental seed every loop is the identity. A nonidentity
affine motion fixing it would express it as $b/(1-u)$ with algebraic
$u,b$. Yet at $S$ every invariant holomorphic function on $\Omega_S$
is constant. A nonconstant germ there can therefore pass every loop
test and fail to extend as an invariant [on the union](../TDCSG/Continuation/HolonomyExtension.lean).

Two spaces explain what is being transported.

* In the [motion space](../TDCSG/Continuation/GermSpace.lean) the sheets
  $D_g\cap\Omega_r$ carry discrete labels. Projection to the seed is
  locally a homeomorphism. It is a covering exactly when the set of labels
  is locally constant, by lifting paths on small connected balls. At
  order five for $r>1$, $\Omega_r$ is connected. The left turn exists at
  $L$ and sends the real seed $r$ outside $K_r$, since its distances to
  the two centers are $r+1$ and $\sqrt{(r+1)^2-4\operatorname{Re} A(r)}>r$.
  Hence even a full action can fail to give a covering.
* In the [space of analytic elements](../TDCSG/Continuation/AnalyticSpace.lean)
  sheets consist of germs of one holomorphic representative on an open
  set. Projection gives local coordinates with identity transitions.
  Two distinct germs over one point have disjoint sheets over a small
  common disk, since intersection would force equality by the identity
  theorem. This gives Hausdorff separation. The whole space fails second
  countability by the disjoint open sheets of constants.

**Riemann surface of a germ.** Each connected open family of analytic
elements, in particular the component containing any given germ, is a
Hausdorff second-countable complex analytic manifold of dimension one.
For countability take all sections over a countable basis of connected
open disks. Two sections over the same disk agreeing once agree throughout.
Thus each chart meets only countably many such charts over a fixed disk,
by disjointness of their open intersections in a second-countable chart.
Taking all basis disks still gives countably many neighbors. Finite
chains of intersecting charts from one fixed chart cover the family by
connectedness, giving a countable cover by second-countable opens.
See [the countability lemma](../TDCSG/Continuation/AnalyticCountable.lean)
and [`Element.surface_spec`](../TDCSG/Continuation/AnalyticSurface.lean).

Ordinary continuation is a continuous lift to this second space.
Lifts agreeing initially agree throughout, by local injectivity and
Hausdorff separation. Thus an entire function such as $z-Q$ returns
unchanged around every loop. For existence, one sufficient condition
for a covering is a connected open neighborhood of each base point
over which every germ of the family above that neighborhood extends
as a section in the family. Over a simply connected open domain a
covering gives a unique section through each chosen element. Continuous
sections recover holomorphic functions by evaluation, since locally
the section follows a representative. If the full projection covered
the plane, the germ of $1/z$ at one would give an entire $f$ with
$zf(z)=1$ everywhere, impossible at zero.
See [the covering lemmas](../TDCSG/Continuation/AnalyticCover.lean),
[analytic sections](../TDCSG/Continuation/AnalyticSection.lean) and
[the germ proofs](proofs/continuation-germs.md).

A finite observation can sometimes decide liftability along an entire
path. For the [signed interpolation](proofs/holonomy-spin-germ.md),
an integer sample of a centred detector gives the residue at one of
a corresponding periodic Dirichlet series, up to a known nonzero
factor. Its germ from $\Re s>1$ lifts exactly when the sample vanishes
or the path misses one throughout. The interpolation parameter and
the Dirichlet variable play different roles.
[Formula and conventions](holonomy.md#one-integer-sample-and-passage-through-one) ·
[Independent review](proofs/referee-report-spin-blind-mark.md)

For an odd active disk orbit the [signed transport](proofs/physics-spin-clock.md)
realizes the integer rule in a chosen spin frame. With a supplied
primitive character of conductor above one, evaluate the interpolation
on the lower imaginary ray. The [two expansions of that reading](holonomy.md#two-expansions-of-one-character-reading)
give the Dirichlet functional equation in the open strip by ordinary
partial sums. [Gluing those ordinary formulas](proofs/holonomy-stride-mellin.md#direct-entire-gluing)
gives the entire equation directly. A [separate proof](proofs/holonomy-cotangent-spectrum.md)
compares with Mathlib's continuation.

One exact rational value of an ordinary character series in $0<q<1$
recovers the coefficient row across arbitrary positive moduli. The
proof uses a common period, divisibility in algebraic integers and a
separate reflection argument at a half. Collisions occur at irrational
real values even within a fixed modulus. This identifies the row from
the ordinary weights $q^n$. Analytic continuation of its Dirichlet
series uses the periodic-series and Mellin arguments above.
[The rational test](holonomy.md#one-rational-value-identifies-a-character-row) ·
[Lean theorem](../TDCSG/Continuation/RationalRow.lean)

The real part of one such value recovers the row up to a single global
conjugation when the reduced denominator is at least three or both
positive moduli are even. Retaining only the odd terms gives this
recovery on odd indices for every rational setting. Two odd moduli
then give the full rows, since their common period is odd.
[The real reading](holonomy.md#one-real-reading-identifies-a-row-up-to-conjugation) ·
[Lean theorem](../TDCSG/Continuation/RealThermal.lean)

The [stride spectrum](holonomy.md#what-the-stride-spectrum-recovers)
uses this test on every line at once. Extend the regular unit action
multiplicatively to all residues. One normalized, rationally weighted
spectrum determines the extension at known modulus. Maximizing all
ranks recovers primitive character rows, with exactly the ambiguity
between an odd modulus and its double when the modulus is unknown.
[Proof and hypotheses](proofs/holonomy-stable-stride.md) ·
[Independent review](proofs/referee-report-duration-stride.md)

One [calibrated entry](holonomy.md#what-one-calibrated-entry-misses)
can coincide at $q=1/2$ even for probability laws with fixed unit
labels. The two explicit pairs have distinct spectra. The first
stride of disagreement controls the Euclidean operator distance,
while the distance after matching unlabelled spectra can tend to
zero even with that stride fixed at seven.
[Examples and bounds](proofs/holonomy-entry-collision.md) ·
[Independent review](proofs/referee-report-entry-collision.md)

The [matrix integral](holonomy.md#the-mellin-integral-of-the-stride-matrix)
retains the principal line by subtracting the pole and constant of
the calibrated cotangent sum before integration. Different extensions
can have identical determinant functions and ranks at all strides.
[Proof and finite examples](proofs/holonomy-stride-mellin.md) ·
[Independent review](proofs/referee-report-spin-stride-entry.md)

The complete [repeated block of one entry](holonomy.md#recovering-an-anonymous-stride-block)
recovers the unit ratio and every operator at its least positive period.
An odd period can also come from its doubled modulus when the idempotent
that discards the two component keeps every character line. The odd
section recovers the smaller law and identifies the correction on even
strides. Lean checks the local factor identity and the nonzero residue
of the continued determinant at one for every extension.
[Recovery proof](proofs/holonomy-anonymous-stride.md) ·
[Independent review](proofs/referee-report-anonymous-stride.md)

A finite list of [positive real samples](holonomy.md#positive-real-samples-of-a-dirichlet-entry)
also identifies an arbitrary periodic Dirichlet entry. For period
$N$, Lean proves that the derivatives of orders $0$ through $N-1$
at a single real point above one suffice. At one use the same
orders after multiplying by $s-1$ and filling in the residue.
The original germ of nonzero mean still cannot continue through
one. The written theorem allows the $N$ readings to be spread
across arbitrary positive real points, taking consecutive derivatives
at repeated points.
[Proof and scope](proofs/holonomy-real-jet.md) ·
[Independent review](proofs/referee-report-jet-location-duration.md)

## 8. When a disk infimum is missed

Here allow arbitrary angles and centers $0,1$. Use the rotations

$$
 A(z)=az,\quad a=(-399+40i)/401,\qquad
 B(z)=1+b(z-1),\quad b=(1+i)/\sqrt2.
$$

Take $x=-1/10$, $j=a^3$ and $g(z)=z+(b^{-1}-1)(a-j)$.
Then $\rho_g(x)=d(x,gx)=9/10$ and neither infimum is attained.
Indeed $a$ has infinite order since $a+a^{-1}$ is rational and
nonintegral. At radius $9/10$ the seed circle touches the right
disk only at $1/10$, which the powers of $a$ miss. The closed orbit
stays on the circle and $|gx|>1/10$.

For $h=a^k$ write $B_h(z)=h+b(z-h)$, realized by $A^{-k},B,A^k$.
Execute in order

$$
 B_h,\quad B_j^{-1},\quad B_a,\quad B_h^{-1}.
$$

The two translation displacements sum to $(b^{-1}-1)(a-j)$ for
every $h$. Each block costs at most the maximum of its input norm,
output norm and input distance to its center. Substituting $h=-1$
in these bounds gives $9/10$ for the first center test, with all
remaining tests strictly smaller. The [exact norm checks](proofs/continuation-tangency.md)
also give $|gx|>1/10$. Density of the powers of $a$ and continuity
now suffice for any larger radius. The witnesses can keep every
prefix inside $B(0,2)$.

Replacing the left generators by $z\mapsto\bar z$ and
$z\mapsto a\bar z$ gives two involutions whose products simulate both
left turns at the same cost. On $a^kx$ they send $k$ to $-k$ and
$1-k$, preserving the obstruction. All generators now have finite
order, with two reversing orientation. See [the rotation example](../TDCSG/Continuation/Tangent.lean)
and [its reflection variant](../TDCSG/Continuation/TangentReflections.lean).
The question for two finite-order rotations remains open.

## 9. Parameter paths and experiments

Let centers, radii and unit multipliers vary continuously. For a fixed
labelled word each next test has the form $|x-P^{-1}c|<r$ for the
preceding prefix $P$. Joint continuity in parameters and seed makes
strict validity open and weak validity closed. At a frontier of strict
validity at least one test is tight. A compact parameter path with a
common strict seed admits a common neighborhood of that seed. With
orders $(3,5)$ and left radius one, executing $A,B$ at $L$ tests the
right radius against exactly two. The stationary first step still counts.

Returning labelled physical data returns the affine word and the
pullback of a spatial germ. Along $0\le t\le\pi$ a spin $e^{-it}$
lifting the multiplier $e^{-2it}$ changes sign. There is also genuine
analytic monodromy for a moving center $c(t)=e^{-2it}$. Near $c(t)$ set

$$
 f_t(z)=e^{-it}\exp\bigl(\tfrac12\log(z/c(t))\bigr).
$$

Adjacent branches agree locally by their common square and continuity
of the sign. Their values at the two ends of the loop are $1,-1$.
See [parameter families](proofs/continuation-parameters.md) and
[`branch_continuation`](../TDCSG/Continuation/ParameterGerm.lean).

For other orders set $Q_n=i\tan(\pi/n)$ and
$S_n=\sqrt{\sec^2(\pi/n)+16\sin^2(\pi/n)}$. The
[necklace comparisons](../TDCSG/Continuation/Experiments.lean)
give exact tests for $n\ge5$. At $\alpha$ the corner is strictly
fixed and its closed orbit has $2n-2$ points. At $S_n$ the strict
orbit has those $2n-2$ points. For $n\ne6$ the left turn at $B(Q_n)$
leaves this orbit at attained cost $S_n$. Indeed, writing
$c=\cos(2\pi/n)$, the two successive real parts are $2(1-c)$ and
$4c(1-c)$. The second point has left distance $S_n$. Membership
in the right necklace would force the same right distance as the first
point, hence the same real part and $c=1/2$. The inverse turn gives
real part $-2(1-c)$ and exits even for six. This does not identify
$S_n$ with $T$ in general.

The [finite search](../scripts/continuation/ContinuationExperiments.lean) tracks
both endpoint and slope in cyclotomic coordinates. It compares the
two tests for orders 5, 6, 7, 8, 10 and 12, probes critical seeds and
includes mixed pairs $(3,4),(4,3)$. Counts at a depth cap and improvements
in word cost are experimental. A sequence of improvements over finitely
many depths cannot certify nonattainment. For order ten, twenty motions
improved twice, at lengths 24 and 48 after a baseline of 12. For each,
the [strict reverse search](proofs/continuation-experiments.md) from the
target at the new cost exhausted its orbit without finding the source.
Reversing any cheaper word would contradict that exclusion. This proves
optimality conditional on the computation. The [research directions](planning/continuation-directions.md)
give criteria for turning such searches into proofs.

## Sources and scope

The linked Lean files contain the theorem statements and proofs in
`TDCSG.Continuation`. The exposition combines them with the existing
critical and supercritical orbit results. The small-radius converse for
analytic invariants is a written proof. The [literature guide](continuation-literature.md)
covers partial actions, complete pseudogroups, path lifting and the analogy
with minimax distances in clustering. The [earlier analytic continuation
note](analytic-continuation.md) sets out the original questions.
