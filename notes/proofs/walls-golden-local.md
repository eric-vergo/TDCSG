# Local selection in the fivefold golden zoom

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

An oriented neighbourhood of fixed radius tells which of five affine
classes a point occupies. It cannot tell which residue within that class
an embedded Penrose tiling uses. Even rules chosen after inspecting the
entire labelled crop make a positive fraction of mistakes if their
observation radius is sublinear in the crop radius. A sufficiently large
linear radius distinguishes every site. One binary mark on **each** site
can change the answer. A single registered phase of exterior circle
centres even gives exact local selection for centred one-sided models.

## Data and results

Use the closed interior fivefold turns about $-1,1$, clockwise through
$2\pi/5$ and their inverses. Start at zero. Keep every distinct endpoint
at signed length at most $N$, including the initial point. Write
$\zeta=e^{2\pi i/5}$, $\varphi=(1+\sqrt5)/2$, $\tau=1/\varphi$,
$D=1-\zeta$, $O=\mathbb Z[\zeta]$, $M=2DO$ and $A_i=\zeta^i-1+M$.
Star sends $\zeta$ to $\zeta^2$. For $r\ge25/8$ and $\lambda>0$ take
$T=\varphi^j$ along multiples of an even period preserving the five
classes, $N=\lfloor\lambda T\rfloor$ and $X_T=T D_N(r)$. In every
local limit $X$, membership on $\bigcup A_i$ is the test
$x^\star\in W=\lambda K$, up to arbitrary decisions at the boundary,
where $K$ is the regular decagon with vertices
$\pm D^\star\zeta^i\sqrt5/(2+\tau)$. This follows from the
[depth theorem](walls-depth-decagon.md#golden-zoom-and-a-density-constant).
In fact multiples of six suffice for class preservation since
$\varphi^6=5+8\varphi\equiv1\bmod 2O$ and $A_i\subset DO$.

Fix a complete embedded four-window Penrose vertex set $Y\subset X$.
Allow generic and one-sided shifts. Reflection can be absorbed by
conjugation. The [rhomb argument](physics-single-seed.md#a-restriction-on-rhomb-scale-at-every-radius)
and [tiling density proof](walls-depth-decagon.md#the-fraction-belonging-to-a-penrose-tiling)
give $Y\subset a+dO\subset A_i$ for one $i$, with $0\ne d\in M$.
Put $J=[M:dO]$, $F=dDO$, $m=[M:F]=5J$. Write $P=\operatorname{conv}
\{\zeta^j\}$ and $H=\operatorname{conv}(\varphi P\cup-\varphi P)$.
For $x=a+dy$, $y\equiv h\bmod DO$ with $h=1,2,3,4$, the tests on
$y^\star+u$ are respectively $P,-\varphi P,\varphi P,-P$. Thus in
the internal plane of $X$ the four windows $B_h$ have centre
$c=a^\star-d^\star u$, multiplier $d^\star$, and different residues
$a+dh+F$. Their convex hull $c+d^\star H$ lies in $W$. Every other
residue is rejected. Write $k(z)=\sum_h 1_{B_h}(z)$.

A rule sees $(X-x)\cap\overline B(0,s)$ in fixed orientation, including
the absences, and returns one bit. The same rule is applied at every
site. Give it any fixed parameters, even the placement of $Y$ and the
true coarse class of the input. Its error is the fraction of sites in
a disk of radius $L$ whose bit disagrees with $1_Y$. Precision is the
fraction of positive outputs that belong to $Y$.

1. At positive lower output density, limiting upper precision is at most
   $4/(5J)$, attained by a fixed local rule.
2. The infimum limiting error over fixed radii is
   $$
     E_*=\frac1{5|W|}\int_W\min\{k(z)/m,1-k(z)/m\}\,dz .
   $$
   For $J>1$ this is the density fraction of $Y$. For $J=1$ it is
   **three fifths** of that fraction. At the
   [maximum-density placement](walls-zoom-boundary.md#attaining-the-one-tiling-optimum-without-using-the-boundary)
   it equals $3/(25\sqrt5)$.
3. Both bounds apply to a sequence of arbitrary rules, even chosen
   separately for each crop, with $s=o(L)$. The error is at least
   $E_*-O(\eta(1+\log(1/\eta)))$, where $\eta=(1+s)/L\le1$.
   The same estimates hold on the **actual** $X_T$ in central crops
   specified below. Denominators for the precision result must stay
   of order $L^2$.
4. For a constant $C$ depending on $W$, full patches of radius $CL$
   distinguish all sites within any radius-$L$ crop of $X$, $L\ge1$.
   One can use a lookup table for that crop. This gives no common
   table valid in every translated crop.
5. A fixed local rule with a residue mark at the centre needs five
   possible mark values for arbitrarily small limiting error.
   If marks at neighbours are visible, two suffice. These minima refer
   to marks depending only on the fine residue, with the coarse class
   available. A single marked location is a different experiment.

[GoldenLocal](../../TDCSG/Walls/GoldenLocal.lean) proves exact fixed-radius
collisions and an open region of identical patches for compact windows.
[GoldenLocalRadius](../../TDCSG/Walls/GoldenLocalRadius.lean) proves
coarse recognition, internal localization and item 4 for compact convex
windows containing zero strictly. The density estimates, disk scheduling,
marking results and explicit constants below are written proofs.

## Reading a patch

At fixed coarse class, an offset $v$ can occur only if its residue maps
that class to one of the five. Then the test is $z+v^\star\in W$ at
$z=x^\star$, up to ties. Only finitely many offsets enter because both
projections are bounded. Inside an open region avoiding the finitely many
translated boundaries every patch is constant. For a compact window one
can always find such a smaller nonempty open region inside any nonempty
open set. At each step either restrict to a nonempty open exterior or
the whole current region lies in the translated closed window and hence
in its interior.

In `same_patch_on_open` use this construction in $y^\star$ coordinates.
The middle layer of weight two supplies admitted points on a small open
disk. Every integral weight is dense there, including weight zero, which
is excluded by all four target layers. The centre test itself transfers
membership of the source. `window_collision` and `side_collision` give
a member and a nonmember with identical oriented patches. In Lean the
multiplier is twice the projection of a weight-zero label, exactly the
required module. The two `penroseSide` choices are the signed real limits.

Conversely, every coset of a nonzero ideal has relatively dense physical
representatives with star in any prescribed open disk. Indeed round a
pair of targets in a fundamental parallelepiped scaled by a golden unit
until its internal diameter fits the tolerance. The physical diameter
then gives a uniform bound. Reading the residues of the offsets thus
reveals, at bounded radius, the five-element set of coarse classes
translated by minus the centre class. The quotient $DO/M$ has exponent
two, so translation by any nonzero element pairs its points and cannot
preserve an odd-sized set. This proves recognition. `visible_class`
uses the actual binary residues, allowing different source tie choices.

For a quantitative converse, in the two planes round in the basis
$2D\zeta^j$, $0\le j<4$, multiplied by $\varphi^n$.
These pairs form a real basis by the Vandermonde determinant of the four
conjugates. Nearest integers in that basis give errors at most
$4|D|\varphi^n$ and $4|D^\star|\varphi^{-n}$. Taking the first $n\ge0$
with $\varphi^n>4|D^\star|/\epsilon$ approximates any internal target
to $<\epsilon$ by $v^\star$ with
$|v|\le4\varphi|D|\max(1,4|D^\star|/\epsilon)$. The Lean proof
`internal_net` instead exchanges the two planes in
[depth rounding](../../TDCSG/Walls/DepthRounding.lean).

Suppose $B(0,b)\subset W\subset\overline B(0,H_1)$ and $W$ is compact
convex. For two centres with internal coordinates $z,z'$ choose a unit
linear functional $g$ attaining $|z'-z|$ on the difference and a
maximizer $w$ on $W$. Put $t=(2(H_1+b)+1)L$. Round
$(1-1/t)w-z$ with $\epsilon=b/t$. Then $z+v^\star$ lies strictly
inside $W$ by convexity and within $(H_1+b)/t$ of $w$. If the first
patch is included in the second, $z'+v^\star\in W$. Subtracting support
values gives $|z'-z|<1/(2L)$. This is `internal_gap`. Distinct sites in
the crop would have $1\le |x'-x||z'-z|$ by the integral field norm and
$|x'-x|\le2L$, a contradiction. This proves `linear_radius`.
In particular
$C=4\varphi|D|\max(1,4|D^\star|(2(H_1+b)+1)/b)$ works in writing.

## Counting all decisions, uniformly in the rule

The decagon has only $O(1+s)$ relevant translated supporting lines.
For each normal choose a fixed multiple $n\in O$, for instance
$\pm(D^\star)^2\zeta^j$. A translation changes the doubled support by
$2\operatorname{Re}(\bar n v^\star)\in\mathbb Z[\varphi]$. This is
bounded since $v^\star\in W-W$. Its quadratic conjugate is $O(1+s)$
because applying star again conjugates the physical vector. The rank-two
lattice in the pair of real embeddings has only $O(1+s)$ points in
that rectangle by packing. Enlarging both fixed internal bounds by a
constant is harmless. The four target windows add only a fixed number
of lines. Thus even the decision of an arbitrary rule, on one fine
coset, is a union of cells in a bounded region cut by $O(1+s)$ lines,
with arbitrary exceptions on the lines themselves.

Here and below divide physical counts by $\pi L^2$. For one coset of
$F$ the main term for an internal set is its area divided by
$V_F=\operatorname{covol}\{(x,x^\star):x\in F\}$. The following two
proofs give uniform error estimates. All constants may depend on the
fixed model. The lattice is preserved by multiplication by golden units.

**Elementary bound.** Use fundamental cells of physical diameter $O(A)$
and internal diameter $O(1/A)$ for $1\le A\le L$. Only cells at the crop
rim or near one of the lines can disagree with their volume count.
Their normalized volume is $O(A/L+(1+s)/A)$. Choosing
$A=\sqrt{L(1+s)}$ proves a uniform $O(\sqrt\eta)$ estimate, already
enough for every sublinear observer. This method counts boundary sites
even when each carries an arbitrary decision.

**Sharper bound.** Put $p=1+s$. Let $f$ be the disk indicator, $h$ the
internal decision indicator, zero off a fixed bounded set. Take a Schwartz
kernel of integral one whose Fourier transform is supported in the unit
disk, and use subscripts for convolution at the indicated spatial scale.
For example use the inverse Fourier transform of a smooth cutoff equal
to one near zero. The dual lattice has a positive lower bound on
$|\xi||\omega|$ for every nonzero physical-internal frequency pair.
Indeed inverse scaling by the same golden units preserves the dual.
A zero component would contract the other to zero, and otherwise one
can balance the two norms to within a factor $\varphi$. Discreteness
then gives the bound.

Start at $\delta_0=1/p$, halve until $\delta_j\in[1/L,2/L)$, taking
$j=0$ when already there. Write $h$ as $h_{\delta_0}$, the successive
differences $h_{\delta_i}-h_{2\delta_i}$ and the final remainder
$h-h_{\delta_j}$. For each smooth term $g$ at scale $\delta$, replace
$f$ by $f_A$ with $A=C_0/\delta$, where $C_0$ exceeds one and the
reciprocal dual lower bound. The resulting product has exact volume
count by Poisson summation. Indeed its two frequency radii are
$1/A,1/\delta$ so only the constant term remains. Equivalently,
periodize the Schwartz product over the lattice. Its absolutely
convergent Fourier series has only the constant coefficient, the
integral divided by $V_F$. Translation of the coset changes nothing.
Smoothing $f$ preserves this integral.

For detail on the error, $|f-f_A|$ is bounded by
$C_N(1+\operatorname{dist}(\cdot,\partial B_L)/A)^{-N}$, by integrating
the kernel tail. Each difference and the final remainder have the
analogous bound at scale $\delta$ from the union of the line segments
inside a fixed box, including its edges. Points on a tie line obey the
same bound. For the first term $h_{\delta_0}$ use distance to the whole
box instead. For any lattice sample, each envelope changes by at most
a fixed factor throughout its fundamental cell of diameters
$O(1/\delta),O(\delta)$. Consequently the lattice sum of the product
of envelopes is bounded by a constant times its integral. For $N>4$
the physical integral is $O(LA+A^2)=O(LA)$ since $A\le C_0L$.
The internal integral is $O(p\delta)$ by the areas of tubes around
$O(p)$ bounded segments, also true for the first term as
$p\delta_0=1$. Each smooth term costs $O(Lp)$ in raw counts. For the
final remainder use the physical disk enlarged by $O(1/\delta_j)$,
of area $O(L^2)$, and the same internal estimate. Its integral and
sample sum are $O(Lp)$ as well. Summing proves the stated
$O(\eta(1+\log(1/\eta)))$ normalized bound. No regularity of the rule
beyond constancy on the open cells was used.


## Precision and optimal error

In each coarse class there are $m$ fine residues, all with the same
volume factor. Away from the lines, a decision based on the patch
uses just the coarse class and $z$. This assertion includes a rule
chosen after seeing the crop. The arrangement has finitely many cells,
so there is no measurability issue. Apply the preceding count separately
to accepted sites, true positives and errors. The total density of
$X$ is $5m|W|/V_F$. Conditional on any fixed positive-density patch
and its coarse class, all $m$ residues are equiprobable in the limit.
For varying rules we get the same statement for their output events
of positive lower density. At most four residues can be correct on a
positive answer. This proves the precision bound. A vanishingly rare
patch, for example one forced by a singular tie, need not obey that
conditional bound.

Always reject the four other classes. On the target class the wrong
residues number $k$ on rejection and $m-k$ on acceptance. This proves
the integral lower bound and shows that rejection is optimal for $J>1$.
Conversely the internal diameter estimate and the bounded coarse
decoder let a patch approximate any polygon decision up to a collar
of width $O(1/s)$. Assign each occurring patch a compatible internal
point and use its polygon decision. The collar has vanishing area.
A patch occurring in an open cell deep inside all four windows has
positive density. Take the radius sufficiently large that all its
occurrences are in their common interior. Accepting just this patch
in the right class attains the precision bound. These conclusions use
an infimum for the error, with no assertion that a single fixed radius
attains it.

When $J=1$, both small pentagons lie inside both large ones because
$\varphi\cos(\pi/5)>1$. Thus the majority decision accepts exactly
the small union, apart from irrelevant ties on lines. Put $p_0=|P|$,
$q_0=|P\cap(-P)|$. The intersection is a decagon of the same apothem
as $P$, so
$$
 q_0/p_0=2\tan(\pi/10)/\tan(\pi/5)=2/\sqrt5 .
$$
In unscaled coordinates, acceptance saves one error on area
$2(p_0-q_0)$ and three on area $q_0$. The saving relative to rejecting
everything is $(2p_0+q_0)/(2(1+\varphi^2)p_0)=2/5$. Scaling cancels.
This gives the claimed error. The normalization counts **all** five
coarse classes in the denominator.

The same fixed-radius obstruction, precision and infimum formulas
apply at any left-continuity radius above $R=\sqrt{3+\varphi}$ with
$W=\lambda K_r$. Indeed finitely many translated boundaries of a convex
body have area zero and the fixed tests are Jordan measurable. Without
a polygon theorem the number of distinct offsets is still $O((1+s)^2)$
by bounded cells in the two planes. Each translated convex boundary has
a collar of area $O(1/A)$, for example by its bounded perimeter. The
elementary argument therefore works at $s=o(\sqrt L)$ in such local
limits. It does not give every sublinear radius there.

## A bounded depth error and actual finite photographs

For $r\ge25/8$, put $q(z)=\inf\{t\ge0:z\in tK\}$.
On every fixed central patch $|x|\le\rho<r-R$, for $x\in\bigcup A_i$,
the least actual signed length satisfies
$$
                         L_r(x)=q(x^\star)+O_{r,\rho}(1).
$$
The constants are uniform in $x$. This is a written estimate, coarser
on individual rays than the [exact large-radius scheduling result](walls-zoom-boundary.md).

**Lower bound.** Read the active word backwards as in the
[suffix calculation](walls-zoom-boundary.md#exact-minimum-after-contraction).
The counts $b_j$ of signed increments $D\zeta^j$ have
$\sum|b_j|\le L_r(x)$ and physical sum $x$. Subtract a real vector
with the same physical sum and absolute sum $O(\rho)$, using just
$D,D\zeta$ as a real basis. The remainder lies in the physical kernel.
Its star sum belongs to $(L_r(x)+O(\rho))K$ by the kernel polytope
description of the decagon. The correction has bounded internal sum
as well. The triangle inequality for $q$ proves the lower bound.

**Travel along a vertex.** The [strict block walk](walls-depth-decagon.md#a-vertex-with-strict-tests)
starts at slope one with $s=0$. In $n$ blocks write $k$ for the
total of the repetition counts. Its length, terminal parameter,
physical displacement and internal displacement are
$$
  4k+2n,\qquad s=2(k\tau-n),\qquad -sD,\qquad 2(k\varphi+n)D^\star .
$$
Since $|s|\le\tau$, the internal displacement differs by a bounded
amount from length times the vertex $D^\star\sqrt5/(2+\tau)$.
For any fixed small open interval about zero the return gaps of $s$
are bounded. The irrational rotation has dense forward orbits, so
finitely many backwards translates of the interval cover its circle.
Block lengths are at most ten. Thus any requested nonnegative budget
can be approximated within a bounded number of letters by such a return,
including the empty return for small budgets.

For each slope $\zeta^\ell$ choose one unrestricted affine map $f$
with that slope taking zero to a point $p$ within $0.005$ of
$-1.44-1.77i$. Its possible endpoints are dense by the affine class
formula. Both endpoints lie in the open disk union, so the
[strict endpoint theorem](../../TDCSG/Continuation/AttainmentExact.lean)
gives a fixed strict spelling at $r$. Play it, the block walk, then its
inverse spelling. The middle part is uniformly strict since all pulled
centres are within $3.11$ of the displayed point. The last part is
strict with a uniform margin whenever $|s|$ is small enough by the
fixed strict margin at $p$. The combined motion is translation by
$-\zeta^{-\ell}sD$. Swapping centres gives the negatives. The finite
list and the middle bound give a common positive starting margin for
all sufficiently small returns. Shrinking the return interval again,
we can make the net physical motion arbitrarily small without reducing
that guaranteed starting margin. We have all ten vertex velocities
with bounded length and star error, uniformly in the requested travel.

**Closing the word.** For $x\in A_i$ decompose $\zeta^{-2i}x^\star$
as two nonnegative multiples of adjacent vertices, coefficients summing
to $q(x^\star)$. This uses the rotation symmetry of $K$ and includes
zero. Play the two corresponding translations. Choose both returns
small enough that the second starts within its allowed margin. At the
resulting $y\in M$ we have $|y|<\epsilon$ and
$|x^\star-\zeta^{2i}y^\star|=O(1)$. Choose $\epsilon>0$ in advance
with $\rho+2\epsilon<r-R$. The correction at zero has slope $\zeta^i$
and endpoint $x-\zeta^i y\in A_i$. Its physical norm is at most
$\rho+\epsilon$ and its star norm is bounded. The
[strict depth theorem](walls-depth-window.md#checked-bounds)
at $r-\epsilon$ gives a bounded length valid spelling, with the
required slope by disjointness of the classes. Shift its start to
$y$. It remains valid at $r$ and ends at $x$. This proves the estimate
without an assumption on the lengths of arbitrary replacement words.

**Consequences for finite depth.** Suppose the crop centre $c_L$ and
the full observation satisfy $|c_L|+L+s\le\rho T$ with fixed
$0<\rho<r-R$. On that entire region $X_T$ differs from the ideal
test only in a strip of width $O(1/T)$ at $\partial W$, by the bounded
error and $(x/T)^\star=T x^\star$. Include the centre and all translated
neighbour strips. Their count is still $O(1+s)$ in distinct supporting
lines. As $1/T=O(1/L)$, fundamental cells with physical diameter $O(L)$
and internal diameter $O(1/L)$ bound the fraction of affected sites by
$O((1+s)/L)$. This controls arbitrary decisions at affected centres,
including extra or absent sites. Thus both statistical bounds apply to
the actual depth image, testing membership in the **fixed** limiting
target $Y$ at photographed sites. If full patches are unavailable, discard
the peripheral $s$-strip at the same order of cost.

The linear converse also transfers when $L/T$ is sufficiently small
and the observation fits the central patch. In the support proof round
at tolerance $b/(2t)$, leaving an interior ball of radius $b/(2t)$
around the intended neighbour. At the other centre allow an outward
support error $O(1/T)$. The resulting estimate
$(H_1+b/2)/t+O(1/T)$ is strictly below $1/(2L)$ for sufficiently small
$L/T$, with $t$ as before. The rounding bound doubles at most. This
proves injection without interchanging the large-crop and depth limits.


## What an extra mark can reveal

A residue mark supplied only at the current centre must distinguish
the four active residues and the combined inactive group within the
target class. Any merger of two different decisions fails on an open
set of positive area, since the four pentagons differ pairwise on
open sets. Conditional uniformity gives a positive error there. Five
colours suffice using the internal approximation already proved.

Suppose instead a colouring of $M/F$ is visible on the target coarse
class throughout each patch, with the other classes unmarked. Every
residue occurs within a common bounded radius by the rounding argument.
The displacement to each such neighbour gives its residue relative
to the centre. Hence one reads the colouring translated by the
unknown centre residue. Two possible centre residues are indistinguishable
by these colours precisely up to the translational stabilizer of the
colouring. A nonzero stabilizer element moves an active residue to a
different decision on an open set, so the counting obstruction persists
within that fibre. A binary colouring singling out just one residue
has trivial stabilizer. This proves sufficiency for vanishing error.

At index one a fixed radius cannot give zero error even
with full residue marks. In fact $d^\star H$ has the orientation of
$W$ by the [unit calculation](walls-depth-decagon.md#the-fraction-belonging-to-a-penrose-tiling).
Its decagon normals differ by $\pi/10$ modulo $\pi/5$ from the
pentagon normals. No finite collection of translated decagon edges
can supply an open subsegment of a small pentagon edge. Within the
target residue take an interior point of that edge avoiding all the
test lines. The patch is constant on a disk there whereas the desired
answer changes across its diameter.

A single distinguished site, or binary marks from a fixed bounded
collection of fixed disk tests in the zoom plane, affect at most
$O((1+s)^2)$ centres beyond their constant background, by uniform
separation. This is negligible at sublinear radius. The same applies
to the equality test on a fixed bounded exterior wall. At the original
disk scale, all exterior letters fix a sufficiently small central
neighbourhood when the radius exceeds one. Reading the actual vector
to a known reference or exact distances to three noncollinear known
centres would furnish absolute coordinates and change the experiment.

## A single exterior phase as a binary sensor

There is a stronger positive result using **one registered pattern of
circle centres**. The mark at a source site is one bit of coincidence
with that pattern. No centre elsewhere is supplied to the decoder.
The underlying exterior action rotates the strict exterior, fixing the
closed disk. The sensor refers to observable centres over the allowed
word budget, not the final jumps of one literal word.

Use observer $9$, coordinates $z=(\text{centre}-9)/(2\tau^j)$, budget
$2F_{j+2}$ switches, and a fixed phase $j\bmod4$. Write $Z$ for the
resulting uncoloured local limit at any positive disk radius. Its two
layers in $O$ have residues $0$ and $b=-4\tau^{-j}\ne0\bmod DO$.
Indeed their centres are $-1+2p$ and $1-2p$, $p\in DO$, and
$5\in DO$. Both layers fill a neighbourhood of internal zero in their
respective residues. The left layer uses the [decagon](walls-decagon.md)
of apothem $1+\varphi/2$ with normals $\pm\zeta^h$ and the
[one-sided tie rule](walls-offset-shift.md) of adding a small
$(-1)^j\epsilon$ to $z^\star$. For the right layer only strict
interior filling is needed. It follows also by shifting the observer
from $-1$ to $9$, a fixed weight-zero offset $5$ in the cost test.
For the left and right centres this replaces $p$ by $p-5$ and $p+5$
respectively, changing lengths by a bounded amount. The
[right-layer strict tests](walls-coset.md) therefore persist, and
the [offset calculation](walls-offset.md) resolves the left ties.

**Reading the hidden residue.** Mark a source site when it belongs to
$a+d(\ell-\varphi Z)$, choosing $\ell\in O$ with $\ell^\star$ near
$-u$. Such choices exist by density. Both residues
$\ell,\ell-\varphi b$ in the $y$ coordinates contribute relatively
dense marks because their open internal cores meet the strict window
of $X$ near $c$. They are the only marked residues modulo $F$. From
any centre $x$, the set of marked offsets modulo $F$ in a sufficiently
large fixed ball is precisely this pair in physical coordinates minus
$x$. A translation stabilizing the pair either fixes both points or
exchanges them. Their difference has order five, ruling out exchange.
Thus the observer knows $x-a\bmod F$, and can reject points outside
$a+dO$. This gives arbitrarily small limiting error by internal
localization.

**Exact selection when $u=0$.** Set $\ell=0$. Use the one-sided model
with the signed real shift of parity $j$. The left layer in $y$
coordinates has its internal test scaled by
$(-\varphi)^\star=\tau>0$. Its decagon $B$ has apothem
$\tau(1+\varphi/2)=\sqrt5/2$ and circumradius
$\sqrt5/(2\cos(\pi/10))<\varphi\cos(\pi/10)$. Thus $B$ is strictly
inside $H$. Every such left marker lies in the strict source window.

For a target layer $s$ write a supporting equation of its pentagon as
$2\operatorname{Re}(\bar n y^\star)=b_s$ with outward normal
$n=\pm\zeta^h$. Take an incident vertex $y_0^\star$ with $y_0$
of residue $s$. Indeed the preimages of $\zeta^h$ and $\varphi\zeta^h$
are $\zeta^{3h}$ and $-\tau\zeta^{3h}$ of residues one and three,
and negation supplies the other two. Choose $w\in DO$ by
$$
  w^\star=n\sqrt5(-\zeta-\zeta^2).
$$
The doubled projection on $n$ is $\sqrt5$ and $\sqrt5=2\varphi-1$
vanishes modulo $D$. Put $v=w-y_0$. The offset $dv$ sends
$x=a+dy$ to a candidate left marker, since $y+v\equiv0\bmod DO$.
The target supporting line now coincides with the pullback of the
$n$ side line of $B$. We may vary $w^\star$ tangentially by
$n(\zeta-\zeta^{-1})\mathbb Z[\varphi]$, dense on that line of
directions and still in the star of $DO$.

At any given point on the target side choose this variation so that
the point maps strictly inside the relative side of $B$. On a small
neighbourhood the other sides of $B$ are slack. The single offset test
then reads exactly the desired half-plane, including its boundary
choice. Indeed the real perturbation has unchanged sign under the
positive star scaling. A positive test always gives a source site,
and the wrong exterior residue cannot cause a false positive. At a
corner use both incident tests. Away from the boundary the answer is
locally constant. Cover the compact possible $y^\star$ region by these
open neighbourhoods, separately per residue, and take a finite subcover.
A sufficiently large unmarked patch makes the compatible internal set
smaller in diameter than a Lebesgue number of the cover. One can thus
choose a valid neighbourhood from that patch and the decoded residue.
Increase the observation radius to include the finitely many marked
offsets. This proves exact fixed-radius selection.

On any fixed crop take the exterior stage sufficiently late **in the
specified phase**, including the enlarged neighbourhoods. Then the
same mark tests agree by local stabilization. This differs from the
[four-stage unregistered extraction](walls-observer-penrose.md), which
constructs the tiling without a supplied interior zoom. Exactness here
uses $u=0$ and the registered placement.

**Generic failure of exactness.** Fix $W,a,d$. For almost every $u$
for which the target fits, no finite patch of this marked source
gives zero limiting error, even allowing the choice of $\ell\in O$
and the phase to depend on $u$. Indeed on a fixed fine residue the
possible source and overlay tests have supporting lines from a
countable list independent of $u$. The offsets come from $DO$,
the registrations and phases are countable, and the overlay residue
at a queried offset is fixed by the centre residue and offset.
Equality of a given small pentagon edge line with one listed line
restricts $u$ to at most a line in the shift plane. Away from this
null set, for any fixed radius take a point of that edge avoiding
the finitely many actual test lines. On a small disk there the marked
patch is constant but the target differs on its two halves. Both have
positive density. This statement can be vacuous when the only shift
that fits is a prescribed contact placement.

## Exact controls and limitations

Run [the Lean script](../../scripts/walls/GoldenLocal.lean) after building
`TDCSG.Walls.GoldenLocalRadius` and `TDCSG.Walls.PenroseDefect`.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/walls/GoldenLocal.lean
```

The public examples exhibit actual collisions for the odd one-sided
tiling placed by $2D$ inside the closed disk window of radius 20, and
linear separation there. The seven axiom checks use only
`propext`, `Classical.choice` and `Quot.sound`. The following
counts are executable controls, outside the formal proof.

Take $d=2D$, $a=-D$, $u=-1/2$, positive real infinitesimal and
$\lambda=2\varphi^3/\sqrt5$. This is the matched placement avoiding
all source contacts. Its **source** uses the open decagon because
$\lambda'=2\tau^3/\sqrt5>0$ and the
[boundary lower bound](walls-zoom-boundary.md#exact-minimum-after-contraction)
holds at every radius. Use $q=x/D$ for both distances and offsets.
The internal test is $q^\star\in\operatorname{int}(2H)$. Class one
has $q=-1+2y$, so the target tests $q^\star/2$ with residue
$(q+1)/2\bmod DO$.

To reproduce the search, write $q=u_1+\zeta u_2$ with
$u_i=A+B\varphi$. These coordinates span $O$ since
$\zeta^2=\tau\zeta-1$. For $|q|\le L$, $|u_i|\le L/\sin(2\pi/5)$
and $|u_i'|\le2\varphi/\sin(\pi/5)<6$. Thus
$|B|\le L/2+3$ and $|A|\le L+9$. The script compares exact quadratic
integers and orders the offsets by the four integral coordinates, an
order invariant under translation. It gives the true coarse class for
free. The final column uses the best possible table **trained and scored
on that same crop**. At $s=0$ it is the constant decision in class one.

| $L$ | $s$ | All sites | Target | Small-union errors | Class-one patches | Best table errors |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0 | 643 | 63 | 33 | 1 | 63 |
| 8 | 1 | 643 | 63 | 33 | 86 | 23 |
| 8 | 2 | 643 | 63 | 33 | 136 | 0 |
| 16 | 0 | 2691 | 251 | 151 | 1 | 251 |
| 32 | 0 | 10919 | 987 | 591 | 1 | 987 |
| 64 | 0 | 43973 | 3951 | 2363 | 1 | 3951 |

The small-union column uses actual internal coordinates to check the
area calculation. It is not an input to the patch table. A perfect
lookup at radius two on the first crop demonstrates why finite
training success cannot prove uniform selection.

A separate breadth-first search uses $r=25/8$, $T=\varphi^6=5+8\varphi$,
$L=8$. In unscaled $q$ coordinates the legal successors about $c=\pm1$
are $\zeta q+c,\zeta^{-1}(q-c)$ after the disk test $|Dq-c|\le r$.
Expand outside the crop too. The prescribed $N=\lfloor\lambda T\rfloor$
is 67. One extra letter already includes the whole limiting crop and
adds extra sites.

| Depth | Global sites | Crop | Common with 643 limiting sites |
|---:|---:|---:|---:|
| 67 | 32653 | 639 | 639 |
| 68 | 33591 | 683 | 643 |
| 69 | 34515 | 683 | 643 |

The patch argument uses the acceptance domains and translated cuts
studied by [Koivusalo and Walton](https://arxiv.org/abs/1907.13382).
See also [Walton on labelled windows](https://arxiv.org/abs/2301.06997),
[Mazáč on Penrose frequencies](https://arxiv.org/abs/2212.09406) and
[Koivusalo, Lagacé, Björklund and Hartnick on discrepancy](https://arxiv.org/abs/2401.01803).
Here the growing collection of cuts, hidden finite quotient and uniformity
over all decisions matter. Counting each possible neighbour separately
loses the sublinear range. Counting individual patch types separately
also risks multiplying the error by their number.

[Hearn and collaborators](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8)
mention quasicrystals beyond criticality. The original seed, calibration,
sampling and selection in [the reported picture](../physics.md#1-three-different-senses-of-quasicrystalline-order)
remain unknown. The large-radius theorem concerns a specified complete
signed-depth photograph. It does not settle the image just above
criticality, a time-ordered trajectory, a finite isolated rhomb patch or
arrow decoration. [Unfiltered crop edits](walls-golden-crop.md) and
[embedding a prescribed crop](physics-single-seed.md) answer different
questions. Useful next tests are to measure the least distinguishing
radius along the golden subsequence, determine whether the logarithm
in the uniform estimate is necessary, and test exact registered
selection for nonzero shifts and noisy offsets.
