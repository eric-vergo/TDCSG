# A tensor test for disk continuation

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol

Assign one independent bit to each orbit seen in a
finite sample. The planar weight of this tensor detects the fivefold exit
even from two observations. Over a whole orbit its supremum distinguishes
a hexagon from a stadium. The linked Lean proofs cover
the transport equations, cut ranks, planar integrals, both perimeter
values and restricted forms of the two-error bound. We distinguish these
from the general spectral results in OpenAI's
[*Arithmetic tensor geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
See also the [holonomy theorems](holonomy.md).

## One bit per observed orbit

Use the [fivefold system](algebraic-continuation.md) at radius $r>0$.
Choose strict moves, closed moves or the analytic hull. On a finite
nonempty set $F$ of points, take the partition $\mathcal C$ obtained by
intersecting full orbits with $F$ and discarding empty intersections.
Paths may leave $F$. Include the identity at every point.

At $x$ use the two holomorphic germs $1,(z-x)^5$ as basis vectors
$e_{x,0},e_{x,1}$. An affine arrow $z\mapsto y+u(z-x)$ has $u^5=1$.
Pullback by its inverse preserves the bit, since $u^{-5}=1$.
See [`transport_bitGerm` and `represented_bitGerm`](../TDCSG/Tensor/PhaseTaylor.lean).
At closed contacts we use the global affine formula of the active word.
No legal neighborhood of the contact is assumed. The bits describe
transport between marked points. They need not glue to a single
holomorphic invariant on the union.

Sum over all assignments constant on each class. Regrouping factors gives

$$
 Y_F=\sum_{\sigma:F\to\{0,1\}\ \mathrm{compatible}}
       \bigotimes_{x\in F}e_{x,\sigma(x)}
 =\bigotimes_{C\in\mathcal C}
       \left(\bigotimes_{x\in C}e_{x,0}+\bigotimes_{x\in C}e_{x,1}\right).
$$

Each parenthesis is a binary diagonal tensor. Write $\Delta(C)$ for
half the perimeter of its convex hull, taking zero for a point and
length for a segment. For a cut $U$ form a matrix by using the coordinates
at $U$ as rows and the remaining coordinates as columns. Its rank $r_Y(U)$
is $2^k$ when $k$ classes meet both sides. Indeed each assignment to
the crossing classes gives one independent block of ones, with the
internal bits free to vary. More generally the rank is the product
of the sizes of the shared alphabets crossing the cut.
See [the rank proof](../TDCSG/Tensor/Shared.lean).

For nonzero $Y$ write $H_{\rm cut}(Y)$ for `cutValue`, half the integral
of $\log_2 r_Y(U)$ over directions $0\le t\le\pi$ and thresholds
$h\in\mathbb R$, with $U=\{x:\operatorname{Re}(e^{-it}x)>h\}$.
Each bit contributes on an interval of thresholds of length equal to
the projected width of its class. Consequently

$$
 H_{\rm cut}(Y_F)=w_F=\sum_{C\in\mathcal C}\Delta(C).
$$

The [Lean computation](../TDCSG/Tensor/Cut.lean) uses the integrated
width definition of $\Delta$. [Theorem 1.1 of the preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L219-L252)
assigns the same value to these products of shared indices by its
planar spectral systems. General tensors require care with this identification.

## Two points recover the endpoint threshold

[For distinct sites](../TDCSG/Tensor/OrbitDisk.lean) $x,y$ the weight is zero in separate classes and $|x-y|$
in one class. Thus for strict moves

$$
 d(x,y)=\inf\{r>0:w^{\rm strict}_{\{x,y\}}(r)>0\},
$$

with infinite value for an empty set. This is the
[endpoint ultrametric](../TDCSG/Continuation/RadiusEndpoint.lean).
At a finite threshold the closed weight tests attainment. The construction
forgets the slope, so it cannot distinguish words with the same endpoints
or give the minimum cost for a prescribed affine map. At fixed $F$ the
two-point tests already determine the whole partition.

Put $\theta=\pi/5$, $Q=i\tan\theta$, $S=2\sqrt{4-\sqrt5}$,
$c=B(Q)$ and $y=A(c)$, with $A,B$ clockwise about $-1,1$ respectively.
At $S$ both points are [interior](../TDCSG/Continuation/GermFiveExit.lean).
The [closed exit](../TDCSG/Continuation/FiveExit.lean) leaves the strict
orbit of $c$, and the [hull criterion](../TDCSG/Continuation/AnalyticHullExact.lean)
admits $A$ there. Since $|c+1|=S$, the chord gives

$$
 w^{\rm strict}_{\{c,y\}}=0,\qquad
 w^{\rm closed}_{\{c,y\}}=w^{\rm hull}_{\{c,y\}}
 =2S\sin\theta\approx3.12262 .
$$

## A geometric observable of one orbit

For a bounded [orbit](../TDCSG/Tensor/OrbitWeight.lean) $O$ define $W(O)=\sup_{\varnothing\ne F\subseteq O,\ F\ \mathrm{finite}}w_F$.
Each sample now has one class. The supremum uses separate finite tensors.
No infinite tensor or uniform approximation estimate in $F$ is required.

At $S$ the [strict orbit of $Q$](../TDCSG/Continuation/Five.lean)
is $N=\{\pm A^j Q:0\le j<5\}$. Its two shared vertices $\pm Q$
are interior to the convex hull. Indeed the other six are
$\pm\sqrt5$ and $\pm(5-\sqrt5)/2\pm 2i\sin\theta$ with independent
signs. They give two horizontal sides of length $5-\sqrt5$ and four
pentagon edges of length $2\tan\theta$. Hence

$$
 W(O_{\rm strict}(Q))=\Delta(N)=5-\sqrt5+4\tan\theta\approx5.67010.
$$

The [closed orbit](../TDCSG/Supercritical/FiveEndpoint.lean) is dense in
$K_S$. The hull orbit contains $y$ via $B,A$, hence contains the
[dense strict orbit of $y$](../TDCSG/Continuation/FiveExit.lean).
Both have convex hull closure equal to the stadium formed by adding a
closed radius-$S$ disk to $[-1,1]$. Consequently

$$
 W(O_{\rm closed}(Q))=W(O_{\rm hull}(Q))=2+\pi S\approx10.34489.
$$

For detail, twice the width of a convex polygon in a direction equals
the sum of absolute edge projections in that direction, by traversing
its two boundary chains. Integrating over angles $[0,\pi]$ gives perimeter
as the integral of width, also for a doubled segment. This proves
monotonicity and justifies taking all eight points above. Finite
$\varepsilon$-nets of $K_S$ from either dense orbit approximate its
width $2S+2|\cos t|$ uniformly to within $2\varepsilon$. Integrating
and halving proves the stadium formula. See
[`five_weights`](../TDCSG/Tensor/Hexagon.lean) and
[the geometric proof](proofs/tensor-geometry.md).

## Phases and Gaussian cuts

Label the germs $\zeta^a(z-x)$ by $a\in\mathbb Z/5$, where
$\zeta=e^{2\pi i/5}$. These germs span one dimension. For the code tensor
use the free vector space on the five phase labels, with independent
formal basis vectors $e_a$. A selected arrow of slope $\zeta^k$ imposes
$a_y-a_x=-k$. Consistent equations give an affine coset of a finite
abelian code. For a subgroup $C$ of a product of finite abelian groups,
the indicator tensor of any coset has cut rank
$|\pi_U C|\,|\pi_{U^c} C|/|C|$. Quotienting by the sum of the kernels
of the two projections separates the matrix into independent rectangles.
See [the code proof](../TDCSG/Tensor/Code.lean) and
[the phase specialization](../TDCSG/Tensor/Phase.lean).

For these cosets the preprint's [Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6481-L6525)
gives the spectral value

$$
 \frac{\sqrt{2\pi}}{2}\,\mathbb E_{g\sim N(0,I_2)}
 \int_{\mathbb R}\log_2 r(\{x:g\cdot x>t\})\,dt,
$$

where $r(U)$ is the matrix rank across the cut $U,F\setminus U$.
The [Lean Gaussian proof](proofs/tensor-gaussian.md) identifies this
integral with $H_{\rm cut}$ in the plane. Polar coordinates separate
the radial integral from the angular one because scaling $g$ scales
threshold lengths. Identification with every calibrated spectral system
uses the external theorem.

For the [phase equations](../TDCSG/Tensor/PhaseTaylor.lean) a
particular solution merely relabels the bases, leaving one common
five-valued index per connected component. A [primitive corner loop](../TDCSG/Continuation/Holonomy.lean)
makes the equations inconsistent, giving the zero tensor. The spectral
formula above applies only to a nonempty coset. A richer
experiment would retain arrow phases as additional variables and
impose cycle constraints before taking cuts. The placement of those
variables and the geometric information their cut ranks retain are open
design questions.

## Return orders from finite Taylor records

For two order-ten disks, sample marks in the earlier cores, the union of
active cores at thresholds $U_{10}\le s<r$. At each mark and each positive
degree $j\le D$, the coefficient label is zero or a tenth root of unity.
Require every strict motion of slope $u$ between marks to multiply the
degree-$j$ coefficient by $u^{-j}$. Paths may leave the sample. Returns
restrict the free slots to multiples of the component's return order $h$.
The marks of that component share $\lfloor D/h\rfloor$ independently
chosen labels.

Across a cut, each split component contributes $11^{\lfloor D/h\rfloor}$
to the rank. At $D=10$, two marks in the same strict component have rank
$11^{10}$, $11^5$, $11^2$ or $11$ for $h=1,2,5,10$ respectively. Marks
in different components have rank one. An order-ten component has rank-one
contribution on every cut at $D<10$. The integral of binary log rank weights
each component's half-perimeter by $\lfloor D/h\rfloor\log_2 11$.
[Taylor record proof](proofs/tensor-taylor.md) ·
[Lean rank and decoder](../TDCSG/Tensor/Taylor.lean) ·
[Independent review](proofs/referee-report-taylor-separation.md)

## Recovering the sampled class polygons

Keep the individual rank readings from open half-plane cuts of a known
finite sample with distinct marks and no three collinear. For each
pair, take the line through the two marks and move it slightly to test
all four choices of including those marks. The finite difference of
base-eleven rank exponents gives the class weight on a supporting edge,
twice the weight on an isolated pair, and zero on other pairs. The
positive differences join exactly the extreme vertices of each visible
class. The weighted hulls of the positive nonsingleton classes determine
the entire half-plane table. At depth ten their weights give the strict
return orders in the earlier cores.

A mark inside two class hulls can change classes while retaining every
half-plane reading. The seven-mark example demonstrates this for weighted
partitions. A single direction with distinct projections suffices to
recover positive nonsingleton memberships if two parallel boundaries
can be moved independently. Comparing their strip readings locates each
mark's next class member in projection order.
[Polygon and strip proofs](proofs/tensor-polygon-cut.md) ·
[Independent review](proofs/referee-report-polygons-clocks.md)

## What survives two errors?

Let $Y$ be a real tensor of shared indices, including the bit products
above. Suppose $Y=Z+G+E$ in real coordinates with

$$
 Z\in2^{-b}\mathbb Z,\qquad G\in2^q\mathbb Z\quad\text{entrywise},
 \qquad \|E\|_F\le\epsilon\|Y\|_F,
$$

where $b\ge0,q\ge1$ are integers and $0\le\epsilon<1$. The norm is
Frobenius. On every cut the [rank bound](proofs/tensor-robust.md) gives

$$
 r_Z(U)\ge \rho\,r_Y(U),\qquad
 \rho=(1-\epsilon^2)
 \frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
$$

The proof selects an identity block of size $r=r_Y(U)$ with squared
error at most $\epsilon^2r$. There $I-E$ has rank $s\ge(1-\epsilon^2)r$
since $E$ fixes its kernel. A nonzero size-$s$ minor of $Z+G$ has
absolute determinant at least $2^{qs-(q+b)r_Z(U)}$ by expanding rows
and using the two grids. The Frobenius bound and arithmetic-geometric
mean inequality on the squared singular values give the upper bound
$(1+\epsilon/\sqrt{1-\epsilon^2})^s$. Comparing proves the claim when
the numerator is positive. Otherwise the claim follows from nonnegativity.

**Common cut profile.** Suppose $\rho>0$ and $Z$ is a sum of $M\ge1$
complex tensors. Require one shared tensor $T$ on the sites such that
on **every site cut** each summand has rank at most $r_T(U)$. This holds
for arbitrary separate local linear maps on copies of $T$. Rank
subadditivity and extension of scalars give $\rho r_Y(U)\le M r_T(U)$.
Only cuts separating target sites require an overhead. Integrating gives
[`Approx.cutValue_le`](../TDCSG/Tensor/SharedSum.lean),

$$
 H_{\rm cut}(Y)\le H_{\rm cut}(T)+
 \Delta(\operatorname{sites}(Y))\log_2(M/\rho).
$$

For a product of wires, each index shared by two sites contributes their
distance times the binary logarithm of its alphabet size. Apply the
inequality to $Y^{\otimes n}$ at fixed sites with $b_n/q_n\to0$,
$\epsilon_n\to0$ and $\log_2 M_n=o(n)$. Then $\rho_n\to1$, so any common
wire profile $T_n$ costs at least $nH_{\rm cut}(Y)-o(n)$.
[`common_profile_bound`](../TDCSG/Tensor/SharedLimit.lean) allows the
profile to vary with $n$. For [two sites](../TDCSG/Tensor/RobustLimit.lean)
one cut suffices, so the bound holds for some actual summand's wire
product even when the products differ.

**Different wire products.** With ordinary norm error, a single summand
retains a fraction $(1-\epsilon^2)/M$ of the target rank simultaneously
on any disjoint or nested family of cuts. Lean proves the weighted bound
for site restrictions of unrelated shared sources. Collinear sites and
three-site placements give their planar prices. A written uncrossing
argument extends the planar conclusion to a single target support and to
noncrossing support hulls in strictly convex position. Two crossing cuts
can fail the simultaneous rank test at zero error.
[Laminar cuts](proofs/tensor-laminar.md) ·
[Independent review](proofs/referee-report-radial-laminar.md)

[Replicating the crossing example](proofs/crossing-power.md) separates
geometric cuts from choices made independently on each register.
For $t$ copies at the same four positions, the best summand in the
product expansion retains a fraction $4^{-\lceil t/2\rceil}$ of the
target rank simultaneously on the two specified plane cuts. Allow a
separate cut per copy and the fraction falls to $4^{-t}$. Only
constant choices come from one line on these coincident placements.
The expansion has $2^t$ terms. Multiplying by that count leaves a
factor of one for even $t$ and one half for odd $t$ on the two plane
cuts. This concerns ranks in the specified expansion.

On a laminar family, the exact rank result holds over every field.
Lean also allows unbounded integer multiples of $2^q$ as error in
characteristic zero. With both errors present, the additional cost in
the sum of rank ratios is at most $4^b\epsilon^2\|Y\|_F^2/r_Y(U)$
for any available cut $U$. If $U$ splits every used label, a written
sampling argument gives the asymptotic tree price bound for $b_n=o(n)$
with vanishing relative error and subexponentially many terms.
[Arithmetic rank bounds](proofs/tensor-laminar-field.md) ·
[Independent review](proofs/referee-report-gates-fields.md)

A sufficiently large modulus removes the common splitting requirement.
For $h\ge1$ disjoint or nested cuts take $t=4h\ell$ with $\ell$ at
least the square of every target cut rank. Suppose the sum of $m\ge1$
complex terms has mesh $2^{-b}$, the divisible error has step $2^q$,
and the relative Frobenius error is at most $1/256$. When
$2^q>4\cdot2^b t^{2h}\|Y\|_F^2$, Lean gives one term retaining at
least $2^{-16h}/m$ of every target rank. For local restrictions of
shared sources, the weighted log-rank loss is at most
$(16h+\log_2 m)$ times the total cut weight. Three independent
28-bit wires on a triangle give rank at least 128 at all three
vertices in one of two terms for $b=100,q=882$. With a compatible
cut splitting every used label, combining this bound with sampling
on paper covers $b_n/q_n\to0$ with $q_n\ge1$ under the same vanishing
error and term growth assumptions.
[Permutation proof](proofs/tensor-laminar-power.md) ·
[Independent review](proofs/referee-report-power-grid.md)

The full planar conclusion with both errors remains external. A dominating
profile may cost more than every summand.
[Corollary 1.2 of the preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L261-L270)
The bounds measure tensor approximation cost. They give no physical wire
count or bound on the number of disk turns.

For a fixed nontrivial cut, rank is additive on direct sums, multiplicative
on grouped tensor products and monotone under local restrictions.
[The spectral construction](../TDCSG/Tensor/Spectral.lean) uses these
laws for individual cuts and handles the two-site calibration. Integrating
log ranks causes a problem. On a unit equilateral triangle put one
binary wire on $AB$ and one on $BC$ in separate summands. Their
one-site ranks are $(2,2,1)$ and $(1,2,2)$. The direct sum gives
$(3,4,3)$. Exponentiating the normalized integrated log ranks thus
gives $36^{1/3}$ instead of $2\cdot4^{1/3}$, violating additivity.
See [the cut calculations and remaining target](proofs/tensor-cuts.md).

[The spectral proofs](proofs/tensor-spectral.md) derive the finite sum
bound for any spectral point. They also give a Lean counterexample on a
line. Two adjacent wires of size $q>1$ in separate blocks have integrated
values $\log_2 q$ each, yet the value of their sum is
$2\log_2(q+1)>\log_2 q+2$. The span of the three sites is two.
