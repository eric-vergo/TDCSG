# Exact depth at the zoom boundary and covering by complete Penrose tilings

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Start at zero in the closed fivefold interior action about $-1,1$.
A letter is a clockwise turn through $2\pi/5$ or its inverse, fixing the
exterior. Use all endpoints $D_N(r)$ of at most $N$ letters. Write
$\zeta=e^{2\pi i/5}$, $D=1-\zeta$, $E=\zeta D$, $O=\mathbb Z[\zeta]$,
$M=2EO$, $\tau=\varphi-1$ and $\zeta^\star=\zeta^2$. Fix $\lambda>0$
and take $T=\varphi^j$ through multiples $j$ of a fixed even period
with $T\equiv1\pmod M$.
Consider $T D_{\lfloor T\lambda\rfloor}(r)$ on bounded physical sets,
then take densities in expanding physical disks in an infinite local limit.

* At $r\ge200$ the minimum depth of each fixed class point scaled back
  by $T$ eventually has an exact formula. It gives local convergence
  even at singular scales.
* The [single-tiling density optimum](walls-depth-decagon.md#the-fraction-belonging-to-a-penrose-tiling)
  is attained at every left-continuity radius in that theorem, including
  all $r\ge25/8$. A change of affine class avoids every contact.
* For $r\ge25/8$ the least missing fraction with at most $m$ complete
  embedded tilings is $\Theta(1/m)$. Countably many cover the interior.
  At $r\ge200$ they can cover every point.

These are written proofs. [ZoomBoundary.lean](../../TDCSG/Walls/ZoomBoundary.lean)
proves the integer minimum, the actual-word lower bounds and a sharp
example. The asymptotic scheduling, window geometry and density
arguments are on paper. The radius 200 is a sufficient bound.
[Independent review](referee-report-zoom-qubit.md)

## Exact minimum after contraction

Let $K$ be the outer decagon of the [signed-turn argument](walls-depth-decagon.md#an-upper-bound-from-signed-turns).
For $x\ne0$ in $A_h=\zeta^h-1+M$, let $q$ be the unique positive
number with $x^\star\in\partial(qK)$. Then $q\in\mathbb Q(\sqrt5)$.
Write $q'$ for its quadratic conjugate. Define $\delta=1$ at either
corner in direction $\pm\zeta^4D^\star$, and $\delta=0$ elsewhere.
For all sufficiently large $j$ depending on $x$, the least signed depth is
$$
 L_r(x/T)=Tq+T^{-1}q'+\delta\qquad(r\ge200).
$$
For those same sufficiently large $j$, the right hand side is a
lower bound at every radius. At $x=0$ the
depth is zero. The correction concerns just the two directions whose
three-edge paths miss slope one, indexed by zero.

Delete idle letters. Read the word backwards, accumulating its affine
suffix $z\mapsto uz+p$ from $(u,p)=(1,0)$. Prepending a letter about
$c=\pm1$ changes the slope to a neighbour $u'$ on the five-cycle and
adds $(u-u')c$ to $p$. For the inverse itinerary starting at $x/T$
the test centre in starting coordinates is $p+uc$. Indeed undoing
the suffix leaves $(x/T-p)/u$ and each turn preserves distance to
its own centre. Thus edge $l$ between $l$ and $l+1$ adds either
sign of $D\zeta^l$ independently of traversal direction. The final
$p$ is $x/T$. For a final slope $\zeta^k$, reducing each increment modulo
$M=2DO$ removes the centre sign. The increments telescope to
$1-\zeta^k$, congruent
to $\zeta^k-1$ since $1-\zeta^k\in DO$. Thus $k=h$ modulo five by the
[five disjoint affine classes](walls-depth-window.md), since scaling
back by $T$ preserves each class.

Take integer counts $a_l$ satisfying $\sum a_l\zeta^l=x/(TD)$.
They exist since $T$ is a unit and $x\in DO$. The only freedom is
a constant integer shift by the fifth cyclotomic polynomial.
Subtract the median. Each of the two pairs of low and high entries
already minimizes its sum of absolute values under shifting, by
the triangle inequality. Shifting by $s$ costs at least $|s|$ more
from the middle entry alone. Thus $\sum|a_l|$ at median zero is the
unique coordinate minimum. Equality in actual depth permits neither
cancellation nor idle letters.

The parities of $|a_l|$ give odd degree exactly at the endpoints
$0,h$ if distinct and even degree everywhere if equal. Indeed
$x/T\in A_h$ and $(\zeta^h-1)/D=-\sum_{l=0}^{h-1}\zeta^l$.
After subtracting this vector and twice a representative of the
remaining element of $O$ divided by two, only a constant shift
remains. Complementing all edge parities leaves every degree unchanged.

Before subtracting the median, subtract the mean instead. Fourier
inversion gives the entries
$$
 T b_l+T^{-1}b_l',\qquad
 b_l=\tfrac25\Re(\zeta^{-2l}x^\star/D^\star).
$$
Indeed the nonconstant modes are the two projections and their
conjugates. The real part belongs to the real quadratic subfield,
$T^\star=T^{-1}$ and applying star twice conjugates complex numbers.
Equalities among $b_l$ therefore persist in $b_l'$. Eventually the
order including all ties agrees with that of $b$. With
$B_l=b_l-\operatorname{med}(b)$ the integer counts become
$a_l=TB_l+T^{-1}B_l'$. In particular zeros stay exactly zero.

The vector $B$ has physical projection zero and internal projection
$x^\star/D^\star$. Those four real conditions leave only constant
shifts by the same Fourier inversion. The outer decagon is the
image of the physical kernel cut by the unit absolute-sum ball,
with the sign immaterial by symmetry. Minimization at the median gives
$$
 q=\sum |B_l|,\qquad q'=\sum \operatorname{sgn}(B_l)B_l',
 \qquad \sum|a_l|=Tq+T^{-1}q'.
$$
Conjugation acts on the signed linear expression with fixed signs.
In particular $q'\ne0$ and it can be negative.

At a vertex in direction $\pm\zeta^{2i}D^\star$, $B$ is proportional
to $(1,-\tau,1)$ on edges $i-1,i,i+1$ modulo five. Their star sum
for this triple is $-\sqrt5\,\zeta^{2i}$. Neighbouring vertices use
triples shifted by one index with opposite overall signs, since
$-\zeta^2$ has argument $-\pi/5$. The shared signs agree. A positive
combination has two positive and two negative entries and one zero,
hence is already the median representative for a side interior.
Its path spans all five nodes. A vertex path misses node $i+3$.
If it misses either $0$ or $h$, the parity condition forces $h=0$
and $i=2$. This proves the equivalence to the path test. In that case
no shortest coordinate walk can start, giving the extra unit lower
bound. The three counts are even by parity on a path.

In Lean, `medianCounts_add_le` and `switchLength_eq_medianCounts_iff`
prove minimality and uniqueness. Here `switchLength` is used solely
as the sum of absolute integer coordinates. The theorems
`medianCounts_le_depth`, `medianCounts_lt_depth` and
`missing_triple_depth` bound actual signed words. For counts
$(0,2,-2,2,0)$, `missing_triple_seven` proves depth exactly seven
for $r\ge15$. With capitals denoting inverse turns, the word is
$A B A b A B A$ and the realized counts are $(-1,1,-3,1,-1)$.

## Scheduling with the exact budget

When $\delta=1$, subtract the common sign of the two outer entries
from all five counts. This loses one unit on each outer edge, gains
one on the middle edge and introduces both missing edges once.
The net cost is one. Use the resulting counts, all odd, on a full
cycle from zero back to zero. In other cases keep the median counts.

Choose an interior node of a triple, using the common interior node
when there are two. Reserve paths to that node from zero and from
there to $h$. In the unshifted case use the simple paths in the
support. In the shifted case split a single lap of the cycle there,
so each newly introduced edge is used exactly once. The two paths
use at most two copies per edge. Set aside the final path until last.

For each triple the leading unsigned counts in $TB$ are
$(L,\tau L,L)$ with $L\to\infty$. Starting at the chosen node take
$$
 b=\lfloor\tau L/2\rfloor-2,\qquad
 k_s=\lfloor s\varphi\rfloor-\lfloor(s-1)\varphi\rfloor
 \quad(1\le s\le b).
$$
In block $s$ make $k_s$ round trips on the adjacent outer edge,
cross the middle, repeat on the other outer edge and cross back.
The prescribed sign is available on each step. After $s$ blocks
the displacement from the start of that group has norm
$2|D|\,|\tau\lfloor s\varphi\rfloor-s|<4$, since
$\zeta+\zeta^{-1}=\tau$. Each block has at most ten steps of
size $|D|<2$. The second triple starts at the same node.

Before the reserved paths and the optional shift the remaining
outer counts per triple lie in $[4\varphi,6\varphi+2)$ since they
are $L-2\lfloor b\varphi\rfloor$. The middle deficit lies in
$[4,6)$. The conjugate corrections tend to zero. Even losing two
reserved copies and one shift unit leaves every original edge
positive. All residual counts are even by the path parity and the
closed blocks. They are connected on the original support. At most
$2(12+6+12)+5=65$ steps remain for large $j$. The conjugate errors
sum to less than one in absolute value and the optional shift adds
just one to the total length. Traverse these by an Euler
circuit at the chosen node, then take the final reserved path.

The initial and final paths each have length at most four. The two
groups add less than eight net displacement and an unfinished block
adds at most twenty. The residual circuit adds at most $130$.
Including one for the pulled centre and one for the small starting
point gives a bound below $200$ throughout. All tests are strict.
The final affine suffix sends zero to $x/T$, proving the formula.

Thus at $q=\lambda$ no point occurs if $\lambda'>0$. For
$\lambda'<0$, $T\lambda+T^{-1}\lambda'$ equals $\lfloor T\lambda\rfloor$
eventually, as it is an integer less than one below $T\lambda$.
Exactly the sites with $\delta=0$ occur. The finite candidate
argument in the [zoom theorem](walls-depth-decagon.md#golden-zoom-and-a-density-constant)
gives agreement on each bounded physical set. At singular scales
one extra letter admits the missing corners for negative conjugate,
and two extra letters suffice for every boundary site of either sign,
in this local-limit sense.

## Attaining the one-tiling optimum without using the boundary

Here let $K=K_r$ at **any** left-continuity radius
$r>\sqrt{3+\varphi}$ of the [density theorem](walls-depth-decagon.md).
Let $P$ be the regular pentagon spanned by the fifth roots and
$H=\operatorname{conv}(\varphi P\cup-\varphi P)$. Use the
[four windows](walls-penrose-window.md) $W_s=P,-\varphi P,\varphi P,-P$
on the four nonzero residues $s$ modulo $DO$. For translation $a$,
multiplier $d$ and internal displacement $u$, the test for $a+dy$
is $y^\star+u\in W_s$ with $y\equiv s\pmod{DO}$. The windows in
zoom coordinates are centred at $a^\star-d^\star u$.

At singular $u$ take a one-sided limit of generic displacements
$u+\epsilon v$ with $\epsilon\downarrow0$. Choose $v$ transverse to
every edge, so each label test stabilizes. Avoiding the countably
many supporting lines in the [genericity condition](walls-pentagrid.md#why-a-crossing-involves-exactly-two-families)
excludes at most countably many parameters. Finite candidates in
bounded crops, enlarged by the tile diameter to include crossing
tiles, give a complete tiling as the local limit of generic ones.
An inward direction for inclusion is measured at $y^\star+u$ in
$W_s$, since $u$ is **added** in that test.

Let $H_0$ be the inscribed decagon with a vertex along $E^\star$
from the density theorem. Choose $d=2E\varphi^k$ for any integer
$k$ and match $d^\star H=\lambda H_0\subseteq\lambda K$.
Take $a=\zeta-1$ and $u=a^\star/d^\star$. The four pentagons
touch the decagon boundary only at outer tips. Each tip
$\pm\varphi\zeta^l$ is the star image of $\mp\tau\zeta^{3l}\in O$.
Thus in zoom coordinates every possible contact has physical
preimage in $dO=M$. But the tiling lies in $a+M$, disjoint from
$M$ because $-D\notin 2DO$. Every selected vertex is strict in
the zoom window, for every one-sided choice. With index one the
density formula gives the maximum
$$
 \frac{|H_0|}{5\sqrt5\,|K|}.
$$
It is $1/(5\sqrt5)$ for every $r\ge25/8$. This matches the window
size by choosing $\lambda$ and makes no claim at an arbitrary fixed
$\lambda$.

For comparison, at $r\ge200$ take $k=1$ and $a=u=0$. The matched
scale is $\lambda=2(2+\tau)/\sqrt5$, since
$|\varphi^\star|=\tau$. Thus $\lambda'=-2(2-\varphi)/\sqrt5<0$.
Only two antipodal tips are forbidden. Choose $v$ nearly perpendicular
to their radial lines **after pulling back by** $d^\star$. Neither
inward cone, of half-angle $54^\circ$, contains $v$. This also
attains equality, now in the translation class.

## Sharp rate for covering with complete tilings

Fix any infinite zoom limit at $r\ge25/8$, including any boundary
choices allowed by the density theorem. Normalize its internal
decagon $W$ to circumradius one. Let $e_m$ be the infimum of the
fraction of points missed by at most $m\ge1$ complete generic or
one-sided four-window Penrose tilings contained in the zoom. Allow
arbitrary similarities, internal displacements and overlap. We prove
$e_m=\Theta(1/m)$ with absolute constants.

The [rhomb obstruction](physics-single-seed.md#a-restriction-on-rhomb-scale-at-every-radius)
and density theorem put each tiling in one class with $d\in M$,
$a\in O$, after absorbing reflection by conjugation. The four
window closures span a regular decagon inside $W$. For a finite
union pass to a common finite-index ideal of the lattices, for
instance the intersection of their $dDO$ with $M$. On each coset
Boolean combinations of polygon windows give the densities by
area. Changes on the finitely many edges have zero density.

Fix one side normal of $W$. A smaller decagon of radius $b$ has
support relative to its centre at least $b\cos(\pi/10)$. In each
of its four pentagons at most one vertex can project above
$b\cos(\pi/5)$ relative to the centre by angular spacing.
Set $c=\cos(\pi/10)-\cos(\pi/5)>0$. All but a chosen highest
vertex have deficit at least $bc$ from the supporting line of $W$.
In the strip of width $\epsilon$ any convex combination has weight
at most $\epsilon/(bc)$ off that vertex. The cap therefore fits
inside a disk of radius $2\epsilon/c$, even for very small $b$. Here the bound follows by multiplying the
weight off the chosen vertex by the diameter bound $2b$.
Containment of the other windows is essential to this estimate.

The strip in $W$ has area at least $c_1\epsilon$ for sufficiently
small $\epsilon$. Even ignoring cosets, $4m$ caps cover at most
$16\pi m\epsilon^2/c^2$ of it. Take $\epsilon=c_2/m$ with a small
absolute $c_2>0$. The uncovered internal area is missed in all
five classes, giving the required lower bound.

For the upper bound use only $d=2E\varphi^k$, $k\in\mathbb Z$.
Their normalized internal decagon radii form a geometric progression
and $dO=M$. At distance at least $t$ from the boundary choose
$t/(4\varphi)<b\le t/4$. Even after a small centre adjustment
all windows are strict in $W$ and the smallest pentagon contains
a disk of radius $c_3t$ around the designated point, for example
$c_3=\cos(\pi/5)/(8\varphi^2)$. The first layer reads
$a+d+DM$. Choose $a$ for each of the five subcosets modulo $DM$
in each of the five classes. Generic $u$ can place every centre as
close as desired. These 25 tilings cover every zoom point over that
little disk.

The layer of distances in $[t,2t]$ takes $O(1/t)$ such disks.
A maximal $c_3t$-separated subset covers, and its disjoint
half-radius disks lie in an enlarged layer of area $O(t)$.
Sum over $t=2^{-j}$ for $1\le j\le J$. The $O(2^J)$ tilings
miss at most a collar of relative density $O(2^{-J})$. Choose the
largest $J$ allowed by the constant in the cost bound, adjusting
the estimate for small budgets. This proves the upper bound.
Taking all layers gives a countable cover of the strict interior.

## Including every boundary point

At $r\ge200$ take any included boundary point $x$. On a side
interior, fit a sufficiently small $d^\star H$ with a single tip
touching at $x^\star$. The internal projection of $M$ is dense,
so choose $d\in M$ with $d^\star$ small and in an open angular
interval where one tip projects strictly highest on the outward
normal. Place that tip at $x^\star$ by translation. The diameter
can be made smaller than the distance to every other supporting line.
At a corner use a small homothetic copy with $d=2E\varphi^k$
for large $k$, touching that corner. Any further contacts lie in side interiors, all included
since the corner requires $\lambda'<0$.

The chosen tip $\varphi\zeta^l$ has physical preimage
$y=-\tau\zeta^{3l}$ of residue $3$, since $\tau=\zeta+\zeta^{-1}$.
The negative tip has residue $2$. These are exactly the required
outer layers. Set $a=x-dy$, $u=0$ so the scaled tip lands at $x$
and the whole tiling lies in its class. Take a generic one-sided
direction strictly inward at that tip. The selected tiling contains
$x$ and stays in the zoom. Taking one per boundary point completes
the countable cover since $O$ is countable. No finite union has
full density.

Below the scheduling bound, an unresolved case is simultaneous
admission of a corner and the nearby side contacts needed by a
homothetic copy. A useful test is to compare the shortest legal
words for the corner and both adjacent tips under the same zoom.
