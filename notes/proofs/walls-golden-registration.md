# Registration and ambiguity in the fivefold photograph

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A fixed phase can read a dense countable family of shifts exactly. Repeating
that phase with other translations cannot enlarge the family. Four distinct
phases can. At index five the source itself can supply missing edge tests.
The counting error for a circular crop is linear in the ratio of the patch
radius to the crop radius, with no logarithm.

[Lean](../../TDCSG/Walls/GoldenRegistration.lean) proves the trace arithmetic,
including reconstruction, the strict gain from all residues, the lattice hit
test and the spectrum of the five source classes. The local decoding,
necessity, tie comparisons and discrepancy bounds below are written proofs.
The [finite search](../../scripts/walls/GoldenRegistration.lean) tests an actual
orbit separately.

## The fixed observer

Use the [decagonal zoom](walls-depth-decagon.md) and
[relative patches](walls-golden-local.md). The interior action rotates either
closed disk about $-1$ or $1$ clockwise by $2\pi/5$, or uses the inverse.
The seed is zero. At $r\ge25/8$ take the distinct endpoints through signed
depth $\lfloor\lambda T\rfloor$, $\lambda>0$, magnified by $T=\varphi^{6m}$.
Here $\zeta=e^{2\pi i/5}$, $\varphi=(1+\sqrt5)/2$, $\tau=\varphi-1$,
$O=\mathbb Z[\zeta]$, $D=1-\zeta$, $M=2DO$, and star sends $\zeta$ to
$\zeta^2$. Put $A=\bigcup_{i=0}^4(\zeta^i-1+M)$ and
$t_k(z)=2\operatorname{Re}(z\zeta^{-k})$ with cyclic indices.
In the limit model $X\subset A$ the internal test is
$$
 x^\star\in W,\qquad W=\{z: |t_k(z)|\le C\ \forall k\},\qquad C=5\lambda/\varphi .
$$
The vertices $\pm\lambda D^\star\zeta^i\sqrt5/(2+\tau)$ give this doubled
apothem because $|D^\star|=2\cos(\pi/10)$. Take arbitrary choices on the
boundary unless specified.

Place a complete Penrose vertex set $Y\subset X$ at $x=a+dy$, $a\in A$,
$0\ne d\in M$, $y\in O$, with index $J=[M:dO]$. Reduce $y$ modulo $DO$.
On residues $1,2,3,4$ the test on $y^\star+u$ uses respectively
$P,-\varphi P,\varphi P,-P$, where $P=\operatorname{conv}\{\zeta^i\}$.
Reject all other sites. Resolve ties by adding $\epsilon v$ for sufficiently
small positive $\epsilon$, with $t_k(v)\ne0$ for all $k$. The fit assumption
includes $H-u\subset U$, where
$$
 H=\operatorname{conv}(\varphi P\cup-\varphi P),\qquad U=(W-a^\star)/d^\star .
$$
It follows also from containment of the vertices by density in each window.

The rule sees all oriented offsets in a fixed ball about the input site,
including absences, and one coincidence bit at each present site for each
specified pattern. Use separately labelled bits. For phase $j\bmod4$ and
registration $\ell\in O$ the pattern is $a+d(\ell-\varphi Z_j)$, with
$Z_j$ the exterior centre limit at observer 9 in coordinates
$(\mathrm{centre}-9)/(2\tau^n)$ for $n\equiv j\pmod4$ and at most
$2F_{n+2}$ switches. The exterior acts on the strict exterior at any
positive radius. This use of the entire centre pattern is a supplied
measurement. The rule receives no absolute site coordinate.

In $y$ coordinates the two marker residues are $\ell$ and $\ell+r_j$,
where $r_j=2\cdot3^j\bmod5$. Both use $y^\star-\ell^\star\in B$ with
$B=\{z:|t_k(z)|\le\sqrt5\ \forall k\}$. Indeed the exterior residues
are $0,-4\tau^{-j}$ and $(-\varphi)^\star=\tau$. The
[left tie](walls-offset-shift.md) adds $(-1)^j\epsilon$ in the real
direction. For the [right layer](walls-coset.md) the test on the
weight-zero representative of five times the coordinate has five times
the budget. Shifting the reference by five changes the finite cost by a
bounded amount. Homogeneity gives the same open decagon. Its boundary
would require twice a nonzero residue to vanish, as shown below.

## The registration criterion

Let $R_0=\mathbb Z[\varphi]$. Write $[b]$ for reduction of $b\in R_0$
modulo $\sqrt5 R_0$, equivalently $[m+n\varphi]=m+3n$ in $\mathbb F_5$.
This agrees with reduction modulo $D$ in $O$ and is invariant under star.
Indeed $\zeta\mapsto1$ gives the quotient of order five, and
$\sqrt5=2\varphi-1$ has norm $-5$ in the quadratic field. Set
$$
 S=\{0\}\cup\{r_j:j\text{ supplied}\}.
$$
First allow any nonempty finite list of phases, with registrations chosen
to fit. One common registration suffices.

**Nonparallel source edges.** If $d^\star\notin\bigcup_h\zeta^h\mathbb R$,
a fixed-radius rule with zero limiting error exists exactly in these cases.

1. $u=h_0^\star$ for $h_0\in O$ of residue in $S$.
2. $S=\mathbb F_5$ and $t_0(u),t_1(u)\in R_0$.

Case 2 includes case 1 when all phases are supplied. Equivalently the full
list allows $u\in D^{-1}O$. For exact decisions add the following condition
for each $k$ with $t_k(u)\in\sqrt5 R_0$.
$$
 \operatorname{sign} t_k(v)
   =\operatorname{sign} t_k((-1)^j)\quad\text{for some supplied }j .
$$
Two phases of opposite parity suffice for every transverse tilt at an
integral shift of residue zero. Tilting into a different sign sector
cannot be repaired by translating copies of just one phase. An integral
shift of nonzero residue has no ties. A strictly new shift in case 2
has just one singular direction.

**Parallel source edges.** Write $d^\star=\delta\zeta^h$ with
$\delta\in\mathbb R\setminus\{0\}$. Then $\delta/2\in DO\cap R_0$
since star preserves $DO$. Thus $\delta=2\sqrt5\,g$ for some
$g\in R_0$ and $J=5|N_{\mathbb Q(\sqrt5)/\mathbb Q}(g)|^2$, by taking
the absolute field norm of $d/(2D)$. The first such index is five.
For each $k$ independently require at least one of the following tests.
$$
\begin{aligned}
 &t_k(u)\in R_0,\qquad [t_k(u)]/2\in S,\\
 &\delta t_k(u)+e C\in
 \bigcup_{i=0}^4\big(t_{k+h}(\zeta^{2i}-1)+2\sqrt5 R_0\big)
 \qquad\text{for some }e\in\{-1,1\}.
\end{aligned}
$$
This is necessary and sufficient for zero limiting error. With a uniformly
open or uniformly closed source it also gives exact selection if in every
singular direction either the source test works or the marker parity
condition holds. That addition is necessary too. For a source with a
single transverse displacement use its induced sign in $y$ coordinates
instead of the free choice of sign in the source test. For a guarantee
against **every** choice of source ties require marker parity in all
singular directions. These quantifiers matter for a particular source
carrying additional information in its boundary decisions.

### Proof of the arithmetic assertions

An incident vertex of a target side has the form $y_0^\star$ with $y_0$
of the target residue $s$. For example $\zeta^{3i}$ and $-\tau\zeta^{3i}$
give $\zeta^i$ and $\varphi\zeta^i$, with residues one and three. Negation
gives the other two layers. The side equation in the unshifted internal
variable $z=y^\star$ is $t_k(z)=t_k(y_0^\star)-t_k(u)$.

A candidate marker at offset $db$ must have $b\in O$. Set
$w=y_0+b-\ell$. Its side coincides precisely when
$$
 t_k(w^\star)=t_k(u)+e\sqrt5,\qquad w\bmod DO\in\{0,r_j\}.
$$
All labels of residue $r$ give traces of residue $2r$. Conversely every
$m+n\varphi$ with that residue is attained. At $k=0$ take
$w^\star=-m\zeta+(-m-n)\zeta^2$ and rotate for other $k$.
Thus either sign of the support works. This proves the first test, and
applying the same argument to $y_0-y$ gives the stated tie criterion.
See `label_trace`, `available_iff` and `boundary_test` in
[GoldenRegistration](../../TDCSG/Walls/GoldenRegistration.lean).

For the source choose any $w\in A$ and use the offset $w-a-dy_0$.
On the target line the neighbour has doubled projection
$t_{k+h}(w^\star)-\delta t_k(u)$. The trace image of $DO$ is
$\sqrt5 R_0$ by the preceding construction. This proves the second
test, formalized for individual supports by `source_spectrum`. In a
singular direction $\delta t_k(u)\in2\sqrt5 R_0$ since
$\delta\in2O\cap\mathbb R=2R_0$. Each class offset trace is itself in
$\sqrt5 R_0$, so the source test then works for both $e$ or neither.

The traces satisfy $t_{k+2}=\tau t_{k+1}-t_k$. If the first two are
golden integers, so are all five. Since $[\tau]=2$, their half residues
are $r+k(s-r)$, where $r,s$ come from the first two traces.
They are constant or exhaust the field. To invert the first two
projections, solve
$$
 u+\bar u=t_0,\qquad \zeta^{-1}u+\zeta\bar u=t_1 .
$$
The denominator $\zeta-\zeta^{-1}$ is an associate of $D$ and the
numerator $\zeta t_0-t_1$ is divisible by $D$ exactly when $r=s$.
Conversely if $u\in D^{-1}O$ then $u+\bar u\in O$ because
$\bar D=-\zeta^{-1}D$. Apply this also to $\zeta^{-1}u$ and use
$O\cap\mathbb R=R_0$, immediate from $O=R_0+\zeta R_0$.
Lean's `reconstruction` instead constructs four integral coefficients,
and `progression`, `classification` and `all_residues_needed` prove the
alternative and exhibit the example $t_0=0,t_1=1$.

### Proof that the line tests decide the patch problem

Choose $\ell^\star$ sufficiently near $-u$. This is possible by density
and puts $B+\ell^\star$ strictly inside $U$, since the circumradius
$\sqrt5/(2\cos(\pi/10))$ of $B$ is below the apothem of $H$.
Each marked residue occurs relatively densely by rounding in a lattice
basis scaled by a golden unit. The marked offsets modulo $dDO$ in a
large enough patch reveal a translate of a pair with difference of
order five. Only zero stabilizes the pair. Thus one phase determines
the centre modulo $dDO$, even at $J>1$.

For each matching support one can move its representative tangentially
to put a prescribed point strictly inside the relative side. Indeed
$\zeta^k(\zeta-\zeta^{-1})R_0$ is dense in the tangent direction, remains
in $DO$, and changes no trace along the normal. For the source use
twice this group at normal $k+h$. In a neighbourhood the offset then
reads the desired half-plane, possibly with complementation. The
residue fixes which marker layer is queried. A source of uniform open
or closed convention can implement either tie sign using the opposite
facets and complementation. A source with a directional convention
reads the side containing the displaced point, whatever facet is used.
The same holds for left markers. At a corner read both incident sides.

Away from edges the decision is locally constant. Take a finite subcover
of the compact possible internal domain for each residue. Equal unmarked
patches force internal coordinates arbitrarily close at sufficiently
large fixed radius by [`internal_gap`](../../TDCSG/Walls/GoldenLocalRadius.lean).
Make their diameter smaller than a Lebesgue number of the cover and
include the finitely many offset tests. This proves sufficiency. Ignoring
ties only costs zero density, by the strip bound below.

For necessity take one small pentagon edge in the strict source
interior. On a fixed residue only finitely many tests can enter any
bounded patch by discreteness in the two planes. Positive area remains
on each side of some subinterval if no test has a coincident line.
Both regions have positive relative frequency and the same input.
At a singular support the lattice hits of the correct residue are dense
along it, by the tangential freedom above. Avoid all transverse tests,
endpoints and corners. If the available ties all choose the wrong
adjacent cell, the patch at such a hit equals that of nearby points of
the same residue in that cell, with opposite labels. For the worst
source convention choose that same displacement for the source.
Preserve fit by restoring any required target contacts. Only finitely
many are possible, since $H$ meets each outer pentagon on vertices
alone and the star projection is injective. Avoid also those finitely
many translated exceptions. This proves the robust necessity claim.

For **prescribed** registrations the zero-density criterion has a
clipping qualification. At least one $B+\ell^\star$ must have interior
overlap with $U$. Otherwise marks lie on finitely many boundaries and
the [unmarked error bound](walls-golden-local.md) persists. Count a
marker direction only when some corresponding relative open facet
meets $\operatorname{int} U$. The preceding proof then applies, choosing
the tangential position inside that overlap. A lost facet cannot
separate two open sets unless the source itself supplies the line.
For nonparallel sources the exact criterion likewise uses only these
visible facets, since contacts with other edges are isolated. For a
fixed parallel source with arbitrary nonuniform ties, boundary-only
marks may contain extra information. The robust statement above
does not classify such information.

### A parallel example and a control

Take $d=-2\sqrt5$, $a=0$, $u=1/2$, $C=20\sqrt5$ and any phase.
Then $J=5$ by the norms of $D$ and $\sqrt5$, and the target fits strictly.
No list of phases alone supplies $t_1(u)=\tau/2$. Yet $\delta=2\sqrt5$
and all source tests work. For $k=0$ the required shift is $2\sqrt5$.
For $k=\pm1$ it is $\sqrt5\tau=2-\tau$, obtained at $w^\star=\zeta^k-1$.
For $k=\pm2$ it is $-\sqrt5\varphi=-2-\varphi$, obtained at
$w^\star=1-\zeta^k$ in the same binary class as its negative.
The extra $C$ costs nothing modulo $2\sqrt5 R_0$. No direction is
singular. Changing just $C$ to $20\sqrt5+1/3$ kills every source test,
and now even all phases fail. The mark still supplies the fine residue
in both examples.

## A uniform count without the logarithm

Here is a refinement of the [dyadic count](walls-golden-local.md#counting-all-decisions-uniformly-in-the-rule).
Fix a coset of a nonzero ideal $F\subset O$, and let $V_F$ be the
covolume of its graph lattice in the two planes. Let $f$ indicate a
physical disk of radius $L$, anywhere. Suppose $|h|\le1$ is supported
in a fixed internal box and constant on the open cells of at most
$O(p)$ lines, $1\le p\le L$. Their normals come from a **fixed finite**
list in $O\setminus\{0\}$ up to scaling. Values on the lines are
arbitrary. Then uniformly in the coset, offsets, disk and decisions,
$$
 \left|\sum_{x\in x_0+F} f(x)h(x^\star)
       -\frac{\pi L^2}{V_F}\int h\right|\ll pL .
$$

For radius-$s$ patches take $p=1+s$. The source, target and any fixed
finite list of overlays have the required normals. Each offset has
physical size $O(p)$ and bounded internal size. Along a fixed normal
its projected translation is a golden integer after a fixed denominator
is cleared, with conjugate $O(p)$. The two real embeddings form a
lattice, so there are $O(p)$ distinct supports. Thus even decisions
trained on that same crop and their errors satisfy the estimate per
fine residue. Summing over the fixed quotient gives the
[local lower bound](walls-golden-local.md) $E_*-O((1+s)/L)$ for the
**unmarked** error and the same improvement to the precision estimate
at positive output density. The finite-depth transfer there costs
$O((1+s)/L)$ already, subject to its central margin and depth hypotheses.

### Counting a strip against the physical rim

For a scale $1\le H'\le L$, restrict the internal point to a bounded
box and a strip of width $O(1/H')$ in one of the allowed directions.
In the physical plane take the annulus of distances at most $A$ from
the disk rim, $0<A\le L$. The joint count is at most a constant times
$$
 1+L/H'+\sqrt{LA}+LA/H' .
$$
Indeed if $n$ is the internal normal, the projection
$2\operatorname{Re}(\bar n x^\star)$ on differences belongs to $R_0$.
Its quadratic conjugate is the physical projection with normal
$\star^{-1}n$, using commutation with complex conjugation. Distinct
physical projection values are separated by $\gg H'$ by the nonzero
integer norm. On any one physical line the tangential spacing is
$\gg1$ by $|x|\,|x^\star|\ge1$ for nonzero differences.

The length function of annulus sections on those parallel lines has
integral $O(LA)$, maximum $O(\sqrt{LA})$ and variation $O(\sqrt{LA})$.
Indeed it is the difference of the two disk chords, increasing until
the inner tangency and decreasing after it on each half-axis. Summing
at separated projection values costs the integral divided by the
spacing plus the variation, by averaging on disjoint intervals of
that spacing about the samples. Adding one per line proves the bound.

The same estimate works for Schwartz tails in both distances. To see
the constants, enlarge the physical thickness to $2^a A$, and the
internal box and strip width by $2^b$, with $a,b\ge0$. Normal spacing
falls by at most $2^b$ and so does tangential spacing. The section
integral is $O(2^{2a}LA)$, its variation $O(2^a\sqrt{LA})$, even if
the inner disk disappears. Thus the displayed bound grows at most
by a constant times $2^{2a+2b}$. Dyadic tails of order six suffice.

### Smoothing with disk decay

Use a Schwartz kernel of integral one with smooth Fourier transform
supported in the unit disk and write subscripts for spatial smoothing.
Take dyadic $H'=p,2p,\ldots$ ending in $(L/2,L]$. Split $h$ into
$h_{1/p}$, differences $g=h_{1/H'}-h_{2/H'}$ at later scales, and the
last unsmoothed remainder. Each difference has $L^1$ norm $O(p/H')$
and is bounded by Schwartz tails from the cuts. This follows by
subtracting the local constant and integrating the kernel outside
the distance to the cuts. Include the boundary of the support box
using a parallelogram with allowed normals, enlarged if needed.
The coarsest term obeys the same estimates by covering the box with
$O(p)$ strips at width $1/p$. For the final remainder, the same
strip count on the whole physical disk gives $O(pL)$, using $A=L$
and $H'>L/2$.

For each smooth $g$, including the initial one, replace $f$ by $f_A$
at
$$
 A=H'(H'/L)^{1/8}.
$$
The difference is bounded by Schwartz tails from the rim since
smoothing preserves constants. The joint strip bound summed over
all cuts therefore costs
$$
 \ll pL\left(L^{-1}+(H')^{-1}+\sqrt{A/L}+A/H'\right).
$$
These terms sum to $O(pL)$ across the dyadic scales. The last two
are positive powers of $H'/L$. Taking $A$ proportional to $H'$
would charge a constant per scale and lose the logarithm.

It remains to control the extra Fourier modes permitted by smaller
$A$. The dual graph lattice has $|\xi||\omega|\gg1$ off zero.
Indeed the reciprocal golden scalings preserve the dual, ruling out
a single zero component by discreteness and balancing any other
pair to within a fixed factor. For $|\omega|\le H'$ the physical
frequencies are therefore separated by $\gg1/H'$, including from
zero for nonzero pairs. In $|\xi|\le1/A$ there are $O((H'/A)^2)$
such pairs. The disk has
$|\widehat f(\xi)|\ll L^2(1+L|\xi|)^{-3/2}$.
For a direct proof rescale and integrate the unit chord
$2\sqrt{1-t^2}$ by parts once. At frequency $q\ge2$, integrate
its derivative absolutely within $1/q$ of the endpoints for a cost
$O(q^{-1/2})$. On the rest the derivative is monotone of size
$O(\sqrt q)$, so a second integration by parts gives the same bound.
The first factor $q^{-1}$ gives the stated power.

Periodize $f_A g$ on the graph lattice. Its Fourier coefficients are
the Fourier integrals divided by $V_F$, by unfolding a fundamental
domain. The smooth periodization has only the finitely many modes
in the two support disks, so evaluating at the prescribed coset
gives the volume term and a remainder bounded by
$$
 \ll (H'/A)^2 L^2(H'/L)^{3/2}\,p/H'
     = pL(H'/L)^{1/4}.
$$
Again the dyadic sum is geometric. This proves the estimate.

For arbitrary values on lines this order cannot be improved uniformly.
For example use $F=O$, the centred disk and $h$ supported on up to $p$
vertical lines in a fixed box, equal to one there. Choose real
$z_b=m_b+b\varphi$ with $m_b$ nearest to $b\tau$. Then
$|z_b^\star|\le1/2$ and $|z_b|\le\sqrt5 b+1/2$. For
$1\le b,c\le\lfloor L/20\rfloor$ the points
$z_b+(\zeta-\zeta^{-1})z_c$ lie in the disk for large $L$ and their
stars lie in a fixed box on distinct lines indexed by $b$. Taking
$\min(\lfloor p\rfloor,\lfloor L/20\rfloor)$ such lines gives
$\gg pL$ points at zero area. This lower bound concerns the count
class, without asserting that the best misclassification table has
an error correction of precisely this order.

The use of acceptance domains is related to
[Koivusalo and Walton](https://arxiv.org/abs/1907.13382) and
[Walton on polytopal windows](https://arxiv.org/abs/2301.06997).
For discrepancy depending on the Diophantine class see
[Koivusalo and Lagacé, with Björklund and Hartnick](https://arxiv.org/abs/2401.01803).
Here the fixed arithmetic normals, the variable number of cuts and
curvature of the physical disk enter together. The argument does
not transfer directly to a square crop.

## One orbit at the first threshold

Run from the checkout root.

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Walls.GoldenRegistration
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/walls/GoldenRegistration.lean
~~~

The [script](../../scripts/walls/GoldenRegistration.lean) includes positive and
negative examples through the public import. All nine axiom checks give
only `propext`, `Classical.choice` and `Quot.sound`.

Take $R=\sqrt{3+\varphi}$, $r^2=R^2+b/100$, $T=\varphi^6=5+8\varphi$,
and coordinates $q=Tx/D$ for a physical endpoint $x$. Use $|q|\le8$
and full oriented patches of radius one, retaining sites through nine.
In the magnified plane take $a=-D,d=2D,u=1$, hence $q=-1+2y$.
Mark with $\ell=-1$ and phase 1 or 3. Both have odd parity. Only
phase 1 supplies right residue 1 before registration. The target
tests $(q^\star+3)/2$ and has no ties. The supplied bits use the
exterior **limits**. For each signed depth train the best possible
table on class one of the same crop and reject the other classes.
The three error counts use respectively no marks, phase 1 and phase 3.

| $b$ | Depth | Global | Crop | Class one | Target present | None | Phase 1 | Phase 3 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 67 | 4991 | 159 | 32 | 6 | 1 | 0 | 1 |
| 0 | 134 | 21467 | 741 | 148 | 23 | 0 | 0 | 0 |
| 1 | 67 | 5815 | 191 | 40 | 8 | 1 | 0 | 1 |
| 1 | 134 | 24047 | 845 | 170 | 29 | 0 | 0 | 0 |
| 2 | 67 | 7231 | 255 | 52 | 11 | 2 | 1 | 1 |
| 2 | 134 | 24091 | 845 | 170 | 29 | 0 | 0 | 0 |

The exact breadth-first search starts at zero and expands globally.
Before magnification write $p=x/D$. For each centre $c=\pm1$ with
$|Dp-c|\le r$ the successors are $\zeta p+c$ and $\zeta^{-1}(p-c)$.
Idle letters add no sites. Sort the integral coordinates once to give
each patch a translation-invariant order. The count per key is the
smaller of its two label populations. An independent numerical search
rotating $x-c$ directly in the cyclotomic basis and evaluating the
projections trigonometrically reproduced all six rows. The executable
counts are experiments separate from the Lean theorems.

At $b=1$ the matched mark splits a collision that the opposite odd
phase misses. At $b=2$ even the matched phase makes an error. At
twice the depth every table fits, including the unmarked one. This
scores only photographed sites. The crop exceeds the central margin
$r-R$, and the large-radius decagonal model is unavailable here.
No conclusion follows about completeness of the tiling or the unknown
seed and sampling of [Hearn's picture](../physics.md#1-three-different-senses-of-quasicrystalline-order).

The [single-seed theorem](physics-single-seed.md) permits prescribed
crops at finer scale above $R$. Their sites can even be visited in
any chosen order by joining paths through zero with signed inverses.
That statement has no short total length guarantee. The separate
large-radius simultaneous signed matching argument uses the whole
finite list to prescribe compatible frames and construct a common
word. Its written fivefold sufficient bound is $33/5$. For instance
one could request a central sign change exactly at listed target
sites if the labels were already known. This is adaptive programming
of a finite list. It supplies neither the labels nor a fixed observer
near $R$. Conversely, local selection prescribes no signed word.

The next orbit test is to hold the phase and table fixed across
successive enlargements, score held-out patches and separately count
absent target sites. For the parallel case, test whether a particular
finite-depth limit forces directional or nonuniform source ties at
the first aligned support. For spatial erasure codes, the count above
controls all decision cells on a growing observed disk at once.
Recovering residues by an exterior bit changes the information
available to that observer and requires a separate secrecy analysis.
