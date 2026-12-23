# Walls and disk words in nineteen paired plates

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../../LICENSE)

An exterior turn rotates points outside its closed disk and fixes points
in the disk. A literal word can expose part of a transported circle, and
a switch budget gives a finite set of possible test centers. The plates
follow these two questions from one short word to the decagonal acceptance
window, the four-phase limit of the full observable pattern, and Penrose
vertices recovered at a different observer. They then trace
the contact and covering thresholds and compare what paired fold
coordinates and disk orbits retain. Plates 11–15 follow Penrose edges
into the disks, explain the obstruction at the critical radius, and
compare synchronized motion, classical residuals and one-register erasure.
Plate 16 follows the changes between the two Penrose limits. Plate 17 shows
the four symbols of one logistic disk word. Plate 18 compares a frozen
fivefold observer with later photographs and shows the depth cut at a
parallel boundary. Plate 19 follows the same frozen observer as occupied
ports are added.

The SVGs open offline. The wall generator compares distances, budgets and
window memberships exactly. Smooth orbit examples and rendering use
approximate coordinates.

## 1. A literal word cuts the plane

![The jump circles of the word ab at radius 2, with the inactive branches dashed](01-word.svg)

The generators `a` and `b` turn clockwise by 72° about −1 and +1. Read
`ab` left to right. Set $\zeta=e^{2\pi i/5}$ and write $A,B$ for the
corresponding unrestricted rotations. The first circle is white. Within
the first disk, the next test still has center $+1$. Outside the first
disk it has pulled center $A^{-1}(1)=-1+2\zeta$. The gold and turquoise
arcs mark the second test on the two branches. Dashed parts are masked by
the first test.

Distinguish the first-letter limits on its circle by comparing
$z,Bz$ with $Az,BAz$. The pairs with the same second-letter action differ
because $Az\ne z$ and $B$ is injective. The equality $Bz=Az$ fails because
$A$ and $B$ have the same slope and different translations. The other
mixed equality, $BAz=z$, forces $|z+1|=2/|1+\zeta|=2/\varphi$, strictly
below the radius 2. Thus the first circle contributes throughout, including
intersections. The [jump locus theorem](../../proofs/walls-locus.md)
concerns the union over all exterior words.

## 2. Ten nearest tests, again

![Eight concentric rings of ten nearest wall centers at Fibonacci thresholds](02-budget.svg)

A complete pair of runs is $a^ub^v$ with $u,v\ge1$. After at most $m$ such
pairs, a word appends a left test. Its center lies at $-1+2P(a)$ for an
integer label $a=(a_0,\dots,a_4)$ with $\sum_j a_j=0$ and
$\sum_j |a_j|\le2m$. Here $P(a)=\sum_j a_j\zeta^j$. The
[run budget proof](../../proofs/walls-path.md) realizes every such label
using literal words.

With $\tau=\varphi-1$ and $F_0=0,F_1=1$, the interval
$F_{k+2}\le m<F_{k+3}$ has ten nearest centers distinct from −1. Their
physical displacements are $\pm2\tau^k\zeta^j(1-\zeta)$, for $0\le j<5$.
Every displayed ring uses the same scale. The generator checks both
endpoints of each displayed budget interval after rescaling. The
[minimum theorem](../../proofs/walls-switch.md) gives the exact answer
for every budget.

## 3. Magnification reveals the limit

![The physical patch at scale three halves, its internal decagon and finite budget discrepancies](03-window.svg)

Translate −1 to zero and divide physical displacements by $2\tau^k$.
The budget is $m_k=\lfloor 3F_{k+2}/2\rfloor$ complete pairs. The left
disk compares the limiting patch of 351 points with stage $k=1$, which
adds 80 extra points. At $k=3$ the finite patch equals the limit, and at
$k=4$ it has 30 extra points. From $k=5$ onward the patches agree.
A single equality can precede stabilization.

On the right, each tested label appears at $P^*(a)=\sum_j a_j\zeta^{2j}$.
The gray disk bounds the candidates examined. The turquoise decagon
accepts the points satisfying the five strips
$|\operatorname{Re}(P^*(a)\zeta^{-j})|\le 3(2+\varphi)/4$.
There are no label projections on its boundary.

The generator certifies the entire tail at this radius. For $k\ge1$ set
$t=F_{k-1}/F_k$ and $(Ta)_j=a_{j+1}+a_{j-1}$, with indices modulo five.
The finite test is $2\sum_j|t a_j-(Ta)_j|\le6(2+t)$. The recurrence
$t\mapsto 1/(1+t)$ preserves $[3/5,5/8]$, the bracket formed by stages
5 and 6. Each limiting member passes at both ends, so it passes throughout
by convexity. For each limiting nonmember, the residual signs at $t=\tau$
give one linear inequality that fails at both ends, hence throughout.
See the [patch stabilization proof](../../proofs/walls-window.md) and
the [decagon proof](../../proofs/walls-decagon.md).

## 4. An origin that cannot repeat

![The only oriented five-root motif at unit scale and 61 instances at scale three halves](04-returns.svg)

Both fields show the limiting center pattern in $|z|\le12$. The colored
spokes mark the five oriented offsets $P(e_j-e_{j+1})$ at all occurrence
centers in $|z|\le10$. At unit scale there is one occurrence, at zero.
At scale $3/2$ there are 61. Any occurrence center lifts to a label by
subtracting one root from one vertex. Since the five root offsets sum
to zero, its internal projection is the average of the five accepted
internal projections, so the convex decagon also accepts the center.

The unit-scale patch includes boundary labels. Opposite strip bounds
from the five root vertices force every component of the internal
translation to vanish. At scale $3/2$ the shown repeats certify the five
offsets only. The [model set theorem](../../proofs/walls-model.md) proves
the stronger statement that every complete bounded patch, including
its empty positions, returns with bounded gaps at nonintegral rational
scale. At integral scale the analogous motif, scaled by that integer,
occurs only at zero.

## 5. Four limits in one color

![Four full observable center patterns in one color, beside tests at plus and minus one and the golden ratio](05-cycle.svg)

Use $m_k=F_{k+2}$ and normalize every observable centre $c$ by
$z=(c+1)/(2\tau^k)$. At any radius $r>0$, a centre is observable when
some word with at most $2m_k$ switches jumps at infinitely many points
of its circle. Either starting disk is free. Each field includes all
such centres in the limiting patch, with the same symbol for both layers.
The four closed radius-six patches have 186, 181, 186 and 181 points,
with 101 points shared by all four. [Observable centre classification](../../proofs/walls-intrinsic.md) · [Phase stabilization](../../../TDCSG/Walls/CycleLimit.lean)

The left layer has the same limit for every phase. For the right layer
put $\Omega=(4,-1,-1,-1,-1)$, so $P(\Omega)=5$, and plot $P(b)/5$
for weight-zero labels $b$. The finite test is
$\lVert T^k b-\Omega\rVert_1\le10F_{k+2}$ with every entry of $b$
congruent to $-3^k$ modulo five. The limiting test uses that same
residue and $G(b)\le10(2+\tau)$. The phases $0,1,2,3$ have respective
witnesses $1,\varphi,-1,-\varphi$, with labels
$\Omega,(I+T)\Omega,-\Omega,-(I+T)\Omega$. Each witness belongs to
exactly one full patch. Multiplying a left label by five gives residue
zero, which excludes those witnesses from the left layer. Negation
preserves the gauge and interchanges phases two apart, turning each top
field into the one under it. [Residue calculation](../../proofs/walls-coset.md) · [Full-pattern geometry](../../../TDCSG/Walls/CycleGeometry.lean)

**Exact radius-six experiment.** For a given phase use $b=5a+h\Omega$
with $h$ respectively $1,-2,-1,2$ and $a$ of weight zero. Every right
label passing either test has $|P^*(b)|/5\le2\varphi+1<5$. For finite
budgets this follows by bounding $|P^*(T^k b)|$ by the sum of
$|P^*(T^k b-\Omega)|$ and $|P^*(\Omega)|$, and dividing by
$5\varphi^k$. Eventual membership gives the limiting bound.
Subtracting $h\Omega/5$ from $b/5$ puts $a$ inside
$|P(a)|\le8$ and $|P^*(a)|\le7$. Parseval then bounds every coordinate
by 7. The left labels satisfy $|P^*(a)|\le2\varphi<4$ by the same
finite budget bound without the offset.

At $k=6$ there are two extra points. Every stage from $k=7$ matches its
phase. To certify the tail, start at the first $k\ge7$ in each phase.
Divide the right budget inequality by $F_k$ and factor out $(-1)^k$
inside each absolute value. The residuals become
$t b_j-(Tb)_j-\delta\Omega_j$ with $t=F_{k-1}/F_k$ and
$\delta=(-1)^k/F_k$. The bound is $10(2+t)$.
Two consecutive Fibonacci ratios bracket all later ratios. Within the
phase, $\delta$ lies between zero and its initial value. The generator
tests the four rectangle corners for each candidate. For accepted
labels convexity extends the inequality throughout. For rejected labels
the limiting residual signs select one linear inequality that fails at
all four corners. The left layer uses the same ratio test as plate 3
with its own budget. [Cycle review](../../proofs/referee-report-walls-cycle.md)

## 6. Rhombs from four observations

![Recovered unit rhombs at observer 9 beside the points selected by the even, odd and closed boundary rules](06-penrose.svg)

At observer $9$, normalize every observable center $x$ at stage $k$
to $(x-9)/(2\tau^k)$ and use $2F_{k+2}$ switches. Let $W_k$ be the full
uncolored observation and $A_k=W_k\cap W_{k+2}$. For either $A_k$
or $A_{k+1}$, keep each center $z$ with all five points $z-\zeta^i$
in the intersection. Writing this operation as $Y$, take the union
$Y(A_k)\cup\tau Y(A_{k+1})\cup(-\tau)Y(A_k)\cup(-1)Y(A_{k+1})$.
The [Penrose recovery theorem](../../proofs/walls-observer-penrose.md)
identifies the bounded patches for all sufficiently late stages.

The dark panel uses observations 12–15 and shows the 246 recovered
vertices in the closed radius-eight disk. Draw a unit rhomb when all
four corners $v,v+\zeta^i,v+\zeta^j,v+\zeta^i+\zeta^j$ are present.
There are 65 thin rhombs with acute angle 36° and 125 thick rhombs
with acute angle 72°. Exact separation tests check that their interiors
are disjoint in this patch. Near the observation boundary, a vertex can
belong to a rhomb with corners beyond the disk.

The white panel enlarges the radius-two boundary effect. Each parity
gives 16 vertices, and ten are shared. The four unshifted closed windows
accept 30 vertices, including eight in neither parity patch. The faint
rhombs use even vertices. The exact comparison checks this particular
disk. The tiling theorem explains when the same four-corner rule
recovers all tiles of a one-sided limit. [Tiling theorem](../../proofs/walls-tiling.md)

**Independent window comparison.** The generator recovers vertices
starting at each of stages 12 through 15. It enumerates both finite
observation families in radius 14, sufficient since $8\varphi+1<14$.
For a normalized point $P(b)/5$, the two length tests use
$T^kb+5\Omega$ and $T^kb+4\Omega$, with the respective congruences
ensuring that all coordinates are divisible by five. The length bound
gives $|P^*(b)|/5\le2\varphi+5\varphi^{-k}<4$. The residue classes
allow $b=5a+h\Omega$ with $|h|\le2$, so it is enough to enumerate
$|P(a)|\le16$ and $|P^*(a)|\le6$. It intersects the actual uncolored
observations before applying the five-neighbor test.

Separately, it tests the supporting lines of the windows
$K,-\varphi K,\varphi K,-K$ on weights $1,2,-2,-1$, where $K$ is the
convex hull of the fifth roots. The internal test adds $1/101$ for even
starts and $-1/101$ for odd starts. Both signs give nonsingular windows.
At radius eight, the two enumerations agree in all four comparisons.
The layer counts for even starts are $(38,83,90,35)$, and the odd counts
reverse them. [Four windows](../../proofs/walls-penrose-window.md) ·
[Nonsingular shifts](../../proofs/walls-penrose-generic.md)

## 7. The sharp contact radius

![An ordered 18-site walk with a clear terminal contact below the threshold and coverage at equality](07-deep-ring.svg)

The dark panel numbers the walk from 1 to 18. The teal points
are the five unit neighbors $p+e_i$, visited at sites 1, 5, 9, 13
and 17. The final site $p=(-4,-1,4,4,-1)$ is white. The arrows
show the actual one-coordinate steps, and the projection is
translated so the final site is at the center of the drawing.

The white panel uses physical test centers $2P(a)$. The red
circle is the last test. At radius one, its leftmost point is
strictly outside every earlier disk. The faint outlines show
other earlier disks where they enter the view. At $2\tau$,
the five teal disks suffice to cover the red circle. The red dot
then lies on the two neighboring disk boundaries. The same
horizontal direction stays clear below $2\tau$ for any
simple walk ending at weight two. Reverse the direction for
weight three. [Sharp contact radius](../../proofs/walls-deep-ring.md)

The standalone generator verifies all 18 distinct projected
centers, the alternating weights, the 17 unit steps, membership
at both shifts $\pm1/101$, and strict clearance at the
illustrated radius-one contact using exact arithmetic.

## 8. The vertices cover the plane

![The all-vertex disk covering drawn over Penrose rhombs, beside the thick-rhomb circumcenter and disk-model thresholds](08-covering.svg)

Use the even one-sided patch from plate 6. The dark field is clipped
to $|z|\le6$ in unit-edge coordinates. It includes disks of radius
$\tau=1/\varphi$ at every vertex whose disk can enter the field, since
$6+\tau<8$. A rhomb meeting the field has all its vertices in $|z|\le8$.
The gold point is the circumcenter of one acute triangle of a thick rhomb.

In the redraw on white, the tile edge has length $s$. Write $A$ for the
acute base, $B,C$ for its neighboring corners and $D$ for the opposite
corner. Then $c=A+((B-A)+(C-A))/(1+\varphi)$. The three distances from
$c$ to $A,B,C$ are $s/\varphi$, and the distance to $D$ is $s$. The
per-tile upper bound and separation from other tiles give the exact
covering radius $s/\varphi$. The generator checks the four distances
and that no vertex in its enumerated patch is closer. A closer vertex
would have norm below $2+\tau<8$ in the displayed unit-edge patch.
[Covering upper bound](../../proofs/walls-rhomb-radius.md) · [Sharp hole](../../proofs/walls-rhomb-hole.md)

In source coordinates the edge length is $s=2$. The all-vertex disks
cover at $2/\varphi$. The middle-layer chart domains cover at $2$.
The interior disk group first becomes infinite at $R=\sqrt{3+\varphi}$.
Complete chart coverage together with orbit agreement on every overlap
holds from $S=2\sqrt{4-\sqrt5}$ onward.
[Middle-layer covering](../../proofs/walls-deep-cover.md) · [First infinite radius](../../../TDCSG/CriticalRadius/Five.lean) · [Joint threshold](../../proofs/walls-fold-overlap.md)

## 9. Five addresses, one disk

![Five pentagonal arrays of code sites at weight-two vertices, beside their angular and radial realizations in the left disk](09-fold-code.svg)

Let $h=(3,1,-2,-2,1)$ and let $a,b,c\in\{0,1,2,3,4\}$. The five bulk
centers are $2P(h+e_a)$, with the common translation $2P(h)$ removed in
the drawing. At center $a$, the angular site $(b,c)$ is displaced by
$((c+1)/10)\zeta^b$. The five charts send their centers to $-1$ and retain
the displacements. The geometry uses 125 distinct bulk points and 25
distinct folded points. The gold marks trace the terms with logical
symbol $j=2$ of the encoding $5^{-1/2}\sum_{i,j} x_j|i,i+j,i+2j\rangle$,
with all three indices taken modulo five. Both versions fit in the
left disk for $r\ge1/2$.
[Code and charts](../../proofs/walls-fold-code.md)

In the angular version, the address partial trace sums the five diagonal
blocks in disk coordinates. Coherent access to the surviving pair can
recover the entire logical density matrix. The actual left turn cycles
the directions at each radius, so each orbit-invariant event in this
realization has input-independent probability. A second partial trace,
over direction, gives the radial matrix $I/5$.
[Angular orbit and partial trace](../../../TDCSG/Walls/FoldCodeOrbit.lean)

For the radial version, put the pair $(b,c)$ at displacement
$(5b+c+1)/50$ along the positive real axis. The corresponding 25 actual
orbits are distinct. Classical identification of an exact orbit label
reads the logical populations. Coherent access to the chosen orbit-label
basis recovers the full state. At $r\ge S$, each orbit is dense in the
closed disk union and distances between distinct orbit sets are zero.
The generator checks both bulk point sets, angular cycling, and the
modulo-100 test for radial orbit separation with integer labels.
[Radial orbits and recovery](../../proofs/walls-fold-radial.md)

## 10. One point, two disk orbits

![Two overlapping chart disks share an input, whose folded positions are the upper necklace corner and a point outside the necklace orbit](10-fold-overlap.svg)

Use $a=h+e_3$ and $b=h+e_2$ from plate 9. The common input is
$x=2P(a)+1+p$ for $p=i\tan(\pi/5)$. The two charts give $f_a(x)=p$
and $f_b(x)=-\sqrt5\,p$. Both charts are valid at $r=2$, the illustrated
radius. On the right, the two regular pentagons share $p$ and $-p$.
Their eight distinct vertices form the entire orbit of $p$ whenever
$2\le r<S$. Each vertex has distance $\sqrt5-1$ to the center of its own
pentagon. The other folded output has squared distance $26-10\sqrt5$
to either disk center, which excludes it from both pentagons' vertex sets.

The generator uses $p=\tau(\zeta^2-\zeta^3)$ as an exact label and checks
the chart values, distances, and eight vertices. At $r\ge S$ all chart
overlaps agree in orbit. Below $2$ the chart domains fail to cover the
plane. [Same-input obstruction and sharp threshold](../../proofs/walls-fold-overlap.md)

## 11. One patch, two projections

![A one-sided Penrose rhomb patch and its magnified image inside the disks show the same four numbered vertices in a matching walk](11-star-image.svg)

Each of the 106 physical points $P(a)$ in the patch has an integer label
$a$ of weight $1,2,3$ or $4$. The right panel shows the same finite set
at the exact internal coordinates $I(a)=\sum_j a_j\zeta^{2j}$, with
colors carrying the weights. These coordinates are obtained from the
disk sites $C_{16}(P(a))=-E+2E\tau^{16}I(a)$ by translating by $E$ and
dividing by $2E\tau^{16}$, where $E=\zeta-\zeta^2$. The thin dashed
pentagons are the limiting acceptance windows. The plot clips the
physical patch to $|P(a)|\le\sqrt{28}$.

The highlighted $+e_0$ step runs from $e_3+e_4$ to $e_0+e_3+e_4$.
At radius $11/5$ and depth 16, the shortest actual word for that step
has length at least $\lceil 2\varphi^{16}\rceil=4{,}414$. An explicit
word of $5{,}545$ letters gives the upper bound. The generator rebuilds
that word from the golden recurrence and checks its disk tests and
endpoint with exact labels. The other numbered steps show how a walk
appears in the two projections.
[Star encoding](../../proofs/walls-star-code.md) · [Word lower bound](../../proofs/walls-star-lower.md) · [Referee's explicit reconstruction](../../proofs/referee-report-walls-star.md#independent-examples)

## 12. Sparse exits at the critical radius

![A schematic strip with sparse portals at its cuts and a square grid whose intact column reaches its intact rows](12-portal-obstruction.svg)

At $R=\sqrt{3+\varphi}$, the frame graph has recurring cuts transverse
to the first label coordinate. On the selected cuts a crossing that
can continue must use one of the sparse portals near lens tips. A
crossing away from the portals has an endpoint of degree one. Avoiding
the forbidden outputs $F$ confines walks to the strip outputs $A$ and
the seed. The two cuts, crossings and grid on the plate are schematic.

If an edge word has length at most $b$ and at most $J$ grid vertices
share an image, mark each vertex from which a word of length at most
$b$ can reach $F$. Fewer than $n$ marks leave an intact column among
the first $n$ and at least $N-n$ intact rows of an $N\times N$ grid.
The first leg along row zero reaches that column before a word prefix
can reach a portal. The remaining legs along the intact column and
rows avoid $F$ at every prefix. Thus
$N(N-n)$ grid vertices land in $A\cup\{\text{seed}\}$, which can hold
at most $J(|A|+1)<N(N-n)$. The uniform counting estimates choose the
sizes to make both inequalities hold. Sampling the Penrose graph by
short walks transfers the contradiction to all sufficiently large
patches, for any fixed word budget and multiplicity bound.
[Cut geometry and route](../../proofs/walls-portals.md) · [Uniform counting](../../proofs/walls-portal-count.md) · [Penrose threshold](../../proofs/walls-portal-penrose.md)

## 13. Two tracks, one word at a time

![Two exact common-word itineraries at the critical radius and a quadrant formed by advancing the two sites independently](13-paired-tracks.svg)

Write $H_2(t)=1+\zeta^2(tE-1)$ for the rotated sheet, and
$c=3-2\varphi$, $L=4-2\varphi$ for the start and width of its return
window. The cyan site starts at $H_2(c)$, while the gold site starts at
$-H_2(0)$. The first word $W_{31}$ has 18 letters and advances the cyan
parameter by $4\varphi-6$. The next word $W_{323}$ has 24 letters and
changes it by $6\varphi-10$. Both words return the gold site to its
start. Every arc is a turn about one of the two marked centers, and
the two independently computed masks show where each letter is active.

In phase coordinates $t=c+Lx$ the returns implement
$x\mapsto\{x+\tau\}$. Since $\tau$ is irrational, each track is
injective. The advancing word fixes the full opposite window at its
endpoint. Exchanging the disk centers yields control of the other track.
In the quadrant $(i,j)\mapsto(P_i,-P_j)$, each edge uses one word on both
sites. At most 24 letters suffice at $R$, even though a one-site quadrant
requires $r>R$.
[Exact words and phase return](../../proofs/walls-paired-chord.md) · [Quadrant theorem](../../../TDCSG/Walls/PairedChord.lean)

## 14. A Penrose address and a residual

![Two points share a Penrose residual and a third differs, with diagrams for storing a residual as a disk orbit or as a two-site difference](14-plane-residual.svg)

Choose a nearest Penrose vertex $p(x)$ by breaking ties using a fixed
enumeration. The displacement $u(x)=x-p(x)$ has norm at most $\tau$.
The figure shows the same displacement at nearby vertices $p,q$ and
a second displacement at $q$. The generator checks the three nearest
vertices exactly. The full construction uses a Borel selector.

Above $R$, the one-site Borel encoding $F$ gives the same orbit
precisely at equal residuals. Its image has area zero. The ordered
two-site construction instead stores $C_n(p)$ in the mean and $u$ in
$(z_+-z_-)/(2\sigma)$. The same word moves both sites along a Penrose
edge at a fixed residual when both points select the intended vertices.
The diagrams on white summarize these two classical constructions.
[One-site theorem](../../proofs/walls-plane-fold.md) · [Two-site geometry](../../proofs/walls-plane-pair.md)

## 15. Four registers protect a qutrit

![Three pairs of complementary four-bit words and a fourth constant pair, beside the survivor equality classes and sharp dimensions](15-erasure-qutrit.svg)

Encode each logical basis state as $(|w\rangle+|\bar w\rangle)/\sqrt2$
using $0011$, $0101$ and $0110$. The decoder knows which position was
erased. In each lost-bit branch, $U$ is the image of the erased bit under
the common physical permutation, and $V$ is the image of the other bit.
In the displayed example, the singleton at position 2, 3 or 4 determines
the logical basis label. The ordered syndrome $(U,V)$ can be discarded
after coherent decoding, preserving all logical outer products. Both
lost-bit branches give the same equality classes within the tuple. The
generator checks these classes for all four erasure positions and both
lost bits.

The constant pair $0000,1111$ adds one dimension when the two input sites
form a block, meaning every two images of the alphabet are equal or
disjoint. Two distinct intersecting images of the alphabet give a test
of rank at most one on constant survivor tuples. The sharp upper bound
in this case is three even for arbitrary complex encoding columns.
Optimizing the alphabet inside the closed disk union realizes four
below $S=2\sqrt{4-\sqrt5}$ and three at and above $S$.
[Coherent recovery](../../proofs/walls-erasure-code.md) · [Sharp dimension theorem](../../../TDCSG/Walls/ErasureBoundSharp.lean)

## 16. The two Penrose limits

![The shared even and odd vertices and parity defects on twenty lines, beside the internal tie at one and a table of line counts](16-penrose-defect.svg)

At observer nine the four-stage extraction converges to two one-sided
selections. Inside the radius-eight disk, 200 vertices are shared and
46 occur on each side alone. The exact test uses the sign of the
internal margin at zero and the shift direction at a tie. The positive
shift excludes the marked vertex at $1$ in even stages. Its two tight
half-planes accept the negative shift in odd stages. Conjugating a
tight internal equality gives a physical supporting line. All twenty
lines contain changed vertices in this sample, and the table counts a
vertex on every line through it.
[Global proof](../../proofs/walls-penrose-defect.md) · [Exact sample and witnesses](../../proofs/walls-cycle-experiments.md#penrose-parity-at-observer-nine)

## 17. One word, four choices

![Thin annular strips near the two unit circles, four symbols in scaled radii, and the two crossing tests giving positive entropy](17-smooth-word.svg)

At centres $0$ and $1$, take ten clockwise turns of order five at each
centre in succession. For closed sharp disks of radius one this word
is the identity. For the squared-radius logistic profile of width
$h=0.01$, the first block followed by the exchange of centres defines
$T$, and the word is $T^2$. In each turn strip a subpath of any
crossing gives another crossing after one half step. The displayed sites give one
numerical example for each two-strip symbol, checked by replaying all
twenty letters. The four-symbol one-sided shift factor on a compact
forward-invariant set gives entropy at least $\log 4$ per full word.
[Shift and entropy proof](../../proofs/smoothing-horseshoe.md) · [Scaled rim experiment](../../proofs/walls-cycle-experiments.md#scaled-rim-periodic-replay)

[Independent review of plates 16 and 17](../../proofs/referee-report-cycle-plates.md)

## 18. A frozen observer and the first parallel boundary

![Orbit at depth 84, missing prescribed vertices, fixed ports and the effect of padding the boundary depth](18-golden-transfer.svg)

The inner ring shows the radius-eight training disk. The outer ring
contains the 773 sites at depth 84 in the radius-twelve test disk.
Of 143 prescribed Penrose vertices, 26 have arrived and 117 are absent.
The table fails to recognize 751 of the 773 photographed rows. On a
separate set of 1,391 ports, the two reflected losses erase 22 each.
All 1,546 surviving marked words are absent from the frozen dictionary.

The lower table uses a separate growing zoom at $r\ge200$.
It counts turns added to $\lfloor4\varphi\sqrt5\,T\rfloor$ at
$T=\varphi^{6j}$. At index five, with doubled apothem $20\sqrt5$,
the sign of the conjugate contribution puts relative side interiors
one turn over budget. Two corners need a further turn.
[Experiment and argument](../../proofs/walls-golden-transfer.md) ·
[Independent review](../../proofs/referee-report-golden-transfer.md)

## 19. One enlarged key with two labels

![Seven occupied ports contain both earlier keys, and five addition budgets give different classification scores](19-golden-additions.svg)

The three occupied ports of the positive training row and the five
of the negative row share two offsets. All six lie among the seven
occupied ports of the same negative centre at depth 84. The marker
is false on all seven. The five score bars use the radius-twelve crop
of 773 rows. At six additions, 122 are unseen, 25 match both labels
and nine receive the wrong label. The 117 absent targets supply no row.
[Collision criterion and census](../../proofs/walls-golden-additions.md) ·
[Independent review](../../proofs/referee-report-surplus-golden.md)

## Reproduce and inspect

Use the pinned Lean toolchain from the repository root. The
[generator for plates 1–17](../../../scripts/plates/WallPlates.lean) imports only `Std`.

```sh
lake env lean --run scripts/plates/WallPlates.lean
git diff --exit-code -- 'notes/figures/walls/*.svg'
```

The generator enumerates labels with $|P|\le12$ and $|P^*|\le5$.
Parseval gives $5\sum_j a_j^2=2(|P|^2+|P^*|^2)$, which bounds each
integer coordinate by 8. The triangle inequality
$|P^*(T^ka)|\le\sum_j|(T^ka)_j|$ and
$F_{k+2}\le\varphi^{k+1}$ imply $|P^*(a)|\le3\varphi<5$ for
the finite scale-$3/2$ patch. The limiting patches satisfy the same
bound by eventual membership. For the minimum checks at
$m<F_{k+3}$, the bound $2F_{k+3}\le(5/2)\varphi^{k+1}$
gives $|P^*(a)|<(5/2)\varphi<5$. Thus the search includes every
relevant competitor. For comparisons in $\mathbb Z[\varphi]$, the
program reduces the sign test to $u+v\sqrt5$ with integer $u,v$, and
squares only when the signs oppose.

The run reports 2,551 candidate labels. Compare the patch counts and
tail behavior in plate 3, and the 50 versus zero boundary hits and one
versus 61 motif occurrences in plate 4. Plate 5 reports the common
count, four phase counts and the certified start of the full cycle.
Plate 6 reports the vertex and rhomb counts and verifies the small
boundary regression. Plate 7 checks the explicit walk and the
radius-one contact. Plate 8 checks the thick-rhomb distances and witness.
Plates 9 and 10 check the two code realizations and the overlap construction.
Plate 11 checks the star correspondences and the explicit positive-edge word.
Plate 12 is schematic. Plates 13–15 check paired turn masks and endpoints,
the three nearest vertices, and the erasure equality classes. Plate 16
checks the zero-shift selections and the populated line counts. Plate 17
replays the four examples and reports periodic data for two widths.
The clean diff checks regeneration on the same toolchain and platform.
The linked proofs establish the global results.

For plate 18 the [generator](../../../scripts/plates/GoldenTransferPlate.lean)
uses the public finite apparatus. Run the [census](../../../scripts/walls/GoldenTransfer.lean)
to reproduce the route and classification counts. Omit `--check` on
the final command to write the plate.

```sh
lake build TDCSG.Walls.GoldenTransfer TDCSG.Walls.GoldenTransferData
lake env lean --run scripts/walls/GoldenTransfer.lean
lake env lean --run scripts/plates/GoldenTransferPlate.lean --check
```

For plate 19 the [census](../../../scripts/walls/GoldenAdditions.lean) prints
the occupied offsets and original key memberships for the left pane,
and the score counts for the right pane. The SVG uses the complex
embedding of the offsets.

```sh
lake build TDCSG.Walls.GoldenAdditions TDCSG.Physics.LossCirculationData
lake env lean --run scripts/walls/GoldenAdditions.lean
lake env lean --run scripts/walls/GoldenAdditions.lean --rows 84 12
```
