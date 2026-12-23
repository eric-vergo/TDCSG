# What survives a disk rotation? Quasicrystals, quantum records and spectra

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../LICENSE)

**Abstract.** A single fivefold orbit contains locally matched Penrose
rhombs at four scales while the group is still finite. At the critical
radius the orbit escapes every bounded internal window. Above it, the
orbit of zero contains all corners of any bounded crop of either
one-sided Penrose tiling after enough golden contractions. Halving
these edge vectors rules out even one complete rhomb in the orbit of
zero at any radius. To recover more information we keep the ordered
disk tests. They localize any infinite-orbit critical seed to arbitrary
precision, and exact finite localization forces algebraicity. On a
critical chord the order of six returns distinguishes two paths with
identical total transport. Their records give a quantum memory with an
exactly computable loss of coherence beyond its erasure threshold.
In a separate register formed from affine partition words, every
infinite orbit attains the whole plane's optimal number of sites
for correcting one disclosed loss. For orders at least two with
crystallographic least common multiple, the largest protected
dimension grows linearly for two half turns and quadratically for
every other such pair.
For independent detector vectors, complementary recovery requires
complete rectangles of occupied pairs and orthogonal spans between
different rectangles on each bank.
We contrast this recovery problem with the entanglement of permutation
wires, where a spatial cut detects the onset of infinite orbits even
in a model with a constant energy gap. Finally we test the lifted
return and its arithmetic against spectral requirements for the zeta
zeros. At smooth tangency, periodic disk trajectories produce a
triangle kernel with eigenvalues proportional to reciprocal odd
integers.

[Illustrated experiments](figures/physics/README.md) ·
[How many logical dimensions fit on a disk orbit?](proofs/capacity-synthesis.md) ·
[Growth with radius](proofs/growth-synthesis.md) ·
[The length needed to break an orbit](proofs/precision-synthesis.md) ·
[Three strips with a shared qubit](proofs/strip-plate.md) ·
[The same table in three experiments](proofs/pattern-synthesis.md) ·
[Eight rows on one return path](proofs/sample-plate.md) ·
[When can disk readings certify a location?](proofs/registration-synthesis.md) ·
[Which observations preserve the distinction?](proofs/correlation-synthesis.md) ·
[A rare orbit marker and a narrow area test](proofs/correlation-plates.md) ·
[A bound for rational exponential correlations](proofs/physics-exponential-gram.md) ·
[Simultaneous control by smooth rotations](proofs/smoothing-sigmoid-access.md) ·
[The cost of a common word](proofs/smoothing-shared-cost.md) ·
[Reconstruction from noisy fivefold crops](proofs/walls-chart-margin.md) ·
[Nine reads from 196 installed sites](proofs/adaptive-rows.md) ·
[A sharp constant for dominant translation masks](proofs/equal-walk.md) ·
[Stability of weighted translation tests](proofs/walls-mask-power.md) ·
[Three translations with a dominant weight](proofs/three-translation-bound.md) ·
[How many records can two disks produce?](proofs/two-disk-patterns.md) ·
[Mixed rotation words along a chord](proofs/critical-mixed-chord.md) ·
[Dimension of separated area codes](proofs/physics-sector-bound.md) ·
[Spin phases over symmetric permutations](proofs/physics-phase-fibre.md) ·
[Which disk records separate two explanations?](proofs/separation-synthesis.md) ·
[The necklace and two exceptional crossings](proofs/separation-plates.md) ·
[What a disk record determines](proofs/opening-synthesis.md) ·
[What the order of observations reveals](proofs/observation-synthesis.md) ·
[Which records can two disk words carry?](proofs/transport-synthesis.md) ·
[Spin signs at a single shared site](proofs/physics-hinge-spin.md) ·
[One swap at two registrations](proofs/physics-shared-clock.md) ·
[A single averaged detector](proofs/physics-torsion-graph.md) ·
[When a signed detector needs a seventeenth entry](proofs/physics-torsion-signed.md) ·
[Review of the spin, clock and signed detector results](proofs/referee-report-signed-clock.md) ·
[Exact error in the nine-row cell](proofs/physics-reflection-cost.md) ·
[Registering the observations and counting the moves](proofs/registered-synthesis.md) ·
[Questions and proposed tests](planning/physics-directions.md) ·
[Lean modules](../TDCSG/Physics)

## 1. Three different senses of quasicrystalline order

A screenshot from [Bob Hearn's talk](https://youtu.be/uHyO7eVun08)
suggests fitting Penrose tiles to a disk orbit. The
[Gathering 4 Gardner archive](https://www.gathering4gardner.org/g4g-videos/)
lists *From Twisty-Puzzle Fractals to Penrose Tiles*. Hearn, Kretschmer,
Rokicki, Streeter and Vergo also mention quasicrystals beyond criticality
in the [Bridges paper, p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8).
The observation concerns the interior orbit of one point just above
the first critical radius. The seed and calibrated overlay are unknown.
We use zero as a test seed and specify the placement independently.

Put centers at $-1,1$. A forward letter $a,b$ rotates its closed disk
clockwise by $2\pi/n$ and fixes its exterior. Capitals denote inverses.
We read left to right. A **valid** word passes the membership test before
every turn. Inactive letters may be deleted when finding an orbit point.
Deleting them changes what the same word tests at another input.

For order five write
$$
\zeta=e^{2\pi i/5},\quad \varphi=(1+\sqrt5)/2,\quad
\alpha=1/\varphi,\quad E=\zeta-\zeta^2,\quad O=\mathbb Z[\zeta].
$$
Three radii separate the phenomena.

| Radius | What is certified there |
|---|---|
| $r_*=\sqrt{79-46\varphi}$ | All six fans and an incompatible control occur. This is a sufficient radius. |
| $R=\sqrt{3+\varphi}$ | First infinite group and first infinite orbit of zero. |
| $S=2\sqrt{4-\sqrt5}$ | First complete realization of affine endpoints throughout the disk union. |

![Comparison of finite searches near the fivefold threshold](figures/physics/01-radius.svg)

**Experiment.** At $r_*$ and $R$ the searches through length 48 each
find 3,181 points including zero. The [proof at the threshold](../TDCSG/CriticalRadius/Five.lean)
distinguishes the two cases. Finite pictures can agree even when the
corresponding infinite searches have different outcomes.

### 1.1. A patch with arrows

Set $v_j=2E\alpha^k(-\zeta^3)^j$. Consecutive rays $i,j$ at $c$ give
the four corners $c,c+v_i,c+v_i+v_j,c+v_j$. The central angles are
multiples of $36^\circ$. For example at zero with $k=1$, fan A uses
rays $0,2,4,6$. Three thick rhombs leave $144^\circ$ for a thin one.
The first two noncentral corners of its first tile are reached by
`ababb` and `Ab`, the third by `ABABA`. The
[witness table](proofs/physics-rhombs.md) gives all twenty tiles.
[Lean](../TDCSG/Physics/Rhomb.lean) verifies the positions and every
prefix inequality in the real quadratic field, for all $r\ge r_*$.

![The first fan at its actual scale and the six fans magnified for comparison](figures/physics/02-fans.svg)

In [de Bruijn's convention](https://new.math.uiuc.edu/oldnew/quasicrystals/papers/debruijnPenrose.pdf)
a step changes a vertex index by $(-1)^j$. All indices must lie between
one and four. On edges joining 2 to 3, the angles meeting at a chosen
endpoint must agree in being acute or obtuse. Lean checks this local
rule along with the indices. The witness note gives a **written**
extension of each fan to a regular pentagrid dual by perturbing its grid
shifts. Extension ignores the disks.

The distinction matters even at a single center. Fan B replaces ray 6
by 8 and overlaps A. In [control X](figures/physics/03-control.svg) the
rays $4,5,8,1$ still have all corners reachable. The two possible central
indices each force an arrow conflict. One cannot infer the tiles from
the set of vertices. Even the elementary moving-center graph has no
four-cycle. Two different lower labels with a common upper neighbor
differ by $e_i-e_j$, which determines that neighbor uniquely. A drawn
edge therefore needs its own interpretation.

### 1.2. An internal window and a local orbit theorem

For an integer vector $a$ of length five put
$w=\sum a_j$, $P=\sum a_j\zeta^j$, $Q=\sum a_j\zeta^{2j}$.
Every point in the orbit of zero has a unique label with $w=0$ and
$P$ equal to the point. Indeed the moving frame gives
$1-2P(n)=\zeta^j(y+1)$ with $w(n)=0$. Shift $e_0-2n-e_j$ cyclically
to undo the phase. At fixed weight the only rational relation on the
five powers, their sum, leaves no ambiguity. Fourier orthogonality gives

$$
w^2+2(|P|^2+|Q|^2)=5\sum a_j^2.
$$

The physical orbit stays bounded. Bounding the internal coordinate $Q$
therefore leaves finitely many labels. [The lattice theorem](proofs/physics-lattice.md)
gives unbounded internal projection exactly for $r\ge R$. Even a finite
union of translated, rotated and rescaled bounded windows on fixed layers
then catches only finitely many points. This excludes one fixed window
description of the whole infinite orbit. It allows new scales for each
finite observation.

In fact let $p=-E$, $M=2EO$ and
$$
A(z)=\bigcup_{i=0}^4\bigl(\zeta^i(z+1)-1+M\bigr).
$$
The [local and global orbit theorems](proofs/physics-cloud.md) in Lean give
$$
\begin{aligned}
r>R &\implies
\operatorname{Orb}_r(p)\cap B(p,r-R)=A(p)\cap B(p,r-R),\\
r>0,\ z\in D_r &\implies
\bigl(\operatorname{Orb}_r(z)=A(z)\cap D_r\iff r\ge S\bigr),
\end{aligned}
$$
where $D_r$ is the closed disk union. The local statement allows strict
tests. At $S$ the global result includes contacts.

Here is the mechanism. The critical chord implements shifts $u=2E\alpha$
and $\alpha u$ on appropriate subsegments. Going forward by $u$ and back
by $\alpha u$ implements $\alpha^2u$, so the construction iterates.
Extra radius permits rotated copies. Four consecutive directions span
$M$ because $\alpha$ is a unit. Bounded partial sums give short translations
and subdivision by $1=\alpha+\alpha^2$ keeps the intermediate endpoints
on a segment. For each $0<\rho<r-R$ the same word for a given displacement
works wherever both endpoints lie in the closed $\rho$-ball about $p$,
with a common test radius below $r$. Such uniform access to all small
translations on a positive ball fails at $R$. At $S$, density lets one
bring two prescribed endpoints into that ball independently, implement
the conjugated affine motion there and undo the second approach.

Consequently **every finite** $F\subset O$ occurs as $p+2E\alpha^kF$
for all sufficiently large $k$ at any fixed $r>R$. Normalizing a connected
Penrose patch at a vertex puts its edge vectors in $O$. The same argument
works for incompatible patches. Increased reachability makes the arrow
test more important.

**The orbit of zero.** The local equality above also holds with $p=0$
for every $r>R$. The five classes in $A(0)$ are disjoint. To transfer
the result from $-E$, use translations along the critical chord taking
zero arbitrarily close to $-E$. Conjugating by such a translation
costs arbitrarily little extra radius. On every smaller closed ball
about zero one common test radius $s<r$ works for all displacements
in $M$, with a word per displacement valid wherever both endpoints
lie in the ball.

Take either [one-sided Penrose tiling](proofs/walls-tiling.md) and
all unit rhombs meeting the closed ball of radius $L$ about zero.
Multiply the coordinates by $2E\alpha^k$. For all sufficiently large
$k$, the orbit of zero contains all four corners of every such tile,
including tiles crossing the rim. At each of these scales a single
word for each directed side works throughout the crop. The argument
uses the bound $L+4$ on the original corners. The same construction
works on all bounded subsets of $O$, so legality alone leaves the tile
selection open.

**Can a finite experiment certify an edge?** At $r=5/2$ choose an
edge of a placed rhomb through zero in either one-sided tiling. After
sufficient contraction, one all-active word takes its first endpoint
to its second. Ask for disk membership after any signed word at
either endpoint. Each question can depend on the preceding answers.
Whenever a rule accepts this edge after finitely many questions,
arbitrarily close pairs in the same orbit also pass. Both endpoints
of each such pair miss the whole scaled vertex set. The displacement
and the chosen transport word are unchanged. The competitor can
depend on the questions asked. [Finite records and a rim control](proofs/walls-edge-transcripts.md)

What if a **single word moves the whole tile**? Whenever all points
of a rhomb agree on the next disk test after each prefix, deleting
inactive letters gives one rigid motion on that rhomb. At order five
this carries the four corners and the closed region to another
placement in the same palette. Even a single contact matters. For the
rhomb spanned by directions 0 and 1 at zero, the closed left unit disk
moves only the origin. Its image omits the limit of the fixed points
on the outgoing edge. [When a rhomb survives](proofs/tiling-foundation.md)

At **any** radius a rhomb in the
orbit of zero with edge vectors $d$ and $\pm\zeta^j d$, $1\le j\le4$,
has both vectors in $M$. In particular the ten vectors
$\pm\zeta^i E\alpha^k$ cannot serve as edges for $k\ge0$.
[Orbit and scale proof](proofs/physics-single-seed.md) ·
[Independent review](proofs/referee-report-seed-reference.md)

**What does a near copy cost?** For [one family of translations](proofs/priced-edge.md)
at $5/2$, put $L$ equal to the larger least distance in letters from
zero to the two endpoints of the side. If $h$ preserves the geometric
clearances, $550(L+N+1)^2|h|<1$ suffices to preserve every record
through depth $N$. Along the golden shifts indexed by $j$ the displaced
endpoints cost at least $2\varphi^j-L$ letters to reach. A fixed bound
on arrival cost thus excludes these competitors for large $j$. Whether
it excludes all false positives is open.

**Can the first visit identify an edge?** In a neighbourhood of a
fivefold seed with forty strict orbit points at its threshold, one
103-turn word opens access to the centre region. After that entrance,
a single word per directed side works at radius $12/5$ throughout the
seed neighbourhood, once the prescribed crop is sufficiently small.
The same word works between any two sites in the crop with that
difference. Even the exact first-access price agrees for competing
patterns. An explanation of the edges still needs a selection rule.
[Uniform entry and its controls](proofs/separation-synthesis.md#one-barrier-for-a-whole-crop)

Fix $r>R$. For sufficiently large $N$, a two-way local comparison
of every endpoint through depth $N$ excludes the full four-window
Penrose vertex sets and both one-sided limits at every similarity scale. The crop and
error tolerance are proportional to $1/N$ for seeds in a fixed smaller
central ball. At zero a single diagonal and the absence of its inflated
displacement suffice. Hearn’s image motivates the comparison. The
test applies to an image with a specified seed and full endpoint
sampling rule.
[Finite depth tests](proofs/walls-golden-pair.md) ·
[Independent review](proofs/referee-report-pairs-flags.md)

In a golden zoom of all endpoints from zero at $r\ge25/8$, a complete embedded Penrose tiling
can contain at most $1/(5\sqrt5)$ of the points by density. Choosing the
scale and affine class attains that fraction. Even with overlaps the
best $m$ such tilings miss a fraction of order $1/m$. These results
use a written argument in the infinite local limit.
[Zoom and complete tilings](proofs/walls-zoom-boundary.md)

For the full zoom from zero the unweighted diffraction measure
distinguishes the set from every similarity of a generic or one-sided
Penrose model. This holds at each left-continuity radius of the depth
body above $R$, on the even subsequence preserving the five classes.
The written argument uses a positive pair frequency with a missing
$\varphi^4$ multiple. Lean checks the finite residue calculation, the
window coefficient witness and the Penrose crop injection.
[Pair frequencies and diffraction](proofs/walls-golden-correlation.md) ·
[Independent review](proofs/referee-report-census-correlation.md)

### 1.3. A word read from time

There is also a canonical one-dimensional structure. On the half-open
critical chord $(2x-1)E$, $0\le x<1$, the prescribed returns implement
$x\mapsto\{x+\alpha\}$. The $k$th path takes $5+L_x(k)$ letters, where
$$
L_x(k)=\lfloor x+(k+1)\alpha\rfloor-\lfloor x+k\alpha\rfloor .
$$
In particular $L_\alpha$ is fixed by $1\mapsto10$, $0\mapsto1$.
The ones start at $t_j=j+\lfloor(j+1)\alpha\rfloor$, so successive
blocks have lengths $1+L_\alpha(j)$ and the claimed contents.
[The Fibonacci proofs](proofs/physics-fibonacci.md) derive the bits
from legal returns, including ties. Every finite deletion at known
positions leaves a forward record determining $x$. Distinct intercepts
disagree whenever the rotation visits a suitable open interval, hence
arbitrarily far out.

![The two limits at a seam disagree in adjacent positions](figures/physics/08-seam.svg)

**Proposition (written).** In the product closure of the two-sided
records, deleting a finite set of known sites preserves injectivity
exactly when the set contains no adjacent pair.

**Proof.** Choose records converging to a proposed element and pass to
a subsequence whose intercepts converge on the circle. Lift them to
real numbers near the limit and take one side, allowing equality on the
right. Each floor in each fixed finite block then has its right value
or its left limit. The latter is the ceiling minus one, with the constants
canceling in differences. Both limits occur. For a fixed intercept
at most one $j$ has $x+j\alpha$ integral. If there is one, the two records
differ exactly at $j-1,j$. Every $j$ occurs for a suitable intercept.
For distinct intercepts the infinitely many forward disagreements
survive the possible two-site corrections. This proves both directions.
The [formal seam example](../TDCSG/Physics/FibonacciErasure.lean)
takes $j=0$. Compare the more general theory of
[asymptotic Sturmian pairs](https://arxiv.org/abs/2011.08112).

### 1.4. Which parts persist in other orders?

For a power basis at orders 7, 8 and 12 the respective extra frequencies
are $(2,3)$, $3$ and $5$. Including conjugates makes an invertible
Vandermonde system, giving the same finiteness of bounded labels.
This alone supplies no orbit lift. At orders 5, 8, 10 and 12
[the suspension theorem](suspension.md) gives a different uniform result.
At and above criticality the bottom-edge return of **any** finite gluing
of unit squares by two permutations can be programmed with finitely
many words at an irrational slope chosen for the order. For fixed sheet
count even the placement and word pool are uniform in the gluing.
The return is selected by the program. Other words can leave the
section, and the selected path can visit it early.

![Two long order-seven walks and the disk containment test](figures/physics/07-seven.svg)

At seven we have an upper bound. Fold switches as $z\mapsto\zeta_7^k-z$.
Two even walks of lengths 58,470 and 59,472 end at $P,Q$. The relative
rotation fixes $c=(P-Q)/(\zeta_7-\zeta_7^6)$. Center the tests near $c$
by propagating an offset $b$ with alternating sign and the respective
initial phases. With folded bound $s$, a model disk of radius $R_0$
fits if $R_0|c|+|c-b|\le r/2-s$. The
[checked certificate](proofs/physics-seven.md) uses $R_0=1.623576492$,
$s=0.811787388531$ and $|c-b|\le1.9\cdot10^{-13}$ to give
$$
r_c(7)\le 1.623576155885.
$$
At this upper bound one orbit closure contains a ball of infinite-orbit
seeds. At the unknown critical radius, a scaled right turn on a whole
model disk of radius at least this bound would transport a
[dense coset walk](critical-radius/dense-coset-walks.md) and force algebraicity.
There is no passage to that endpoint by rounding the bound.

The [same pair of words](../TDCSG/CriticalRadius/RotationCentresSeven.lean)
also fits a model disk of radius $1.623576156$ at the physical radius
$B=1.623576155884372$. Here $|c-b|\le1.8867\cdot10^{-13}$. A scaled
copy of a strictly larger model generates an infinite sequence of
legal rotation centres approaching zero. The orbit of zero is infinite
at $B$. For any $s>B$ and each irrational real field slope in $(0,1)$,
a pair of words supports the corresponding mechanical sequence
for every starting phase. The displacement can be made arbitrarily
small by choosing the words accordingly.

At $B$ we can already [distinguish two kinds of return](proofs/critical-rotation-centres.md).
If a word returns zero to itself, its spin is $1$ or $-1$.
If we allow the endpoint to approach zero, every fourteenth root
of unity occurs as a fixed spin along a sequence of returns.
Both statements persist at larger radii.

The [strict endpoint test](../scripts/continuation/StrictReturnEndpoint.lean)
also allows a finite-precision experiment below $B$. For each
$\varepsilon>0$ there is one $t\in(1,B)$ such that at every
$r\ge t$ all fourteen phases occur at nonzero endpoints within
$\varepsilon$ of zero. The radius $t$ may depend on the tolerance.
This result gives no single smaller radius with an infinite orbit.

There is also a limit to what finite symbolic data can tell us.
Fix any slope $0\le t<1$, a finite list of starting phases and a
prefix length. At $1.6235761558844$, a [single larger irrational
slope](../scripts/critical-radius/RotationCentres.lean) realized at zero matches
all those prefixes simultaneously. This applies even to the golden
slope, for which no single pair of words at seven works for
all phases and all times.

What extra information would decide the slope? The first bit
at phase $1-b$, with $0<b<1$, tells us whether $b\le t$.
Allow all phases and this first bit already determines $t$.
Alternatively, reveal the [two executing words](../scripts/reviews/RotationCentresReview.lean)
for a full irrational track. Their global translations are
$v_0=td$ and $v_1=(t-1)d$ with $d\ne0$, so $t=v_0/(v_0-v_1)$.
This works even if the radius, starting phase and base point
are hidden.

## 2. What makes a cut visible?

A circle drawn through a cloud of endpoints can also be a test performed
*before* the endpoint was reached. If the unrestricted prefix acts by
$z\mapsto uz+b$, then the next test at $c=\pm1$ pulls back to center
$a=(c-b)/u$. Write $D(w)$ for the finite set of such centers. At positive
radius the validity region and its frontier are

$$
V_w=\bigcap_{a\in D(w)}\overline B(a,r),\qquad
\partial V_w=V_w\cap\bigcup_{a\in D(w)}\partial B(a,r).
$$

Passing all previous tests makes the physical prefix agree with the
unrestricted one. Strict inequalities persist locally. Equality excludes
interior membership. Only the retained pieces of circles matter, and a
piece can be a single point. A validity boundary alone need not cause
a jump of the completed physical map.

![Two contacts in the starting plane for an inverse chord word](figures/physics/04-pullback.svg)

For example at $R$, `babABA` takes $(2\varphi-3)E$ to $E$. The seed
is strictly inside both original disks, yet the last two pulled tests
are tight. Their intersection with the other constraints still has
positive area. How many contacts isolate a point?

### 2.1. Approximate and exact localization

**Theorem ([Lean](proofs/physics-boundary.md)).** Let $p$ have infinite
orbit at $r=r_c(n)$. For any $\varepsilon>0$ one valid word at $p$
has identity affine action and validity domain contained in
$B(p,\varepsilon)$. At order seven one may choose such a seed on an
original boundary.

Take all active centers reached by valid paths at $p$. If a disk of
radius $s<r$ enclosed them, its center could replay every such path
at $s$. A finite subcritical orbit and finitely many slopes give
only finitely many affine frames, contradicting infinitude at $p$.
By compactness and planar Helly, at most three radius-$s$ constraints
already have empty intersection. If $q$ passes their full paths at $r$,
the midpoint identity forces
$|p-q|^2<4(r^2-s^2)$, since otherwise that midpoint would satisfy all
three smaller constraints. Choose $s$ close to $r$, retrace each path
with inverse letters and concatenate. The three-path bound allows
unbounded word length.

For $n\ne0$, $r>0$, uniform bounded length at every precision is
equivalent to a single word isolating $p$ exactly. There are finitely
many words of bounded length. Even allowing negative answers to
conjugated disk tests gives the same exact criterion. Follow the
branches actually taken at $p$, including intermediate tests.
Negative tests in these fixed affine frames are strict. Unless the
active contacts isolate $p$, moving a short distance toward another
feasible point preserves the contacts and all strict tests, hence
the whole branch.
At most three contacts suffice again, this time with open disks whose
closed counterparts meet only at $p$. The resulting enclosing center
and $r^2$ belong to $\mathbb Q(e^{2\pi i/n})$ by the
[contact theorem](../TDCSG/Family/IsolationContacts.lean).
Thus exact localization would settle algebraicity for that radius.
Neither arbitrary precision nor a finite bank separating a fixed sample
supplies that conclusion.

**Which sets admit a finite test at each member?** At a seed with
infinite orbit at the first critical radius, a returning word can
certify membership in any neighborhood of that seed. If no signed word
from the seed ever reaches a rim, every set it can certify contains
such a neighborhood. The criterion recovers precisely the relatively
open sets on the fivefold orbit of zero at criticality and again at
four. At the first radius an entire ball elsewhere in the union gives
identical readings at every depth. At four even a single point on the
rim can change which sets admit certificates.
[Proof and two controls](proofs/registration-synthesis.md)

### 2.2. Turning the strict exterior

Now [change the dynamics](proofs/physics-exterior.md). Rotate only points **strictly outside** the
disk, fixing its boundary and interior. For the branch taking every
turn, the same centers give
$$
U_w=\mathbb C\setminus\bigcup_{a\in D(w)}\overline B(a,r).
$$
This is the complement of a union. It contains every sufficiently
distant input. Two exterior words agree off a bounded set precisely
when their unrestricted affine maps agree. Composing rotations of
opposite angle at different centers yields a nonzero translation for
$n>1$, hence infinitely many exterior actions at every finite radius.

A run of left turns followed by right turns programs a walk of centers.
Starting with $p_0=-1$, choose exponents $i,j$ and use between one and
$n$ letters in each run to realize
$$
p_k\longrightarrow p_k+2\zeta_n^i
\longrightarrow p_{k+1}=p_k+2(\zeta_n^i-\zeta_n^j).
$$
Here $\zeta_n=e^{2\pi i/n}$. Repeated turns in one run keep its center,
while their accumulated phase chooses the direction to the next.
At five this includes all ten orientations of a rhomb side of length
$2|1-\zeta|$. The walk is in **test centers**. No physical starting
point has to trace its edges.

**Exposure theorem ([Lean](../TDCSG/Physics/ExteriorCuts.lean)).**
For $n>1$ and $r>0$ every unbounded programmed walk produces infinitely
many distinct circles carrying arcs of discontinuity for the corresponding
prefix maps through the cutting turn. Indeed scan *all* tests, including
the intervening right centers. A strict positive record $|a|$ exposes
$x=a+ra/|a|$. Every earlier center $b$ satisfies
$|x-b|\ge |a|+r-|b|>r$. The inequalities persist on an arc. Approaching
from the two sides gives either the preceding image or its nontrivial
rotation at distance $r$ from the pivot. Unboundedness supplies
infinitely many records. Subsequent turns can cancel a jump.

The converse intuition that each fresh vertex cuts fails even on a
matched fan. In coordinates translated so the fan center is zero write
$d_j=2(1-\zeta)\zeta^j$. The four rays $d_0,\ldots,d_3$ give fan A
up to similarity. Traverse
$$
d_0+d_1,\ d_1,\ d_1+d_2,\ d_2,\ d_2+d_3,\ d_3,\ d_3+d_0,\ d_0,\ 0 .
$$
All nine vertices and the eight intervening right centers are
[distinct](../TDCSG/Physics/HiddenWalk.lean). For every $r\ge R$ the
[open disks at the four tips and the thin outer corner](../TDCSG/Physics/Hidden.lean)
cover the closed disk at zero. The short vector $d_3+d_0=\alpha d_4$
fills the missing fifth direction. The
[last right disk](../TDCSG/Physics/HiddenBridge.lean), centered at 2,
is also covered by earlier open disks. Consequently adding the last
right test and the central test leaves the all-active region unchanged.
The [explicit replay](proofs/physics-hidden.md) translates the first
corner to $-1$ and compares the prefix ending in $a^3$ with its
extension by $b^4a$. [Lean](../TDCSG/Physics/HiddenExterior.lean)
proves equality of these domains. Other branches may behave differently.

![Exposed exterior cuts and two fresh disks hidden behind earlier tests](figures/physics/09-exterior.svg)

## 3. What cut data determine

A test can split a finite set of orbit points. What is recorded by
the rank across that split depends on which labels are shared.

### 3.1. Intrinsic information

Take the actual left permutation $f$ and a finite window of one orbit.
Give each point incoming and outgoing binary ports. Match the outgoing
bit at $z$ to the incoming bit at $f(z)$, keeping missing ports zero.
Use amplitude one on compatible assignments. If $a,b$ directed edges
lie inside the two sides and $c$ cross, the cut matrix has $2^c$ independent
all-ones blocks of size $2^a\times2^b$ and unused zero rows or columns.
The block label is the crossing assignment. Normalizing gives a reduced
density matrix $\rho$ on the first side with

$$
\operatorname{rank}\rho=2^c,\qquad \rho^2=2^{-c}\rho,\qquad
S_2=-\log_2\operatorname{tr}(\rho^2)=c .
$$

[Lean proves the spectrum and Rényi-2 formula](proofs/physics-entropy.md).
Summing $-p\log_2 p$ over the flat nonzero spectrum gives the same
von Neumann entropy on paper. A two-cycle across the cut contributes
twice. A loop contributes nothing. With labelled sites, all singleton
and pair entropies already recover the undirected multiplicities
$$
m_{ij}=\tfrac12\bigl(S_2(i)+S_2(j)-S_2(\{i,j\})\bigr),\qquad i\ne j.
$$
Edges to other sites cancel. Conversely summing these multiplicities
across any cut recovers its entropy. No direction, loop or coordinate
can be read from this invariant alone.

There is a different [continuation tensor](continuation-tensors.md).
The two germs $1,(z-x)^5$ retain their labels under inverse affine
substitution at order five. Share one bit throughout each observed
orbit class, allowing intermediate points outside the sample. A class
with a hundred sites on either side contributes just one bit. To retain
slope information, formal labels for $\zeta^a(z-x)$ instead obey
$a_y-a_x=-k\pmod5$ along a slope-$\zeta^k$ arrow. A primitive loop
can make this system inconsistent. The labels index a free basis even
though the functions span a line. [Analytic continuation](holonomy.md)
needs a continuous path of germs and separately acts on their values.
Neither a disk word nor the bit tensor provides that path.

### 3.2. Placement

Place the sites at $z_i$. For the cut $U_{t,h}$ above projection
threshold $h$ in direction $t$, integrate half the binary log rank over
$h\in\mathbb R$ and $0\le t\le\pi$. A shared bit contributes on
an interval of thresholds whose length is its projected width.
Integrating yields half the convex hull perimeter, with a segment
counted by its length. Thus the wire model sums directed edge lengths,
while the class model sums half-perimeters. The former follows by
applying the width calculation edge by edge. For one class the latter
can stay bounded while more points are added.

For instance take $Q=i\tan(\pi/5)$ at radius $S$. The supremum over
finite samples of its strict orbit is $5-\sqrt5+4\tan(\pi/5)$ from a
hexagon. Closed contact gives a dense orbit whose convex hull closure
is the stadium $[-1,1]+\overline B(0,S)$, giving $2+\pi S$.
Even the pair $B(Q),A(B(Q))$, where $A,B$ denote the two forward
rotations, changes from zero to $2S\sin(\pi/5)$. The
[geometric proofs](proofs/tensor-geometry.md) identify precisely which
motion the strict test loses.

[OpenAI's *Arithmetic tensor geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
assigns calibrated values to shared indices using spectral systems
that respect local restriction, products and direct sums.
The [rank and placement calculations](orbit-tensors.md) above can be
obtained directly. One cannot simply declare the integrated log rank
to be such a system on arbitrary tensors. Put disjoint blocks carrying
one size-$q$ wire each on successive unit segments at $0,1,2$.
Each has integrated value $\log_2 q$. Their sum has rank $q+1$ at each
interior threshold and value $2\log_2(q+1)>\log_2 q+2$ for $q>1$,
violating the corresponding scaled sum bound. See the
[formal counterexample](proofs/tensor-spectral.md). The preprint's
general simultaneous norm and divisibility error theorem remains
external. The [local formal bounds](proofs/tensor-robust.md) have
additional hypotheses.

For $h$ disjoint or nested cuts the [large modulus theorem](proofs/tensor-laminar-power.md)
uses permutations of copies to select one of $m$ summands retaining
a fraction $2^{-16h}/m$ of every target rank. The relative Frobenius
error must be at most $1/256$ and the modulus must clear the mesh
and the permutation denominators. Three independent wires on a
triangle qualify even though every site cut misses a wire.
[Independent review](proofs/referee-report-power-grid.md)

### 3.3. Reconstructing class polygons

For the order-ten Taylor tensor, retain the rank on each half-plane cut
of a fixed finite sample. If the marks are distinct and no three are
collinear, four cuts near the line through a pair recover a weighted
edge test. At depth ten the resulting graph gives the hull and return
order of every nonsingleton sampled component in the earlier cores.
The weighted hulls determine the complete half-plane table. In a
seven-mark weighted partition, the origin belongs to the interior of
two triangular hulls and all half-plane readings agree under either
assignment. Strip cuts in a single direction with distinct projections
can recover the interior membership by testing successive sites.
[Polygon and strip proofs](proofs/tensor-polygon-cut.md) ·
[Independent review](proofs/referee-report-polygons-clocks.md)

### 3.4. Recovering unlabelled sites with calibrated strips

At depth ten an exact strip scan in a separating direction locates
the projected marks with another sampled member in their strict orbit.
The singleton readings recover return orders, and consecutive
detections recover class membership. With a known countable candidate
set, one generic slope recovers the planar locations. For a fully
visible sample and a known height bound, the spacing in a separating
first scan sets the tilt of a second scan that locates every mark.

For any preset list of $m$ angles, at $r>2$ two disjoint samples of
$2^{m+1}$ marks each can fit in any ball about the right centre.
Each sample consists of visible regular half-turn pairs. All strip
ranks agree in the listed directions at every depth, and no strict
orbit meets both samples.
[Strip recovery and counterexamples](proofs/tensor-strip-recovery.md) ·
[Independent review](proofs/referee-report-tenfold-strips.md)

### 3.5. Volume and selection for a cycle of branches

Let $f$ be a nowhere-zero holomorphic vector on $R^{-1}<|w|<R$,
$R>1$. Read it on the $d$ sheets over $z=w^d$ and normalize each
vector separately. Their product tensor has rank one across every
cut. Its squared alternating projection times $d!$ gives the Gram
determinant $\Delta$ of the unit vectors. For independent columns,
deleting one column and dividing the remaining Gram determinant by
$\Delta$ gives the squared norm of the corresponding exact selector
on their span. The selector keeps that column and kills the others.

For two sheets and two coordinates, [Lean](../TDCSG/Physics/AnnulusGram.lean)
proves the best uniform lower bound is $(2R/(R^2+1))^2$, attained by
$(1,w)$. In matching dimension $d$, put $L=\log R$ and
$C_k=\cosh((2k-d+1)L)$ for $0\le k<d$. The [written proofs](proofs/tensor-annulus-gram.md)
give the largest guaranteed determinant $\prod_k C_k^{-1}$ for
$w^k/\sqrt{C_k}$ and the least worst selector norm
$\sinh(dL)/(d\sinh L)$ for $w^k$. Each prescription is unique up to
a fixed unitary and a common nowhere-zero holomorphic factor. They
differ from three sheets onward. One extra coordinate always improves
the guaranteed determinant.
[Independent review](proofs/referee-report-scan-annulus.md)

### 3.6. How much comes from the points and how much from the labels?

Take the same sixteen points in the fivefold orbit of zero at
$r_*=\sqrt{6-\sqrt5}$. Each point has its opposite. Group the
eight opposite pairs into four pairs of pairs. A line through zero
away from all the points selects one endpoint of every opposite
pair. In each group record whether the two selected endpoints
have different labels. Turning the line through half a turn gives
eight readings in each of the two experiments below.

[![The same line on sixteen points gives two different readings](figures/tiling/switch.svg)](proofs/switch-plate.md)

The dashed line reads $0111$ or $1101$, depending on the grouping.
Use all eight words of each experiment as the allowed basis states
of a four-qubit register. The first choice permits an encoder that
protects a qubit against any one known erasure. For the second,
even arbitrary complex superpositions cannot protect one qubit.
The first table also occurs by sampling a rotation of slope $4/9$.
For the second, no choice of rotation, four fixed taps and fixed
bit complements suffices, even allowing a fresh phase for each row.

The [orbit](proofs/finite-switch.md) has exactly 71 points.
Both readings therefore occur below the onset of infinite orbits.
The [cut construction](proofs/switch-synthesis.md) explains why the
same points allow many choices of table. The [quantum test](proofs/star-capacity.md)
concerns which encoders those tables permit. The grouping is supplied,
and the disk words do not prepare the superpositions.
[Exact paths and reproduction](proofs/switch-plate.md) ·
[Independent distance check](proofs/referee-report-star.md)

### 3.7. When can a single orbit support every register size?

Allow each line its own offset. The orbit above has [32 links](proofs/movable-cut.md)
on 64 of its 71 points. As the line moves, each link swaps which endpoint
it contributes. Assign the two visits of each of sixteen bits to two
links. The sites support every such order, with strict inequalities
that survive sufficiently small perturbations. One retracing walk fits
seventeen bits. The site histories rule out 34 distinct readings.

[![Two cuts exchanging one link and the obstruction to 34 distinct readings](figures/tiling/movable-plate.svg)](proofs/movable-plate.md)

Suppose an isometric encoder is supported on words read by lines with
one common labelling. Every disclosed one-qubit loss must be correctable.
For logical dimension $k\ge2$ the [sharp bound](proofs/capacity-synthesis.md)
is $2k$ physical qubits, hence $8k$ distinct orbit points. For instance,
at $\sqrt{6-\sqrt5}$ the zero orbit first supports dimension eight and
cannot support nine. This counts sites, without charging for the
motions to reach them or for the external quantum operations.

**Every infinite orbit attains the planar optimum at every dimension.**
An infinite orbit has infinitely many points in the overlap. One allowed
nonreal turn supplies a second copy. In [the selection argument](proofs/orbit-sweep.md)
the orientation of triples of points determines two ordered lists.
Joining corresponding entries produces the links. No particular tiling
or frequency law is needed. For the fivefold seed zero, unbounded
capacity begins exactly at $\sqrt{3+\varphi}$. With a half turn on
the left, the [first infinite radius doubles](supercritical-radii.md#one-half-turn)
and the left center witnesses it.

### 3.8. Recovering the arithmetic regime from the memory

Fix a common radius $r\ge0$ and two orders $m,n\ge2$. Allow a
choice of seed, then draw all sites from its orbit. Let $k\ge2$
be the number of logical dimensions protected against one disclosed
erasure in the affine model. How does the largest possible $k$ grow
with $r$? The answer detects three cases.

| Least common multiple | Achievable dimensions |
|---|---|
| $2$ | Exactly those with $8k-2<r$ |
| $3,4,6$ | The largest dimension grows quadratically with $r$ |
| Any other value | Unbounded for each $r$ at or above the first infinite-orbit radius |

For [two half turns](proofs/growth-half.md) each orbit lies on at
most two horizontal lines. Each active turn reverses the sign of the
height. At $r=8k-2$ a nonreal seed has at most $8k-1$ sites, one
short of the minimum. A real seed has a collinear orbit, which
cannot supply a qubit. For every larger radius a suitable seed off
the real axis achieves the bound.

In the middle case, all orbit points lie in at most six translates
of a square or triangular lattice. [Counting lattice points](proofs/growth-upper.md)
gives $k\le25(1+r)^2/3$. For a lower bound start at zero. Two
independent translations and their negatives build an integer grid.
Using primitive coordinate pairs avoids repeated directions through
the origin. The [resulting cuts](proofs/growth-grid.md) support
$k=t^2$ already at $r=64t+20$ for every integer $t\ge2$.
In the last case one infinite orbit suffices for every $k$, even
though the choice of sites can vary. All three comparisons allow
arbitrarily fine cuts.

What if the seed is chosen first? The [growth classification](proofs/growth-synthesis.md)
gives the same growth exponents for every fixed seed off the real
axis, though the threshold can change. On the real axis only the
two-half-turn exponent changes, since the entire orbit stays on that
line. For a noncrystallographic least common multiple,
each fixed seed works for all sufficiently large radii, even when
one generator is a half turn. That last radius may depend on the
seed. For each positive radius the top and bottom of the half-turn
disk still form a two-point orbit.

The [criterion for general site sets](proofs/censored-sweep.md)
makes the role of geometry precise. Unbounded dimension is possible
exactly when every line misses infinitely many available sites.
Above the fivefold onset this remains true inside any open ball
about zero on an infinite orbit, even after deleting a set whose
closure has empty interior. This conclusion concerns the endpoints.
An intervening turn could pass through a deleted site.

A fixed safety margin changes these rates. In [the clearance test](proofs/clearance-lower.md),
require a witness for every occupied word whose line stays at least
$\epsilon>0$ from every selected site. If the available sites form
a dense subset of a ball of radius $R>0$, dimension $k\ge2$ fits
exactly when $\epsilon<R\sin(\pi/(4k))$. For an infinite fivefold
orbit the [growth estimate](proofs/referee-report-growth-synthesis.md#sharp-clearance-in-a-ball-written-proof)
then gives largest dimension $\pi r/(4\epsilon)+O_\epsilon(1)$
as $r$ grows. The argument uses distinct sites that may lie
arbitrarily close together.

### 3.9. Which measurements still identify a term?

A rank profile records the flattening rank of one hidden binary
term at each labelled cut. Two terms with the same profile cannot
be distinguished by any sequence of these tests. On a strip of
sixteen integer sites, exchange selected endpoints while leaving
the sites fixed. The number of distinct profiles falls from sixteen
to nine. Every optimal encoder of the qubit still works, with its
original decoder.

[![The same qubit on three strips with sixteen, nine and sixteen rank profiles](figures/tiling/strip-plate.svg)](proofs/strip-plate.md)

For $k\ge2$ take $2k$ bits and exchange $d$ designated pairs in
both halves of the [strip construction](proofs/strip-labels.md). For each
exchanged pair the profile reveals just the sum of its bits. The
two bits of each untouched pair remain individually identifiable.
The $4^k$ hidden terms give $3^d4^{k-d}$ profiles and the least
number of predetermined rank measurements to recover a profile
is $2k-d$. The loss of classical information occurs on the same
sites with the entire family of optimal quantum encoders unchanged.

Choosing the next cut after each answer leaves the same worst-case
cost $2k-d$ on these strips. Once the first query is fixed, one
hidden term has a competitor for each other boundary. The two terms
agree everywhere except at that boundary and its complement. The
[adversary](proofs/adaptive-profile.md) can therefore follow a single
transcript and use any boundary the policy missed.

A change to one row can make feedback useful. At width six, swap
the first two switches of the second pass. All even rows still
support the same qutrit. For any seed in the closed disk union at the fivefold necklace
radius, there is a stable placement in its orbit on which six
predetermined measurements are necessary to distinguish all 64 terms. The [explicit adaptive
policy](../scripts/tensor/AdaptiveProfile.lean) does so in five. Here the
data are ranks of a single hidden term in a known placement. The
policy has no access to the amplitudes of an encoded quantum state.

With only three qubits exact correction is impossible. In the
[approximate experiment](proofs/spin-reference.md), one encoded
qubit can retain squared overlap $(2+\sqrt3)/4$ with every initial
pure joint state of the qubit and an arbitrary finite reference,
after any one disclosed loss. This guarantee is optimal even when
all eight basis words are allowed. The six words used by an
optimizer occur in a fivefold experiment. Their amplitudes, phases
and recovery operations are supplied separately.

If the receiver does not learn the erased site, even the [order
of the two survivors](proofs/hidden-spin.md) affects recovery.
Suitable local phases make all three channels identical when
the surviving registers arrive in cyclic order, starting just
after the missing site. One decoder then achieves the disclosed
optimum. With that same encoder in increasing order the best
guarantee drops to $1/2$. The middle loss reverses the two
registers. The [four-qubit calculation](proofs/spin-quartic.md)
detects this reversal in the sign of one determinant while all
three quartic moments stay fixed. The optimum over all encoders
in increasing order remains open.

### 3.10. How far can the sites stay from every used cut?

For a register of logical dimension $k\ge2$, require every occupied
word to have a separating line at distance at least $\epsilon>0$
from **every** labelled site. What margin can one guarantee in
a disk of radius $R>0$? Whenever the sites can be chosen from a
dense subset of the disk, the exact answer at minimum width is
$$
0<\epsilon<R\sin\!\left(\frac{\pi}{4k}\right).
$$
The same upper bound holds with any number of bits, even if the
supply of sites is finite. For one logical qubit in a unit disk the
supremum is $\sin(\pi/8)$, and no placement attains it.

The [upper bound](proofs/clearance.md) uses the recovery condition
twice. The encoder needs at least $2k$ occupied words and at least
$2k$ physical bits. Place normals to the corresponding lines in
order on a half-circle. For any two consecutive words at least one
link changes orientation. At the limiting clearance every angular
gap must be equal and each changing link must be a diameter in a
prescribed direction. Only one link per gap could then change, yet
at least $4k$ distinct links have to reverse.

For [the converse](proofs/clearance-lower.md), pair links along
$2k$ equally spaced diameters and take the cuts in between. Just
below the limit we can choose all $8k$ endpoints at distinct
radii, then perturb them into the dense subset without losing the
margin. This allows the endpoints to be chosen independently. It
gives no minimum separation between sites and no bound on how many
disk rotations are needed to reach them.

### 3.11. How much wall separates a fivefold orbit?

Forbid a closed set $D$ of points and check the entire trip.
A site survives from $a$ if some signed disk word from $a$
reaches it without touching $D$, including at either endpoint.
Call these sites the component of $a$. A finite component may
still support an endless walk by retracing steps.

For any common order at least three, [a component is infinite](proofs/wall-capacity.md)
exactly when it carries arbitrarily large logical dimensions
with one disclosed erasure. Indeed, suppose only $u$ sites lie
off some line. For each of the four signed letters, a last active
step from the line back to itself has at most one destination.
The rotation carries the line to a nonparallel line. Counting
the anchor, those four destinations, the $u$ exceptional sites
and their possible images gives at most $5u+5$ sites in all.
This proves the geometric hypothesis of the criterion in §3.8.
The argument uses the whole component. A crop can remove the
intermediate sites.

Now take order five and write $R=\sqrt{3+\varphi}$. For a set
of seeds $S$, let $C(r,S)$ be the infimum of the lengths
$\mathcal H^1(D)$ over closed sets that leave only finite components
on all the prescribed orbits. The [cost theorem](proofs/precision-synthesis.md)
gives the following distinctions for $r>R$.

* The cost vanishes exactly when every orbit in the family is finite.
* One infinite orbit already forces a cost of at least $(r-R)/4$.
  The three return words on the critical chord have fourteen
  distinct prefixes, but [eight projections](proofs/precision-plate.md)
  suffice to read every perpendicular shift. Their images of the
  wall must cover $[-(r-R),r-R]$. No projection increases length.
* For a countable family containing an infinite orbit the cost is
  finite. At large $r$ it lies between $c r^2$ and $1800(r+1)^2$
  for some $c>0$ independent of the family. The [lower estimate](proofs/wall-lower.md)
  counts translates of a critical chord that the wall must meet.
  The [upper estimate](proofs/wall-price.md) keeps finitely many
  exits for each of countably many anchors and includes a collection
  of lines containing their limit points.
* If the subset of seeds with infinite orbits has Hausdorff
  dimension greater than one, the cost is infinite. Each such
  seed must lie in a copy of the wall under some unrestricted
  word. Countably many isometries cannot raise its dimension.

The order of choices matters. For a countable family we can
fix a compact wall arbitrarily close to the infimum. No single
surviving component on those orbits carries unbounded dimension.
Yet in a prescribed infinite orbit one may subsequently choose
**any finite dimension** and find a component that supports it.
For a central crop of radius $0<\rho\le r-R$, even the sharp
clearance interval from §3.10 is preserved. The [joint test](../scripts/walls/PrecisionSynthesis.lean)
locates a second placement in that same component for which
$m$ adaptive rank queries are necessary and sufficient, and the
same ordered table has minimum tap span $2m-2$ at slope
$m/(2m+1)$ with independently chosen phases, for $m\ge2$.
The two placements can share sites. The theorem does not
require the words to have bounded lengths across all dimensions.

[![Fivefold chord prefixes and the projected barrier length](figures/tiling/precision-plate.svg)](proofs/precision-plate.md)

## 4. A qubit in the order of six returns

Two intercepts on the chord give the records
$$
x=1/10\longmapsto010110,\qquad x=1/5\longmapsto011010 .
$$
Each path takes 33 letters, wraps three times and has the same lifted
transport (§6). Their cyclic triples also agree as multisets. Those two
facts have different uses. Total transport forgets which path ran.
Triple counts let us hide that information from a short interval while
keeping it elsewhere.

[Li and Boyle](https://arxiv.org/abs/2311.13040) use local
indistinguishability of tilings and coherent sums over symmetries,
including Fibonacci constructions. Here the disks supply two **finite
classical strings**. We add a Hilbert space, shifts and coherent
preparation. Closing either record into a ring creates adjacent zeros,
which no fresh forward return can produce because $2\alpha>1$.

**What can the return strings protect by themselves?** At one slope,
every nontrivial code supported entirely on contiguous strings has
distance one. Even with arbitrary complex amplitudes, some single
erased bit carries logical information. The proof uses prefix sums.
As the starting phase increases, each prefix count takes at most two
successive values, with a single jump. These jumps separate the distinct
strings. Consequently the total and the one-bit sums determine every
complex weight on the strings.

[Sampling at fixed times](proofs/factor-leak.md) changes the answer.
Keep returns $0,2,5,7$, numbering from zero, and prepare
$$
 |0_L\rangle=(|0000\rangle+|1111\rangle)/\sqrt2,\qquad
 |1_L\rangle=(|0101\rangle+|1010\rangle)/\sqrt2.
$$
All four strings occur on [one legal eleven-return path](proofs/referee-report-samples.md)
at the first critical radius, starting at phase zero. Use the same four
offsets relative to return 0, 1, 2 or 3. Any known single erasure is
correctable.
Losing the first two sites reveals the logical bit through their parity.
No common sample list at one slope gives distance above two. Three
sites give at most [six distinct readings](proofs/pattern-synthesis.md),
fewer than the eight required by the [support theorem](proofs/support-menu.md).
The same four complete records occur at the periodic slope $8/13$.
This comparison isolates the effect of choosing the registers. It
does not supply coherent preparation from disk rotations.

![Sixteen returns give eight binary rows. Four installed sites and an adaptive three-read tree distinguish them. The four even rows support a qubit.](figures/tiling/sample-table.svg)

In the [eight-row experiment](proofs/sample-plate.md), the four code
words occupy the even rows. The periodic control agrees on the first
33 returns from phase zero. Return 34 gives one for the golden slope
and zero for $8/13$. The tree on the right identifies a classical row.
Reading out a row of a coherent state would reveal logical information.

[The comparison extends to every size](proofs/pattern-synthesis.md).
For $m>0$ set $B(i,j)=1$ when $j<i\le j+m$, with $0\le i<2m$
and $0\le j<m$. No choice of $m$ times on a mechanical word at
one slope can give more than $2m$ distinct readings as phase varies.
On the phase-zero golden path, a suitable stride realizes every row
arbitrarily late. A word of slope $m/(2m+1)$ does the same at stride
two. This periodic control depends on $m$ and can use different
starting times. For $m\ge2$, no periodic mechanical word with a
shorter period realizes the full table at equally spaced taps.
Here each bit records whether a step crosses an integer. For
[unrestricted binary sequences](../scripts/reviews/PatternReview.lean),
repeating $m$ zeros followed by $m$ ones already attains the counting
bound $2m$. With four taps the respective minimum periods are nine
and eight. The figure uses period thirteen to match even the
intervening bits over the displayed record.

The spatial realization uses the higher [fivefold necklace
radius](../TDCSG/Supercritical/Necklace.lean). Fix
$r\ge 2\sqrt{4-\sqrt5}$ and disclose an excluded set with
arbitrarily large holes in the internal plane. One can install $m$ surviving chart-zero sites
whose readings on $2m$ prescribed seed packets give exactly $B$.
One fixed installation attains the optimal worst-case read count
$\lceil\log_2(2m)\rceil$. This measures access to binary tests. The
locations, waiting times and physical preparations are separate costs.

**How much can this table protect?** Require a single isometric
encoder supported entirely on the $2m$ rows of $B$. The decoder
knows which site was lost. For $m\ge2$ the [maximum logical
dimension](proofs/pattern-capacity.md) that allows exact recovery
after any one loss is $\lfloor m/2\rfloor$. Thus six physical bits
can protect a three-dimensional quantum system. The bound permits
arbitrary complex amplitudes. For a nontrivial logical space, the
amplitudes at opposite rows agree up to phase. Two neighboring
occupied classes carry collinear amplitude vectors. An independent
family must therefore skip at least one class between choices.

Take the equal superposition of rows $2i$ and $2i+m$ for each
$0\le i<\lfloor m/2\rfloor$. For $m\ge4$ the resulting code has
distance exactly two. Pair consecutive sites, including a final
extra site in the last block when $m$ is odd. This encoder corrects
a known erasure precisely when the lost sites meet at most one
block and every block has a survivor. For example, at five sites
the blocks are $\{0,1\}$ and $\{2,3,4\}$. Losing sites 2 and 4
is correctable, while losing sites 0 and 2 at the same separation
is fatal. For adjacent pairs, 2 and 3 are correctable while 0 and 1
are fatal. These [tests](../scripts/tiling/PatternCapacity.lean) use the
column order of $B$. Transferring a claim about physical adjacency
requires the actual geometry of those sites.

For even $m\ge4$, [rigidity at maximum dimension](proofs/pattern-rigidity.md)
holds for all complex amplitudes. Choose every other complementary
pair, allow an arbitrary relative phase within each pair, then
change the logical basis by a unitary matrix. These choices give
every optimal encoder. Recoverable losses are precisely the empty
set and all singletons. In the paired basis erasing both sites of
a band exposes a logical off-diagonal entry. Erasing sites from two
bands reveals a difference in basis probabilities. Both effects can
occur together. A change of logical basis can change the signs and
entries measured by either test. It leaves the correctable sets fixed.

Five sites permit more freedom. Besides the four-row construction,
[a six-row code](../scripts/tiling/PatternRigidity.lean) occupies classes
$0,1,3$. Its first two classes share one logical direction and a
negative sign cancels the two contributions at their common switch.
The other class carries the second direction.

The [paired diagram](proofs/capacity-plate.md) uses one legal path
of 32 returns. At a spacing of five returns the ten rows all occur,
including the four words carrying the qubit. When 0 and 1 are erased
the two basis inputs leave identical states on the lost sites.
The equal superpositions with opposite signs give off-diagonal
entries $1/2$ and $-1/2$ there. Losing sites 0 and 2 exposes a
different observable, the parity of the erased bits.

[The quantitative obstruction](proofs/factor-quantitative.md) also
applies to approximate recovery of contiguous records. In the span of
any two distinct logical columns, some orthonormal pair differs in the
probability of a one at one site by at least $2/[n(n+1)]$, where $n$
is the record length. Erase that site and test entanglement with an
untouched reference qubit. Every decoder in the finite model fails the
test with probability at least $1/[n(n+1)]^2$. Both the pair and the
site are chosen before the decoder.

The [golden construction](proofs/golden-leak.md) matches the order
of the probability gap for every $n\ge12$. Fix $m\ge1$ with
$n\ge24m-12$. Every supported string occurs arbitrarily late on
the same fivefold path. Varying the input over all superpositions
and the observation over all sites gives maximum bit gap $1/m^2$.
For this particular code each site with index $k<2m$ leaks the
same absolute gap on the basis states. Every singleton erasure at
$k\ge2m$ is exactly correctable. The [optimal decoder](proofs/golden-bell.md)
for a known loss preserves the two diagonal entries and multiplies
off-diagonal entries by the overlap of the square roots of the
erased bit probabilities. For $m\ge6$ the optimal failure on a
maximally entangled input at each leaking site lies between
$1/(4m^4)$ and $1/m^4$. Taking $m$ proportional to $n$ gives
the inverse fourth power in register length.

### 4.1. A decoder and its two hypotheses

Index rows by a logical symbol $b$ and a sample $i$ among $N$ possibilities.
For a known erasure write the lost pattern as $E(b,i)$ and the retained
one as $R(b,i)$. Give row $(b,i)$ amplitude $x_b/\sqrt N$. Suppose

1. each retained row identifies $(b,i)$ uniquely, and
2. the histogram of lost patterns is independent of $b$.

Match samples with equal erased strings by permutations $\sigma_b$.
On the retained support relabel
$|R(b,\sigma_b i)\rangle\mapsto |b\rangle|i\rangle$.
The first condition makes this isometric. The second factors the
relabelled state as
$$
\Bigl(\sum_b x_b|b\rangle\Bigr)\otimes
N^{-1/2}\sum_i|i\rangle|E(0,i)\rangle .
$$
Discarding the sample and lost systems leaves all logical matrix units
intact. This is a constructive case of
[Knill–Laflamme correction](https://arxiv.org/abs/quant-ph/9604034).
[Lean proves the identities on the reached support](proofs/physics-code.md).
To define a channel on all inputs one can first project onto that
support and send the complementary outcome to a fixed state. This
extension and physical gate synthesis are separate from the proof.

For the six sites use all six cyclic shifts of each record with equal
amplitudes. The twelve rows are distinct. Since all have weight three,
any one missing bit is determined by the rest. Every position is one
in three shifts of each row family. Thus any known one-site erasure is
correctable. Simply writing down the two unshifted records would lose
the relative phase upon erasing a differing bit.

The same decoder works on observed tile rows. A
[three-site test](proofs/tiling-foundation.md) assigns two different
tile types to identical singleton regions. The rows have marks
$(i,i,b\mathbin{\oplus}i)$, with $i$ a uniform sample bit. Erase the
first site. The remaining marks distinguish all four rows, and the
erased mark reveals only the sample. Alternatively retain all three
regions and discard all marks. The resulting state is independent of
the logical input. This control isolates information supplied by the
encoder.

A different [six-site code](proofs/support-menu.md#six-sites-one-encoder)
repeats a triple of prescribed parity. Every adjacent loss of two sites
is correctable. Two opposite losses expose phase information even though
the lost states agree on basis inputs. Its distance is two, strictly below
the [support bound](proofs/support-menu.md#how-many-patterns-does-a-quantum-memory-require)
of three. Here the cyclic order and labels are prescribed by the encoder.

With [three copies per bit](proofs/one-chart-code.md), a change of
logical basis gives Shor's nine-qubit code. The distance is three,
optimal on the eight selected rows. All eight occur with bounded gaps
as a fixed list of internal addresses moves through a single fivefold
chart at or above the necklace radius. The physical seed remains in
one orbit. Turning these readings into a coherent state requires an
encoding operation. The [paired figure](figures/tiling/one-chart.svg)
shows the witnesses at radius three and counts the 127 correctable
losses among all 512 subsets of sites.

**Can the same rows distinguish rotation orders?** Fix orders $m,n\ge3$
and $r\ge680$. Let $O$ be the physical orbit of zero and read a bit at
address $u\in O$ with shift $x\in O$ by testing $u-x\in O$. Every order
pair supplies the eight rows for the nine-qubit register. Can we choose
eight shifts together with three infinite lists of distinct addresses,
one per bit, so that the same shifts give the corresponding repeated
rows for every positive prefix length? This is possible exactly when
$\operatorname{lcm}(m,n)\notin\{1,2,3,4,6\}$.

The third rotation direction supplies bounded, distinct offsets through
the fractional parts of multiples of an irrational number. Requiring
positive minimum spacing even within the first list imposes a finite
bound for all orders. The code distance stays three once each bit has
at least three copies. The comparison measures how many distinct sites
can carry the prescribed readings. It leaves the choice of shifts and
the coherent gates to the encoder.
[Construction and converse](proofs/physical-support.md)

### 4.2. The exact cost of widening an erasure

Repeat each bit $m\ge1$ times and double the resulting period. On this
$12m$-site ring use the $6m$ distinct shifts of each doubled string.
Every known subset of an interval of length $2m+1$ is correctable.
Every such full interval sees at most three shifted blocks. Each seed
has the cyclic triples
`001`, `010`, `011`, `100`, `101`, `110` once each.
Match the triples at fixed fine offset. The unbroken complement contains
a period, which identifies both the seed and shift.

![A seven-site burst for m equal to three, with the first leaking extension](figures/physics/06-records.svg)

Now erase a full interval of length $2m+1+a$, $0\le a\le m$.
Exactly $a$ of the $m$ possible offsets expose a fourth block. At four
of the six triples its fourth bit differs between seeds. No alternative
matching recovers these misses. Two unequal fine offsets would place
a visible transition at different locations unless three consecutive
bits agreed, which neither seed permits. The triple then fixes the
coarse label. Hence the unmatched fraction is $D=4a/(6m)$.
On tracing out the sample only rows with the same sample interfere.
On tracing out the loss only equal lost strings interfere. Diagonals
survive and off-diagonals acquire a factor $1-D$. In particular
$$
\mathcal C(X)=(1-a/(3m))X+(a/(3m))ZXZ,\qquad
Z=\operatorname{diag}(1,-1).
$$
[Lean proves this channel](proofs/physics-approx.md) also with arbitrary
finite reference systems, and optimality among sample permutations.

**All decoders (written).** Without dividing the diamond norm by two,
the minimum error is exactly $D$. The displayed channel gives the upper
bound by unitary invariance. The encoded plus and minus input states
after erasure have trace-norm difference $2(1-D)$, since each matched
pair contributes an orthogonal two-dimensional block with eigenvalues
$\pm1/(6m)$. Trace-norm contraction and the triangle inequality give
$2\le 2\epsilon+2(1-D)$ for any decoder of diamond error $\epsilon$.
Thus even one extra site prevents exact recovery, though its cost tends
to zero with $m$. This result concerns a known interval. It gives no
equal guarantee for as many scattered erasures. For general approximate
correction using a different objective, see
[Bény and Oreshkov](https://arxiv.org/abs/0907.5391).

**Unequal Fibonacci blocks (written).** Under $h(1)=10$, $h(0)=1$
the image lengths $(A,B)$ evolve from $(1,1)$ by $(A,B)\mapsto(B,A+B)$.
For the doubled inflated seeds the [first leaking interval](proofs/physics-code.md)
has length **exactly** $2(A+B)$ on $6(A+B)$ sites, giving a correctable
fraction approaching one third. To see why, give bits positive costs
$x,y$ and minimize the interior cost of a substring whose two counts
differ. Both endpoint choices on both sides must give unequal counts,
since shorter marginal counts agree. A minimizing interior after
inflation thus starts and ends in one, so parses as $h(v)1$.
Occurrence differences descend to those of $v$ with both endpoint
bits complemented. The minimum satisfies $L_{k+1}(x,y)=y+L_k(y,x+y)$
with $L_0(x,y)=x+y$. Setting both costs to one and restoring endpoints
gives the stated length. The surviving full period identifies the row
by unique cyclic parsing. The same note derives the optimum diamond
error from the normalized lost histograms for any injective retained
table with two logical symbols and uniform amplitudes. It is
$1-\sum_e\sqrt{P_0(e)P_1(e)}$ by aligning normalized sums within
each lost pattern. For the inflated seeds put $S=A+B$. At erased length
$2S-1+d$, $0\le d\le S+1$, the [written calculation](proofs/physics-code.md#the-whole-fibonacci-error-curve-through-one-period-written-proof)
gives the minimum error
$$
\frac{2\min(d,S)+\min(d,A)+\min(d,B)}{3S}.
$$
A maximal matching run $v$ inflates to $h(v)1$. Only four original runs
between the seeds can contribute at these lengths. Counting the windows
inside them gives the formula.

### 4.3. Preserving a message while identifying a common motion

Take distinguishable registers on the six sites of the adjacent squares
in §6.4. One unknown signed word acts on every register. No ancillary
system bypasses this action. Let $D$ be the group of word actions fixing
the sites. The output reports the motion modulo a subgroup $B$ of $D$
that contains the common scalars and is invariant under every planar
permutation of the action. Each basis string $x$ has a character $\chi_x$,
the phase it acquires under elements of $D$.

Lean gives the exact logical dimension for every length $k$. Choose a
length-$k$ string $x$ and let $m_x$ count the planar permutations fixing
the restriction of $\chi_x$ to $B$. For each character $\chi$ on $D$
agreeing with that restriction, let $q_*(\chi)$ count strings of length
$k$ with character $\chi$ and at least three distinct sites. The answer is
$$
 \max_x\ \min_{\chi|_B=\chi_x|_B}
 \left\lfloor q_*(\chi)/m_x\right\rfloor .
$$
For full projective readout, nine slots protect 52 logical dimensions,
enough for five qubits. Ten slots protect 402. Including strings that
use just one or two sites would instead give the upper bound 404 there.
[Signed projection and capacity](proofs/physics-square-census.md) ·
[Independent review](proofs/referee-report-census-correlation.md)

The sequence of optimal projective dimensions $C_k$ also determines
two natural boundaries. For $\sum_{k\ge0} C_k z^k$ the simple pole
at $1/6$ has residue $-1/368640$. Subtracting the geometric term
leaves a series with natural circle $|z|=1/\sqrt{20}$. For
$\sum_{k\ge9} C_k^{-s}$ the corresponding boundary is
$\Re s=\log(\sqrt{20}/6)/\log 6$. The simple poles to its right
are $2\pi i j/\log6$ for integers $j$. Lean proves that neither
boundary permits a meromorphic continuation at any point. Two
triangles of character sums give a noncancelling correction to
the leading dimension $6^k/61440$. The extensions to intermediate
phase subgroups and the rational ordinary series for planar readout
have written proofs.
[Capacity series](proofs/physics-square-boundary.md) ·
[Independent review](proofs/referee-report-capacity-observer.md)

### 4.4. Preserving a message while reading three loop counts

At conductor $N=5^{e+2}$, write $m=4\cdot5^e$. Use one period
of coefficients with the counting norm. The input is supported on
the units, and its Fourier transform is also supported on the units.
In the five-mode decomposition of each unit fibre this condition
removes the constant mode. The turn multiplies coefficient $a$
by $e^{2\pi i a/N}$. One detector identifies zero, one or two turns
and recovers the same coherent message under each label.

Lean gives the exact dimension $3m/2-1$ when all output is
accessible, and $m$ when the detector projects to primitive
output. At conductor 25 these are five and four. Any gain requires
some one-turn leakage. An optimal code can keep every two-turn
output primitive. Written proofs cover partial coherent access to
the constant mode and the exact capacity with at most three
coordinate directions. The model assumes access to coefficient
amplitudes and an implemented loop.
[Proof and examples](proofs/physics-primitive-readout.md) ·
[Independent review](proofs/referee-report-cover-memory-edge.md)

### 4.5. Collective memory with local faults

In ordered point registers, allow $s$ flagged erasures and $t$
unflagged faults interleaved with an unknown common disk word. Put
$e=s+2t$. With freely selected distinct orbits a code achieves
$2^{-4m-e}m^{m-2e}$ logical dimensions when $2e<m$. If the word
family has the stated finite interpolation property, an upper bound
is $m^{m-2e}$, and the optimum is one when $2e\ge m$. The converse
projects onto an exact site sector before applying a two-cut rank
bound. On one orbit, uniform superpositions of site labels on
equal-sized blocks give 15 dimensions in six registers after one
flagged loss, for arbitrary common monomial motion. On an infinite
orbit the block construction gives at least
$(m-2e)_+(\log_2m-\log_2\log_2m)-O(m)$ logical bits for the same
fault budget. With $1\le b\le m$ available infinite orbits, put
$L=1+\log_2(m/b)$. The optimal dimension satisfies
$\log_2K=(m-2e)_+\log_2(m/L)+O(m)$, uniformly in the budgets and
$b$, under joint finite matching for the converse. The lower bound
allows arbitrary common monomial motion preserving the orbit of each
site. The two-cut proof selects a branch where all chosen site labels
occur in the surviving slots. Lean checks the finite weighted matrix
bound. The rate and its application to disk words have written proofs
under the stated matching hypothesis.
[Collective memory](proofs/physics-collective-memory.md) ·
[Memory and registration review](proofs/referee-report-memory-registration.md) ·
[Orbit budget](proofs/physics-weighted-orbit.md) ·
[Weighted cut review](proofs/referee-report-weighted-orbit.md)

### 4.6. When a small recovery error helps

Take $m$ point registers, $b$ available infinite orbits and up to $e$
**flagged** erasures. Require error at most $\epsilon\le\epsilon_0<1/2$
for every common word and loss set. Use either infidelity on a maximally
entangled input or half the diamond norm of the difference between
the recovered channel and the identity. The latter tests arbitrary
inputs with a reference. The converse requires joint
finite matching across orbits with a common phase in fixed site gauges.
For disk words this is a separate hypothesis. The codes allow arbitrary
collective monomial motion preserving each orbit.

Using natural logarithms, put $\ell=1+\log(m/b)$ and
$Q=\int_0^\ell (1+et/m)^{-1}\,dt$. Set
$Q_*=\min(\ell,Q+\ell\log(1/\epsilon)/e)$ for positive error and
loss, and $Q_*=\ell$ otherwise. The written result for either test is
$$
 \log K=(m-2e)_+\log(m/Q_*)+O_{\epsilon_0}(m).
$$
For one orbit at fixed loss fraction strictly between zero and half,
a fixed positive tolerance changes the subtraction inside the rate
from $\log\log m$ to $\log\log\log m$, up to bounded terms.
At or above half loss, $K\le(1-2\epsilon)^{-1}$ even without matching.
Lean checks the two projected vectors' overlap, weighted slices and
sign moments. Extending the exact doubling rule for unknown faults
to approximate correction remains open.
[Approximate memory](proofs/physics-approximate-orbit.md) ·
[Independent review](proofs/referee-report-triples-memory.md)

### 4.7. One extra survivor with finite spin phases

Fix a positive integer $c$ and write $m=2e+c$. A written proof
gives codes of dimension $K=o((m/\log m)^c)$ with vanishing
half diamond error after at most $e$ flagged slot erasures and
one unknown common word. One encoder works for every cut.
Occupation counts congruent to one modulo the common spin
phase order give all code columns the same scalar phase.
Joint finite matching gives $(1-2\epsilon)K\le m^c$ at error
$\epsilon<1/2$, so the exponent is sharp at fixed positive
tolerance. For unrestricted phases a fixed-type construction
gives $K=o(m^{c/2})$. Its optimal exponent remains open.
[Argument and finite controls](proofs/physics-surplus-memory.md) ·
[Lean](../TDCSG/Physics/SurplusMemory.lean) ·
[Independent review](proofs/referee-report-surplus-golden.md)

### 4.8. Can one encoder satisfy two erasure tests?

Encode a three-dimensional state into three qubits. Erase the first
or the second qubit and retain the third in either case. Each test asks
for its erased qubit to have a specified state independent of the
three-dimensional reference. Measure the deviation in unhalved trace
norm. With a prescribed basis state, either test alone admits a perfect
encoder. For one common encoder the errors sum to at least $2/3$.
Even allowing arbitrary target states, the [purity bound](proofs/physics-qutrit-gap.md)
gives
$$
e_A+e_B\ \ge\ \frac{\sqrt{401}-3}{21}\ >\ 0.81 .
$$
Purity is the trace of the square of a density matrix. A small error
for one lost qubit forces that qubit's actual state to have high
purity. Reading the same encoder across the other cut then bounds
how small its error can be.

If one error vanishes, the [exact minimum](../TDCSG/Physics/QutritPerfect.lean)
for the other is $(1+\sqrt5)/3$. To see where it comes from, remove the
perfectly decoupled qubit, which must be in a pure state. In the
remaining four dimensions the image of the encoder has one missing
direction. Let $s,t$ be its two Schmidt coefficients, the nonnegative
coefficients in a suitable product basis, with $s^2+t^2=1$. For this
encoder the [best possible error](proofs/physics-qutrit-gap.md#if-one-cut-is-perfect)
is $(1+\sqrt{5+8st})/3$, and just one target achieves it. A product
direction gives the overall minimum. A maximally entangled one raises
the minimum to $4/3$. The unrestricted minimum of the sum remains open.

For a $K$-dimensional input and a common surviving register of dimension
$c$, [a purification estimate](proofs/physics-joint-tail.md) gives a
lower bound $4-2\sqrt{2+2c/K}$ on this sum. A
[second estimate](../TDCSG/Physics/JointTailClip.lean) uses the
positive and negative parts of each error matrix to give
$3-\sqrt{1+8c/K}$. Both stay positive for $c<K$, regardless of
the erased dimensions. The spectral tests retain
additional information about the targets. These bounds concern the
erased state and reference. A worst-case guarantee for all decoded
inputs would require a further argument.

[Two cuts in Lean](../TDCSG/Physics/JointTail.lean) ·
[Common purification](../TDCSG/Physics/JointTailPurify.lean) ·
[Finite examples](../scripts/physics/JointTail.lean)

## 5. Which boundary registers recover a subspace?

In [holographic toy codes](https://arxiv.org/abs/1503.06237) degrees
of freedom in a bulk are encoded on a boundary.
[Steinberg, Feld and Jahn](https://link.springer.com/article/10.1038/s41467-023-42743-z)
exhibit dependence of reconstruction on the bulk state in hyperinvariant
networks. We isolate one finite question. Can the same bank of readings
have different sufficient regions for different promised logical spaces?

For a transported disk test $t=(g,c)$ write
$b_t(x)=[|gx-c|\le r]$. The continuous spin lift (§6) implements
$(-1)^{b_t(x)}I$ by a full turn at $gx$ and inverse transport.
Reading a sign needs a phase reference. A coherent control on one arm
of an interferometer followed by a Hadamard would record this bit.
The formal readout starts with orthogonal bit labels. For $r>1$ two
untransported probes give
$$
|-r\rangle\mapsto|10\rangle,\qquad
|0\rangle\mapsto|11\rangle,\qquad
|r\rangle\mapsto|01\rangle .
$$
On the first two inputs the right detector recovers arbitrary
superpositions. On the last two the left one suffices after a basis
swap. Neither detector suffices on the whole span. On the endpoint
pair either detector distinguishes the two classical inputs, yet
losing either destroys their relative phase.

The [general criterion in Lean](proofs/physics-holography.md) for
$|x\rangle\mapsto|B(x)\rangle|A(x)\rangle$ is injectivity of the
retained label $A$ for diagonal observables, with **constancy of the
lost label** $B$ additionally necessary and sufficient for full recovery.
Indeed erasure multiplies a cross term by
$\mathbf1_{B(x)=B(y)}$. This is the one-sample case of §4.
The promise is a linear subspace known to the decoder. No measurement
of an unknown logical state chooses the decoder.

For $m$ distinct critical infinite-orbit seeds, at most $m^2$ probes
separate the sample. With a reference copy of the input, the rank of
$\sum_x |A(x)\rangle|x,B(x)\rangle$ across that cut is $|A(X)|$.
Different rows have disjoint supports. For $m>1$, copying a separating
label into the lost bank preserves full rank but prevents quantum recovery.
For two distinct records without a reference, placing the registers
in the plane gives integrated value equal to half the hull perimeter
of the positions where they differ. For the endpoints above this is
2 at the disk centers and zero for co-located detectors, with identical
recoverability. These examples separate rank, placement and recovery.
They give no hyperbolic geometry, boundary correlation law or gravitational
dual. The continuum version of exact identification still faces the
algebraicity obstruction in §2.

### 5.1. Complementary reconstruction of observables

For jointly injective finite readouts, identify the logical basis with the
occupied pairs of labels. Strong reconstruction means that a local operator
and its adjoint each act within the code and realize the corresponding
logical matrix. On the first bank, one full matrix acts for each class of
used labels with identical neighbour sets. The same matrix acts at every
common neighbour. Its logical commutant has one independent matrix on the
common neighbours of each class. The two banks give mutual commutants
exactly when any three occupied corners force the fourth. Their common
observables are the diagonal functions constant on connected components
of the support.
[Rectangle proof](proofs/physics-rectangle.md#the-algebras-and-their-commutants) ·
[Independent review](proofs/referee-report-rectangle-doublet.md)

The three detector inputs above have a missing corner. The left detector
matrix unit $|0\rangle\langle1|$ compresses to a logical matrix unit from
the middle input to the right input. Before compression it also sends the
left input to the missing pair $(0,0)$. This gives a strict separation
between matching code expectations and strong reconstruction. The two
adjacent pairs and the endpoint pair each satisfy the rectangle criterion.
[Detector tests](proofs/physics-rectangle.md#detectors-cuts-and-compression)

Shared-index and earlier-core Taylor records have a complete rectangle
for each assignment of the indices split by the cut. The assignments
label the common center. The ordinary entropy calculation for the
uniform record gives weights proportional to rectangle areas. Equal
areas are an extra condition for flat nonzero Schmidt weights.
[Shared and Taylor cuts](proofs/physics-rectangle.md#shared-indices-and-taylor-records) ·
[Entropy calculation](proofs/physics-rectangle.md#entropy-of-the-record-cut)

### 5.2. What if the detectors overlap?

Let each bank have a finite, linearly independent family of vectors
in a finite-dimensional complex Hilbert space. The code is the span
of $u_a\otimes v_b$ on occupied pairs $(a,b)$. The products form a
basis. Preparing these particular vectors isometrically from orthonormal
inputs would also require the products to be orthonormal. In their
coordinates, with Gram matrix $G$, a physical operator and its adjoint
restrict to matrices $O,P$ satisfying $GP=O^*G$.

**Theorem.** The two local algebras are mutual commutants exactly
when the support satisfies the rectangle criterion of §5.1 and distinct
rectangles have orthogonal local spans on **each** bank. Within a
rectangle independence suffices.

Indeed the diagonal test of a first label commutes with every right
action. Its left realization must commute with each orthogonal
projection onto the span of the first labels in a column, since the
operator and its adjoint preserve that span. If the label is absent
from a column the test kills that column, so the tested vector must
be orthogonal to it. On both sides these conditions reduce the algebras
to those of §5.1. [Proof and tests](proofs/physics-oblique.md) ·
[Independent review](proofs/referee-report-atlas-oblique.md)

The three disk inputs still fail for every independent choice of
readouts. Even on just the two endpoints, let the right vectors be
orthonormal and the left vectors be unit vectors $p,q$. The products
are orthogonal, yet any nonzero left overlap breaks complementary
recovery. A [written bound](proofs/physics-oblique.md#a-sharp-two-edge-error-bound-written-proof)
gives the exact cost for one endpoint projector. The least possible
maximum of the operator and adjoint errors, in operator norm on the
code including leakage, is $|\langle p,q\rangle|/2$ for a left realization.

If instead the erased states overlap and the visible labels are
orthogonal across letters and sectors, the overlaps enter recovery
through a cross block for each pair of letters. For two sectors and
two letters, Lean gives the sharp operator optimum using a rotation
of the correct-output columns. In a three-letter example the rotations
along two routes disagree and force a uniform gap below the sum of
pairwise optima.
[Recovery with overlapping erased records](proofs/physics-record-holonomy.md) ·
[Independent review](proofs/referee-report-jet-record.md)

For the worst-input criterion, let $g$ be the largest minimum squared
fidelity between a common state and the erased letter states. One
decoder attains worst-input squared entanglement fidelity $g$ and half
diamond error $1-g$. A readable flag for an exact recovery branch is
governed by the largest trace of a positive operator dominated by every
erased letter state. Three trine records have optimal fidelity $1/2$
on the two-use repetition code and $1/4$ on the whole nine-letter
alphabet. The record-center amplitude criterion and phase examples
are in Lean. The channel statements have written proofs.
[Worst-input recovery](proofs/physics-record-radius.md) ·
[Independent review](proofs/referee-report-record-escape.md)

With a finite decoder ancilla, the success rank and the sum of the
residual ranks give the exact cost of a readable flag with prescribed
success marginal. The full visible input must also fit, including
unused directions. Retaining the logical label on failure imposes
a rank bound on each record block. In the commuting spike example
with $d$ letters, the optimum jumps from
$d/((d-1)/c+1/t)$ to $dc$ when the ancilla grows from $d$ to $d+1$.
The success channel preserves the full logical state with any
untouched reference, scaled by the success probability.
[Heralded recovery with finite ancilla](proofs/physics-flag-budget.md) ·
[Independent review](proofs/referee-report-pairs-flags.md)

### 5.3. One positive measurement for all sectors

Take $m=k+1\ge3$ matched products $u_i\otimes e_i$ with orthonormal
right labels and unit left vectors of common real overlap $r$ at
distinct labels. Lean gives the least squared operator error of one
positive measurement on the left whose effects sum to identity. Each
effect approximates its sector projector on every superposition,
with leakage included. For $-1/k<r\le0$ the error is $(kr/m)^2$.
For $0<r<1$ the optimum is given by the positive root of a quadratic.
The explicit simplex family also covers the two singular overlaps.
At $m=3$ and $r=17/20$ the optimum is $13/45$. Three symmetric
operators summing to identity achieve $41/144$ when positivity is
dropped. [Proof and formulas](proofs/physics-simplex-detector.md) ·
[Independent review](proofs/referee-report-simplex-detector.md)

### 5.4. Testing the selector and its adjoint

On the same matched code, require both each selector and its ambient
adjoint to pass the action test. Averaging the two maps gives symmetric
selectors with the same error bound. Throughout $-1/k\le r\le1$, the
least squared error is
$$
\frac{1}{(k+1)^2}
\left(\frac{k^2r}{\sqrt{k+k(k-1)r}+(k-1)\sqrt{k(1-r)/(k+1)}}\right)^2.
$$
At three labels and $r=17/20$ this is
$289(19-\sqrt{37})/14580$, below the $41/144$ trial error and the
positive optimum $13/45$. Positivity raises the optimum at every
interior nonzero overlap. With only the forward test, dual vectors
give zero error throughout the interior.
[Proof and examples](proofs/physics-simplex-adjoint.md) ·
[Independent review](proofs/referee-report-branch-detector.md)

### 5.5. Triangle phase from a simultaneous selector

Three labels with equal absolute overlaps have a triangle product
invariant under individual rephasing. The optimum of the two action
tests determines the cosine of its phase for magnitudes up to
one half. Two disjoint ranges above one half have a fold in the
phase dependence. Lean checks the Fourier columns, the reduced
optimization and strict ordering through one half. The global fold
classification and the full comparison with positive effects have
written proofs.
[Cyclic selectors](proofs/physics-cyclic-selector.md) ·
[Independent review](proofs/referee-report-resolvent-selector.md)

### 5.6. A controlled loop from two positive measurements

Let $B=\prod_j\langle x_j,x_{j+1}\rangle$ for a cycle of unit
vectors. A controlled cyclic permutation of the tensor factors,
with relative phase $\alpha$, measures the quadrature
$x=\Re(\alpha B)$ through interference. Split the preparation
equally between this experiment and a reference. With three
matched letters and the specified tags, Lean proves that the
least squared selector error on the whole coherent code is
$(3+x)^2/144$, including at the singular endpoint $x=1$.
At phases $1,-i$, errors of at most $\varepsilon_0,\varepsilon_1$
in the two optima give absolute complex error at most
$36\sqrt{\varepsilon_0^2+\varepsilon_1^2}$. This assumes
access to those optima. The number of samples needed to certify
them experimentally remains open. A written reconstruction of
the Gram matrix uses pair magnitudes and cycles through a
spanning forest. Noise stability there requires a lower bound
on nonzero magnitudes.
[Controlled loops](proofs/physics-loop-selector.md) ·
[Independent review](proofs/referee-report-finite-loop.md)

For two specified lifted disk words, use the first moving-frame line
on the counting-measure site register. With a common endpoint the
overlap is the spin phase of the word that follows the second path and
reverses the first. One exact calibrated setting determines a closed
word's phase at known order. Two balanced settings give the uniform
bound above. These readings require coherent control of the specified
lifts and access to the optimum values.
[Literal-word selectors](proofs/walls-spin-selector.md) ·
[Independent review](proofs/referee-report-gate-spin.md)

### 5.7. A joint decoder for the square motion

If the decoder reads the permutation on six sites, three parallel
slots suffice. Reading all 61440 actions up to common phase first
becomes possible at nine slots. The same decoder can also recover
a quantum message of dimension 52. The key test averages over
planar lifts with their permutation signs and divides by the phase
on a reference string. This removes the contribution of strings
using fewer than three sites. The exact dimension formula in §4
also applies when the output omits a subgroup of phases. Every
physical slot still reaches the decoder.
[Joint readout](proofs/physics-action-readout.md) ·
[Square census](proofs/physics-square-census.md) ·
[Independent review](proofs/referee-report-census-correlation.md)

### 5.8. Coherent grouping after a known erasure

Encode each letter as a superposition over a disjoint set of finite
occupation rows. At a known erased set, suppose the surviving strings
still identify the rows. For each letter and lost string, group the
retained slice coherently into one vector. The resulting logical
matrix entry is multiplied by the inner product of the square roots
of the two erased histograms. The grouping maximizes the reference
fidelity for every probability vector on the logical letters. A
separate rank bound applies to arbitrary mixed encoders with range in
the finite source. Erased strings occurring in only one source row
give a converse weighted by their probability.

At two possible loss locations in a three-bit example, each location
allows exact recovery from its surviving bits. Packing the survivors
in order and discarding the location makes the two logical basis
states identical at the output. An address carried by the surviving
sites supplies the location in that hardware model. Spatial rate
claims require separate estimates on the occupation source and the
retained injection.
[Erasure channel and decoder](proofs/physics-zoom-decoder.md) ·
[Independent review](proofs/referee-report-rational-zoom.md)

### 5.9. Identifying a hidden loss disk from the survivors

In the fivefold [occupation experiment](proofs/physics-collective-memory.md#a-fivefold-photograph-and-known-spatial-loss),
let a fair independent choice select one of two reflected disks.
Each deletes 17 bits. Pack the survivors in lexicographic order.
On the crops of 45 and 47 rows the packed strings identify the
route and row jointly. A reversible lookup supplies the route flag
without measuring the input row. Hidden and flagged loss both
allow exact logical dimension three.

Keeping the route coherent permits interference between routes
whose erased strings agree. The exact dimension stays three in
lexicographic order and rises to six if the erased bits of the
negative route are reversed. This is optimal over relative unitaries
on the erased register. The proof reduces the unitary to a matching
and bounds the rank of each combined effect. A registered phase
copy held coherently by the receiver preserves the optima. Its
classical announcement identifies the row and leaves dimension one.

Lean proves the channel entries and the rank bound. Exact crop
calculations supply the finite hypotheses. The optimality argument
for arbitrary alignments and the error estimates are written.
[Proof and transfer test](proofs/physics-hidden-location.md) ·
[Plate 19](figures/physics/README.md#19-two-reflected-loss-disks) ·
[Independent review](proofs/referee-report-jet-location-duration.md)

### 5.10. Exact memory on the frozen transfer apparatus

An independent route choice selects one of two reflected losses, each
of which deletes 22 of the 1,391 ports. A graph joins the two tagged
erased words of each distinct physical input. The first deleted vertex
incident to a nonzero encoder row bounds the logical dimension by its
remaining incident row count.
In the seven tested crops a largest common erased cell attains the
bound. The disjoint packed route images allow the receiver to recover
the classical route flag, even when packed words collide within a route.

A marker copied to both receiver and environment changes the input
labels in the two late crops. At signed depth 168 and radius 24 the
bare optimum is 509, and announcing either or both marker strings gives
172. The rank and channel arguments are in Lean. Exact enumeration
supplies the finite hypotheses.
[Proof and crop data](proofs/physics-loss-circulation.md) ·
[Plate 21](figures/physics/README.md#21-exact-memory-after-two-reflected-losses) ·
[Independent review](proofs/referee-report-thermal-loss.md)

### 5.11. Can the order of the surviving ports change capacity?

At depth 93 and chart radius 13, the same apparatus gives 1,069
distinct input words. With both routes present and the route hidden,
the original packing transmits a ten-dimensional state exactly.
Reverse the order of the surviving ports on just one route and
the maximum dimension falls to nine. The erased ports have stayed
the same. If the receiver knew which route was used, it could undo
that route's permutation.

Here is the obstruction at dimension ten. Deleting rows in small
erased classes leaves 27 rows. Two of them exchange receiver labels
under reversal. Divide out the nonzero route amplitudes on the
two branches for erased label 1. Their unweighted sum loses
the antisymmetric direction and their difference loses the
symmetric direction. Each map so formed has rank at most nine.
Exact correction would force both to vanish on the code, leaving
only nine rows available.

The [rank proof](../TDCSG/Physics/PairedLoss.lean) and the
[decoder on reflected pairs](../TDCSG/Physics/PairedLossRecovery.lean)
are general. The [27-row model](../TDCSG/Physics/PairedLossExamples.lean)
has sharp dimension nine in Lean. The [application to the full crop](proofs/physics-paired-loss.md)
also uses
[finite checks](proofs/walls-marker-annuli.md#earlier-crop-with-original-and-reversed-packing)
and the [reflection replay](../scripts/physics/PairedLoss.lean).


### 5.12. How few outputs need to change?

Keep the four reflected pairs and the fixed row in the $00$ cell.
In the $11$ cell, either keep its two rows fixed or exchange their
receiver labels on the hidden minus route. These two positions alone
determine whether the maximum logical dimension is ten or nine.

Both codes use eight columns supported on off-diagonal pairs.
When each $11$ row is fixed, pair it with its own reflected $00$ pair.
Give the single row amplitude $1/\sqrt{2}$ and each row in the pair
amplitude $1/2$. This gives two more columns. With the exchange,
the two $11$ rows instead serve a single column. The
[sharp comparison](proofs/physics-single-swap.md) in Lean allows
any normalized pair of nonzero route amplitudes on the 27 rows.
The [full replay](../scripts/physics/SingleSwap.lean) checks exactly two
changed minus outputs out of 1,069 and both pruning certificates.
The estimates on approximate recovery in the guide are written
arguments.

### 5.13. When do orbit counts give the exact dimension?

Consider a nonempty finite input with two routes, a binary erased
label and one decoder. Use normalized nonzero route amplitudes.
Suppose an involution exchanges the erased labels and aligns the
receiver outputs, and on one route the surviving labels alone
identify each row. Group rows by their two erased labels. The
$01$ and $10$ cells each have $m$ rows. Let $s_0,s_1$ count orbits
in the $00$ and $11$ cells. The [largest exact dimension](../TDCSG/Physics/OrbitAttainment.lean)
is
$$
\max\{s_0,s_1,m+\min(s_0,s_1)\}.
$$
The first two choices use a single diagonal. The third takes one
column per off-diagonal pair and matches as many orbits as possible
between the two diagonals.

The converse still holds when only the pair of erased and surviving
labels identifies each row. The count can then overestimate capacity.
On two bits, erase one or the other and keep its partner. Each
route splits the row injectively. The count is two, yet a single
qubit cannot be recovered exactly. The [four-row obstruction](../TDCSG/Physics/OrbitAttainmentSplit.lean)
holds even if the decoder need only satisfy the recovery equations.

A [pure state marking the route](proofs/physics-orbit-attainment.md#pure-route-flags)
gives a sharp distinction. If the two normalized states have nonzero
overlap, the same maximum holds. The overlap multiplies a matrix of
inner products in each recovery equation. Any nonzero factor can be
cancelled, however small. For orthogonal markers that equation drops
out. Lean checks a two-row example where the maximum increases from
one to two. On the reflected 27 rows the maximum increases from
nine to ten with [two basis states](../scripts/reviews/OrbitFlagsReview.lean).
The receiver can undo the swap on just one route. For general
orthogonal markers a [written argument](proofs/physics-orbit-attainment.md#orthogonal-endpoint-written-proof)
counts individual diagonal rows in place of orbits.

The exact capacity drops as soon as the markers overlap. How much
error must we accept to keep ten logical dimensions? Let $h$ be the
absolute overlap and $p_*$ the smaller route probability. On the
reflected 27 rows the [optimal entanglement infidelity](proofs/physics-marker-rate.md)
on the maximally mixed logical input satisfies
$$
\frac{p_*h^2}{14400}\le \inf\delta \le \frac9{50}p_*h^2.
$$
This allows any isometric encoder and any complete joint decoder
with finitely many branches. The upper bound uses a measurement of
the marker followed by a conditional correction. With this particular
encoder a wrong guess swaps the last two logical labels on just one
of two equally weighted sectors. The trace on that sector drops from
ten to eight. A guess error $q$ therefore costs $9q/50$.

Can we do better with the same measurement and correction? Yes. Take
the difference of the two logical modes affected by the swap. Split
its amplitude across the sectors in the ratio $1:(1-2q)$ and leave
the other modes alone. The [optimal split for this mode](proofs/physics-marker-tilt.md)
gives entanglement infidelity
$$
L(q)=\frac9{50}\left(1-\sqrt{\frac{1+(1-2q)^2}{2}}\right).
$$
This beats $9q/50$ for every positive $q$. Testing for the more
probable marker gives $q=p_*h^2$. For $0<q<1$ we can do strictly
better again by changing the sector amplitudes of the sum of the two
modes. For equally likely routes and marker inner product $3i/5$, a
[tilted measurement](../scripts/physics/MarkerRate.lean) cuts the original
error from $81/2500$ to $9/500$. At that same measurement the
[two adjustments](../scripts/physics/MarkerTilt.lean) bring it below
$9(1-\sqrt{41/50})/50$. The best leading coefficient as $h$ tends
to zero remains open. For $q=p_*h^2>0$ the
[combined bound](../scripts/continuation/Resolution.lean) gives
$q/14400\le\inf\delta<L(q)$. An [independent check](proofs/referee-report-modes.md)
constructs an achievable error in this interval, including a test
with unequal route probabilities and imaginary marker overlap.

**How much does an unrestricted decoder buy?** Hold the original
encoder fixed. Write $p_0,p_1$ for the two route probabilities and
$$
q_{\rm opt}=\frac{1-\sqrt{1-4p_0p_1h^2}}2.
$$
A measurement of the marker alone achieves this probability of guessing
the wrong route. Even a decoder acting jointly on the received row
and marker [cannot beat](proofs/physics-marker-optimum.md)
$9q_{\rm opt}/50$ in entanglement infidelity. In the example with equal
priors and overlap $3/5$ the $9/500$ above is therefore exact.

Let the encoder change too. Varying the antisymmetric mode alone gives
the [exact minimum](../TDCSG/Physics/MarkerOptimum.lean) $L(q_{\rm opt})$
over that family and all complete finite joint decoders. Allowing
both modes improves it strictly whenever both routes occur and the
overlap is positive. For each fixed pair of real amplitude pairs the
best decoder can compensate the signs, so the four absolute values
suffice for the [score](../scripts/physics/MarkerOptimum.lean).

The [optimal two-mode code](proofs/physics-mode-control.md) is
determined up to the signs of these four amplitudes. Set
$K=8/\sqrt2$ and $t=1-2q_{\rm opt}$. Normalize each of the vectors
on the right to obtain the next pair in turn,
$$
(u,v)\ \leftarrow\ (K+b,t(K+c)),\qquad
(b,c)\ \leftarrow\ (K+u,K+tv).
$$
Starting from any real unit pair $(b,c)$, one full update reduces
the distance to the maximizing pair by a factor of at most
$(K-1)^{-2}$. The [finite-step certificate](../TDCSG/Physics/ModeControlIteration.lean)
therefore controls the precision before taking a limit. With
equal priors and marker overlap $3/5$ in absolute value, the
[certified minimum](../scripts/physics/ModeControl.lean) is between
$0.016958223116560597$ and $0.016958223116560598$.

Write $e$ for this loss at general priors and $s=p_0p_1h^2$.
[Two uniform estimates](../TDCSG/Physics/ModeControl.lean) separate
the size of the gain from the leading cost,
$$
\frac{q_{\rm opt}^2}{1000}\le L(q_{\rm opt})-e
\le\frac{23q_{\rm opt}^2}{100},\qquad
\left|e-\frac{9s}{50}\right|\le\frac{s^2}{5}.
$$
Optimizing the second mode improves the error at positive
$q_{\rm opt}$ while preserving the leading quadratic dependence
on the marker overlap. An unused reflection-fixed row gives a
way to test whether varying an earlier column can improve this
minimum. The sharp error over all isometric encoders is open.

### 5.14. What can a single occupation bit reveal?

A fivefold chart at radius $r$ and physical offset $x$ reads the
internal site $I(a)$ by testing $2P(a)-x\in K_r$ for a weight-zero
label $a$. Here $K_r$ is the closed set of seeds with infinite
orbits. A [theorem on sums of charts](walls.md#recovering-an-orbit-from-the-surviving-bits)
distinguishes all absolutely summable mixtures on distinct patterns.
What changes when $x$ is distributed over area?

Choose any $n\ge1$ distinct radii above the first fivefold radius.
Use one copy of $L^2(\mathbb C)$ per radius. In sector $i$, the
projection $P_z$ multiplies a function of $x$ by
$\mathbf1_{K_{r_i}}(z-x)$. The [diffuse code](proofs/physics-diffuse-window.md)
has an isometric encoder $V$ of $n$ logical dimensions with
$$
V^*P_zV=p(z)I
$$
for **every** $z$, using one fixed encoding. This includes every
single occupation test. A measurement of the sector alone also
has scalar compression. Both claims include superpositions.

When the squared amplitudes of different basis letters have disjoint
compact essential supports within each sector, $n$ is the largest
possible dimension. In fact equality of the single-site probabilities
on the basis already gives this bound. An extreme point of the
common occupation support needs one contributing sector for each
letter, and separation prevents sharing. If the supports overlap,
even two orthogonal states in one sector can have equal densities.
Their superpositions may still be distinguishable. See the
[capacity proof and controls](proofs/physics-sector-bound.md).

Two sectors illustrate the limit of each privacy statement. Pick
the [swapped windows](../TDCSG/Physics/DiffuseWindowPair.lean)
at radii $r<s$, and write $A_u$ for the area of $K_u$. The origin
is occupied with probability $A_r/(A_r+A_s)$ for every logical
state. For logical basis states, once the origin is occupied, the
sector identifies the input letter exactly. The [joint test](../scripts/physics/DiffuseWindow.lean)
therefore distinguishes states that neither separate reading can
distinguish.

Can two sites do this without access to the sector? At radii four
and five take internal sites zero and five. Their physical inputs
are zero and ten. On basis letter zero, requiring both hits leaves
one possible offset, which has area zero. On basis letter one,
the offsets include a disk of radius $1/2$. Thus a double hit
identifies letter one with no false positives and occurs with
probability at least $1/328$ on that letter. Either letter can miss.
The [paired diagram](figures/physics/window-joint.svg) shows the
same offset in both rows. The [two-site theorem](proofs/physics-two-sites.md)
gives a pair whose double hit identifies letter one for every
$R<r<s$, where $R$ is the first fivefold radius. With the first site
fixed at zero, the second can be arbitrarily far away in the internal
plane.

**What if the encoder is arbitrary?** In the same direct sum at
distinct radii, every isometrically encoded qubit has a fixed
orthogonal pair $v,w$ with the following property. For any
$\varepsilon>0$ there are two sites where the joint hit probabilities
satisfy $J_w<\varepsilon J_v$. With equal priors the confidence that
the input was $v$ given a hit exceeds $1/(1+\varepsilon)$. The sites
can be as far apart internally as desired and can avoid an erased set
with arbitrarily large holes. The [proof](proofs/physics-lens-projector.md)
shrinks the overlap of two translated windows in the largest occupied
sector while excluding the smaller ones. For two different families
of integrable densities, vary the chord to isolate the largest
sector where they differ. Then vary the midpoint to detect the
difference. This identifies every sector density up to null sets.

The basis and the hit rate matter. At two fixed radii, a code can
correct every single-site bit and make every joint hit arbitrarily
unlikely, uniformly over inputs and pairs. A different basis can even
give identical joint probabilities at every pair.
[Confidence controls](../scripts/physics/LensProjector.lean)

The [quantum decoder](proofs/physics-site-decoder.md) restores the
logical state after the environment copies one site bit, with the
receiver retaining the area register. The decoder can depend on the
site. A separate decoder corrects the entire sector measurement.
Copying even the conjunction of occupancy at zero and membership in
the first sector defeats recovery. In counting space, every encoded
qubit on distinct translated patterns has a site where deletion is
uncorrectable, even when the receiver gets the full remaining pattern.
For area measure, fix a radius and leave holes of arbitrarily large
radius in the erased set. A [measurable inverse](../scripts/physics/SiteDecoder.lean)
recovers the physical offset from the surviving aligned row. Give
the rows the measure obtained by mapping planar area onto them.
[Pullback](../scripts/reviews/SiteWindowReview.lean) is then a unitary from
the resulting $L^2$ space onto the original sector. In contrast, a
classical observer who reads that whole row can identify a basis
letter exactly. Tracing away independent spatial registers would
require a model specifying those registers and the channel.

### 5.15. Reading a quantum measurement from finitely many sites

Fix an input dimension $d\ge1$ and an outcome count $m\ge1$.
Choose any $md$ distinct radii above the first fivefold threshold.
The [finite readout theorem](proofs/physics-observation-menu.md)
uses the same diffuse code for every measurement of this shape.
For each allowed erasure there is a finite list of surviving sites
and a fixed rule for turning their occupation bits into an outcome.

What changes with the measurement? If the desired positive operators
$M_a$ sum to the identity, first map $v$ to the list of vectors
$(\sqrt{M_a}v)_a$. This preserves inner products. The code encodes
the resulting $md$ coordinates. The sites identify the coordinate
and the rule keeps its first index $a$. The resulting logical effects
are exactly $M_a$, including their off-diagonal matrix entries.
Each individual site and the sector register separately remain
private. The [qubit example](../scripts/physics/ObservationMenu.lean) checks
a pair of noncommuting effects and an imaginary off-diagonal
entry. The input map is part of the encoder. Its dependence on the
measurement matters when comparing experiments on one fixed state.

**Which two measurements can share one encoder?** The exact condition
is [joint measurability](../scripts/reviews/WindowReadoutReview.lean).
There must be positive operators $J_{ab}$ summing to the identity
whose row sums give the first measurement and column sums the second.
Indeed, an observer can read both site lists together, so the two
decoders give just such a table. Conversely, fix the code with
$d\,m_1m_2$ distinct eligible radii for two outcome counts $m_1,m_2$.
Encode the joint measurement once. Reading either coordinate gives
the required effects, still with privacy at each site and for the
sector alone. The input isometry can depend on the pair and works
for every erased set with arbitrarily large holes. The site lists
may depend on the erasure. The theorem leaves the minimum number
of radii open.

## 6. Lifted returns, fermions and the transition

### 6.1. A sign retained by the suspension

Set $F(z)=\left(\begin{smallmatrix}1&z\\0&1\end{smallmatrix}\right)$,
$D(u)=\operatorname{diag}(u,\bar u)$ and $s=e^{-\pi i/n}$. For the
lift chosen continuously from the identity an active forward gate at
$c$ is $F(c)D(s)F(-c)$. Its square phase gives the planar rotation.
An inverse uses $s^{-1}$, an inactive gate uses 1. For a valid word
taking $z$ to $y$ with signed turn count $e$, cancellation yields
$$
F(-y)MF(z)=D(s^e).
$$
This is unitary in the moving frame. The shear changes the metric.
The original gate generally fails unitarity in the fixed Euclidean
metric. A full active turn gives $-I$. Inserting it changes the sign
without changing the planar action. A scalar sign on an isolated ray
has no observable effect.

![Planar turns, lifted phase and signs of the three chord branches](figures/physics/05-spin.svg)

For the three fivefold branches the signed counts are $-5,5,0$.
At ten they are all zero. For $k$ returns put $m=\lfloor x+k\tau\rfloor$
where $\tau$ is the corresponding rotation number. The
[transport calculation](proofs/physics-spin.md) gives the matrix
$\chi(m,k)F((k\tau-m)D_0)$ for oriented chord vector $D_0$, with
$$
\chi_5(m,k)=(-1)^{k-m},\qquad \chi_{10}(m,k)=1.
$$
The two six-return paths therefore have identical matrix, including
sign. The [suspension cover](proofs/suspension-torus.md) sends
$(m,k)$ to $(2k-5m,k)$, preserving the fivefold sign because the
exponent changes by an even integer. Its pullback disagrees with the
tenfold sign on $(0,1)$. The comparison concerns closed lattice cycles.
The irrational flow itself never closes. An endpoint gauge can change
an open-path sign, and another generator lift can change the assigned
character. A sign line alone does not construct a spin structure on a
surface with cone points.

### 6.2. An entanglement transition without a closing gap

On the forward word ball $S_m$ reachable in at most $m$ moves split
at $\operatorname{Re}z=-1$, assigning equality to the left. The
[word-ball theorem](orbit-tensors.md) and §3 give for any infinite orbit
$$
S_2(S_m)\ge\lfloor m/(4n)\rfloor .
$$
Every right cycle has access to a noncentral point of the left disk,
or the orbit would be finite. Its left cycle supplies a crossing.
Going to that crossing and back costs at most $2(n-1)$ letters each way.
Successive shells of thickness $4n$ therefore contribute distinct
crossings. Conversely a finite orbit bounds every crossing count.
Whenever the critical radius exists with some infinite-group radius,
the existence of one seed with unbounded entropy starts exactly at
$r_c(n)$, including at seven. The left-disk membership cut always has
zero entropy for the left permutation. A transported test moves both
the window and the permutation by conjugation when expressed in the
new coordinates. Geometry and choice of generator enter together.

**Finite fermionic realization (written).** Give each port a fermion
mode, with creation operators anticommuting at different ports and
$\{a_i,a_j^\dagger\}=\delta_{ij}$. For a directed internal wire
$e$ with outgoing mode $u$ and incoming mode $v$, take
$$
|\Psi\rangle=\prod_e 2^{-1/2}(1+a_u^\dagger a_v^\dagger)|\Omega\rangle .
$$
The vacuum $|\Omega\rangle$ also fixes unused ports. Different factors
commute because they are even and have disjoint modes. The state has
even parity. Across a point cut order the modes by side, using fermionic
exchanges. Move internal pairs together on their own sides. Passing
a complete occupied pair across another mode contributes sign $+1$.
The remaining crossing assignments may acquire signs from reordering
occupied modes, but each labels a distinct occupation vector on each
side. Their $2^c$ Schmidt coefficients all have modulus $2^{-c/2}$.
This proves the same entropy using the fermionic mode cut. It does
not identify all amplitudes in every qubit ordering or guarantee
operational access to all entanglement under local parity restrictions.
Compare [Botero and Reznik](https://arxiv.org/abs/quant-ph/0404176)
and [Szalay et al.](https://arxiv.org/abs/2006.03087).

For a concrete energy test let $H$ sum the penalties
$I-|\psi_e\rangle\langle\psi_e|$ on each pair, where
$|\psi_e\rangle=(|00\rangle+|11\rangle)/\sqrt2$, and number operators
on unused ports. These even terms commute on disjoint supports and have
a unique simultaneous zero state. Their joint eigenvalues sum to
integers. On a nonempty window the full Fock space gap is exactly one
by exciting one factor. The even sector also has such an excitation
whenever there is an internal wire, by using the minus combination.
Thus this family can exhibit the entropy threshold while staying
uniformly gapped. The mode set and pairings change with the window
and radius. A thermodynamic phase transition for one fixed local model
would require further structure. The lift in §6.1 supplies no
anticommutation relations by itself.

### 6.3. How close can spatial spin gates get to a projector?

On the full fivefold area register, allow disk pullbacks and essentially
bounded measurable detector fields, including the moving-frame spin gates.
Take sums, products, adjoints and limits in operator norm. No nonzero
compact operator belongs to this algebra. Lean proves that the optimal
operator norm error for any nonzero finite-rank orthogonal projector is
$1/2$. For contractions fixing the code pointwise the error is one.
This rules out a compact resolvent in the algebra on the full nonzero
space. A change of observation matters here. For Lipschitz signals the
area mean admits a written approximation bound of order $1/L$ from the
fivefold necklace radius onward, where $L$ counts the maximum number of
letters in any transfer.
[Spatial proof](proofs/walls-spin-propagation.md) ·
[Independent review](proofs/referee-report-spin-compression.md)

### 6.4. Six sites return and two phases change

On two adjacent squares, the tuned smooth twists of orders three and
four both move a site by a signed quarter turn or fix it with zero
turn. Their lifted actions on the six sites agree at every prefix
when the signs match. A ten-letter word using both orientations
fixes all six sites and gives phases $i$ and $-i$ at an ordered pair.
Conjugating by another word transports this test to any ordered pair.
These phases separate triple occupancies and give the phase tests
for the five-register obstruction. The ten-letter claim and the
connection to the literal forward action have Lean proofs. The full
group counts and the orientation-dependent shortest lengths also
have exact finite replays.
[Lift and error tests](proofs/smoothing-square-lift.md) ·
[Plate 15](figures/physics/README.md#15-four-smooth-orbits-and-a-two-phase-return) ·
[Independent review](proofs/referee-report-square-lift.md)

### 6.5. A memory on three sites

On the smooth triangle, one positive twist cycles the sites.
The other fixes all three positions but gives the center an
irrational spin angle. Apply one common forward word to $k>0$
distinguishable slots. The largest logical dimension is the largest
number of strings with specified letter counts, dividing that number
by three when all counts agree. One can recover the logical state
and read the cyclic shift at the same time. Lean proves the capacity
via scalar overlap tests. The sharp word budgets have written proofs.
At eight slots, for example, testing pairs of words of at most four
letters decides correction for every word, even though their adjoint
products miss one diagonal direction.
[Triangle memory](proofs/physics-triangle-memory.md) ·
[Independent review](proofs/referee-report-triangle-clock.md)

### 6.6. Spin on a distant random turn

For the [random smooth twists](smoothing.md#random-forward-words),
follow the path from its first hit of a high integer potential level
until the first net polar turn about center zero. Label the slower center
zero when the rates differ and orient the plane so its exterior turns
are positive. Almost surely, for all sufficiently high integer levels,
the path completes the turn in a thin band. The endpoint distance tends
to zero and the accumulated half-angle phase tends to $-1$. The other
center changes the polar angle by a slightly different amount from its
letter angle. The total discrepancy on this stopped turn tends to zero.
This written result concerns ordered positions. The limiting shape of
the cloud alone loses that order.
[Passage and spin](proofs/smoothing-random-extremes.md) ·
[Independent review](proofs/referee-report-random-extremes.md)

### 6.7. Exterior odds and a marked chord

A separate radial logistic sensor and a marked lift give the odds
coordinate $y=x e^{i\theta/2}$ on one strict exterior. A positive
mathematical turn uses the library's inverse-direction letter. At
order $N$ it winds the base $y^{2N}$ once. After $N$ steps the site
returns and the lift changes sheet. At five, four Fermi branches
at indices $1,3,7,9$ synthesize the quadratic-character germ. The
same germ at the original odds comes from the squared chords
of the marked orbit. The normalized two-sheet trace gives the negative
of the chord readout at squared odds. Lean checks transport, synthesis
and trace. A written principal-axis argument rules out a conformal
transition between these odds coordinates for distinct centers.
[Exterior lift and chord observer](proofs/walls-spin-odds.md) ·
[Independent review](proofs/referee-report-thermal-spin-spectrum.md)

### 6.8. How large a clock prepares the signed law?

On a noncentral active clockwise orbit of odd order $N=2M+1\ge3$, choose a
square root of each radial direction. With the first root fixed at
one, exactly one choice puts a minus sign on every edge. This works
even on the closed rim. The sign acts on a centred deviation.
Evolving its nonconstant modes at the shortest angular frequencies
and restoring the uniform law gives the probabilities
$$
 p_j(t)=\frac{1+\epsilon\sum_{k=1}^{N-1}
 e^{-2\pi i jk/N}e^{i\pi(1-2k/N)t}}{N}.
$$
At $0<2M|\epsilon|\le1$ a fixed Hamiltonian, a pure input and a
fixed positive measurement prepare this law for **every real time**
within dimension $d$ exactly when $4M\le d^2$. Requiring the
measurement to transform under a cyclic symmetry commuting with
the Hamiltonian gives the same threshold. Mixed inputs obey the
same lower bound. One outcome at $N+d^2$ consecutive ticks already
forces it. The clock is additional apparatus. A disk step supplies
the integer shift and sign.

[Clock proof and fivefold returns](proofs/physics-spin-clock.md) ·
[Lean theorem](../TDCSG/Physics/SpinClock.lean) ·
[Independent review](proofs/referee-report-prime-clock-spectrum.md)

### 6.9. Choosing the spin signs on a disk orbit

For orders $N,M\ge2$ and any common radius $r>1$, choose a strict
left cycle of $N$ sites. On one such cycle every subset can be
negated by a signed word fixing the whole plane. The signs hold for
every spinor on neighborhoods of the chosen sites. At two, a short
arc of right-disk hits can contain several sites. A conjugated left
step sends just the predecessor of that block out of the left disk.
Comparing the two full-turn tests isolates its sign.

For $1<r<2$ there is a placement with one right-disk hit. Reserve
that site and its image under a right power as two spares. A supplied
permutation of the other $N-1$ sites compiles into disk words that
preserve the transported spinors. Odd permutations exchange the
spares. A left-membership test reads this parity without a phase
reference. The forced parity applies to products of the compiler's
three-cycles. Replacing an inverse by a positive completion can
change the spin sign while preserving the plane action.
[Proof and larger registers](proofs/physics-spin-mask.md) ·
[Lean compiler](../TDCSG/Physics/SpinMaskCompiler.lean) ·
[Independent review](proofs/referee-report-spin-stride-entry.md)

### 6.10. Prescribing the spin action at one site

For mixed orders $m,n\ge3$, any unrestricted signed word connecting
two sites of the closed union at $r\ge25$ has an active realization
with the same unrestricted affine map and the same pair of integer
exponent sums. For open endpoints at $r>25$, the realization admits
strict tests. With exponent sums $(i,j)$ the moving-frame action on
the entire input fibre is diagonal with entries $p,\bar p$, where
$p=\exp(-\pi i/m)^i\exp(-\pi i/n)^j$. A represented phase-one
translation whose image of zero lies in the closed union at 25 has
one strict realization on the whole open ball of radius $r-25$.
[Spelling and lift](proofs/walls-mixed-spelling.md) ·
[Lean](../TDCSG/Walls/MixedSpelling.lean) ·
[Independent review](proofs/referee-report-mixed-spelling.md)

### 6.11. Simultaneous matching and signed laps

For fixed admissible even orders and radius $r\ge128$, every finite
register size occurs in the central ball with one correction class.
One signed word realizes each permutation and preserves every spinor
in its moving frame. The same local matching separates any finite
set of free-group words by their actual plane endpoints. Thus the
fixed planar disk group has no nontrivial law.

On the separate strict contact register, one word gives arbitrary
signs at the cyclic seams. Its uniform powers through one period
give the same plane projection for each sign choice. A density
matrix loses the sign. A coherent reference retains contrast
proportional to the real overlap of the environment records.
[Matching and signed-lap proofs](proofs/physics-spin-wrap.md) ·
[Lean](../TDCSG/Physics/SpinWrap.lean) ·
[Independent review](proofs/referee-report-spin-sensor.md)

### 6.12. How many blocks does finite separation cost?

Fix the common radius and write $P$ for the least common multiple of
the two orders. For $P\ge3$, words of at most $B$ signed blocks give
$O(B^{\varphi(P)-2})$ distinct endpoints at one site as $B$ grows. The
same exponent bounds the number of actions on its whole spin fibre.
Each final plane slope has two lifted phases. On a tuple of $t$ probes
the exponent is $t(\varphi(P)-2)$, even when the word takes different
active branches at different sites.

The two-generator free ball of reduced length at most $k$ has
$2\cdot3^k-1$ elements. At any fixed positive probe count, separating
them requires a block budget per substitution that grows exponentially
with $k$ when $\varphi(P)>2$. At degree two, a fixed number of probes
gives a uniform cap even as the budget grows. Matching spin coordinates
as in §6.11 gives a stronger one-site bound in terms of the target patch
radius. Every fixed substitution has collisions on any fixed finite
tuple of probes. The existence of a free subgroup of the planar group
is a separate question.
[Proof and finite checks](proofs/physics-finite-freedom.md) ·
[Lean](../TDCSG/Physics/FiniteFreedom.lean) ·
[Independent review](proofs/referee-report-finite-freedom.md)

### 6.13. Can a word move the sites and still choose the spin signs?

Consider two complete strict cycles meeting at one site. Each has
order at least two. A commutator of powers of the turns cycles
the joint and one point on each side. Conjugating these moves
gives every three-cycle through the joint. As in the
[abstract cyclic shift puzzle](https://doi.org/10.1587/transinf.2021FCP0010),
this gives every even permutation, and an even order supplies
an odd permutation too.

Fix a word realizing the desired position change. On which input
sites can we negate the entire spin fibre while keeping that motion?
When both orders are even we may choose any even number of sites.
When either order is odd we may choose any subset.
The [relative sign proof](proofs/physics-hinge-position.md) uses
the original disk action. Its construction preserves the plane map
everywhere. Its obstruction requires agreement only on the register.

These choices [exhaust the possible lifts](proofs/physics-hinge-frames.md).
On a register of $n$ sites each attainable permutation has exactly
$2^{n-1}$ lifts if both orders are even, and $2^n$ otherwise. The
squared phase is determined by the endpoints. On either cycle take
the displacement from its centre, normalized to one at the joint.
The two assignments agree there, so their ratios telescope along
every path.

**Can we choose a lift for every permutation so that products agree?**
On a strict hinge the answer is yes. The [word theorem](../TDCSG/Physics/SpinSectionHinge.lean)
chooses one actual disk word for each attainable permutation.
Composing two chosen words and choosing a word for the composite
act identically on every spinor at every registered site. This
requires no bound on the word lengths.

The [cycle criterion](proofs/physics-spin-section.md) also applies
to larger registers. Begin with a complete cycle, attach each new
cycle at just one site of the previous union, and cover all sites
with at least two cycles this way. Each cycle multiplies the moving
sites by a constant phase whose full lap is $-1$. Allow any further
cycles on the same register. A compatible choice exists exactly when
some cycle has odd length or the number of sites is odd. For instance,
three edges along a four-site path admit no such choice. Adding a
triangle restores one.

Suppose instead that the allowed cycles generate *all* permutations
of the register, which has at least two sites. In this case there is
an [exact criterion for arbitrary overlaps](proofs/physics-spin-symmetric.md).
Some even-length cycle must leave a site fixed. In addition, either
a cycle or the register must have odd size. The first requirement
can fail even in the presence of an odd cycle. For instance, the
six-cycle $(012345)$ and the three-cycle $(012)$ generate all
permutations but admit no compatible choice. On five sites the
two four-cycles $(0123),(0124)$ do admit one. These are tests of
the finite phase model. Realizing a prescribed register by literal
disks requires a separate placement argument.

The earlier conclusion about squared phases can fail with two joints.
At radius two take two
quarter-turns $A,B$ with common sites $i,-i$. Then $(AB)^5$ fixes
all six sites. From $-i$ it uses ten active turns. From each other
site it uses six. The [squared phase](../TDCSG/Physics/HingeFramesObstruction.lean)
is $-1$ at every site, so even allowing one sign per site cannot
make this spin action agree with the empty word.

In this example we can transfer the [smooth square calculation](proofs/smoothing-square-lift.md).
Send a smooth site $z$ to $2\overline z-1$. For any choice of smooth
orientations the [full correspondence](../scripts/reviews/FramesCostReview.lean)
identifies the sets of realizable actions on the six sites. A smooth
phase $s$ corresponds to the two diagonal entries $\overline s,s$ in
the sharp affine frames. Restricting to the second entry gives the
same obstruction to encoding a qubit in five registers with two
flagged erasures and a common unknown word on the survivors. This
restriction matters. An encoder using both spin coordinates would
require a separate argument.

A different geometry gives a sharp cost comparison. A quarter-turn
and a half-turn share a six-site register at radius two. The same
word must exchange ticks 2 and 3 at both $-\pi/4$ and $3\pi/4$.
That fixes the permutation of all six sites, including both parking
sites. The [positional minimum](proofs/physics-shared-clock.md) is
ten signed blocks. In suitable coordinates, every lift differs
from the reference lift by a unique even subset of sign changes.
Adding a full turn at selected blocks changes the signs without
altering the permutation. Five independent choices give
[all 32 patterns](proofs/physics-shared-clock-spin.md) at the
same minimum of ten blocks. Counting individual turns changes the
answer. For 24 of these lifts the minimum remains ten. The other
eight require twelve turns.

The [shortest-path certificates](proofs/physics-lift-cost.md)
cover all $120\cdot32$ spin actions. Store the images of three
positions and five of the six signs. The position determines the
remaining images, and parity determines the last sign. Each step can
decrease the tabulated distance by at most one. Every state except
the identity admits a decreasing step. These two checks certify both
the lower bound and the existence of a shortest word.

Across all 3,840 actions, the shortest turn count exceeds the shortest
block count by at most four. Exactly three actions reach that gap.
[Independent search and sharp penalty](proofs/referee-report-frames-cost.md)

Exactly 24 of the 120 permutations admit every lift at their positional
minimum. They include all permutations at distance at least eight
blocks and six at distance seven. For each remaining permutation at
seven, either 16 or 24 lifts cost seven. All others cost eight.
The hardest action by individual turns leaves every position fixed.
It negates the spin at the two parking sites and nowhere else.
This costs **14 turns** or **12 signed blocks**.
[Counts and extremal actions](../TDCSG/Physics/LiftCostCensus.lean)

How can 24 of 32 lifts be available at the minimum? For a fixed
shortest word, editing the powers by full turns gives an affine
space over the field of two elements. Its size is a power of two.
The [inactive pairs](../TDCSG/Physics/LiftCostGraph.lean) give linear
tests for membership. In each of the six cases with precisely 24
shortest lifts, [two families](../TDCSG/Physics/LiftCostOverlap.lean)
of sixteen overlap on eight and cover all shortest lifts. In the
24 cases with full coverage, [one shortest word](../TDCSG/Physics/LiftCostFamilies.lean)
already suffices after such edits.

**When do we need several shortest words?** On two four-cycles
meeting at a single site, number the sites so the left and right
quarter turns are $(0\,1\,2\,3)$ and $(0\,4\,5\,6)$. The
[three-cycle on the right](proofs/physics-lift-span.md)
$(0\,5\,6)$ needs seven signed blocks. Up to inserting complete
turns within blocks there are three shortest routes. Each temporarily
uses one of $1,2,3$. On the remaining two sites the input signs
must match. Every pair of equal signs is possible subject to even
total parity.

One route gives 32 of the 64 permitted patterns. Any two give 48.
All three give 64 because at least two of three binary signs agree.
For instance, negating just $0$ and $1$ forces the route using $1$.
If we pay separately for each forward or backward quarter turn, the
minimum becomes eight turns. Only three patterns survive, and this
last example disappears. The [independent check](proofs/referee-report-spin-words.md)
proves that the remaining 61 patterns all cost more than eight turns.
A finite search finds 22 first attained at ten turns, 32 at twelve and
seven at fourteen. It also checks all 5,040 position permutations.
Among the 32 targets where shortest routes cover every sign pattern
but none does so alone, all 32 require three distinct families.
The two searches use [executable Lean](../scripts/reviews/SpinWordsReview.lean).

The [general test](../TDCSG/Physics/LiftSpanBasic.lean) asks which
binary colourings have even sum on every set of inputs active at
a block. A single word spans all lifts of its positional action
on a one-joint register exactly when only constant colourings pass
for two even orders, or only the zero colouring passes if either
order is odd.

**Ten shortest routes on nine sites.** Take a square and a hexagon
sharing zero, with centres at $-1,1$ and common disk radius $3/2$.
The target exchanges two disjoint pairs on the square and fixes
the other five sites. Its minimum is eleven signed blocks, or
twelve individual turns. All 256 permitted lifts attain the block
minimum. Covering them requires exactly **ten** shortest routes,
counting words that differ only by whole revolutions within their
blocks as one route.

To see why, focus on the five hexagon inputs outside the square.
Every shortest route leaves at least three of these with equal
signs relative to the reference. A word for each choice of three
realizes every even mask respecting that equality. Some three of
the five signs always agree. Conversely, flipping just the other
two signs forces that particular triple. The ten witnesses therefore
exclude even a more economical menu of previously unlisted words.
[Physical register and lower bound](proofs/physics-route-spectrum.md) ·
[Lean minimum](../TDCSG/Physics/RouteSpectrumTen.lean)

For a reflection on the first of two regular polygons of orders
$2m,2m+2$, with even $m\ge2$, the same proof note gives written
lower and upper bounds matching at $\binom{2m+1}{m}$ routes of
$6m-1$ blocks. [Executable tests](../scripts/physics/RouteSpectrum.lean)
verify all the displayed choices for $m=2,4,6$. The
[independent review](proofs/referee-report-route-spectrum.md)
also tests $m=8$. The [nine-site search](../scripts/reviews/RouteReview.lean)
finds 45 normalized shortest spellings. In 20 of them, two distinct
inputs on the right cycle reach the joint after right turns,
excluding the input that started at the joint. The general
construction and matching lower bound still need assembly in Lean.

## 7. Spectral tests for prime clocks and periodic readings

The Hilbert–Pólya question asks for a self-adjoint operator encoding
the nontrivial zeta zeros. Self-adjointness alone says little about
the counting function or the trace. We test a particular return,
a choice of clock and finite arithmetic quotients separately. The
[spectral proofs](proofs/physics-spectral.md) and
[prime calculations](proofs/physics-primes.md) use no zeta-zero data.

### 7.1. The spin return

The sign from §6 gives the weighted pullback
$$
U_N f(x)=(-1)^{N-\lfloor x+N\alpha\rfloor} f(\{x+N\alpha\}).
$$
For periodic $f$, put $G(x)=e^{\pi i x}$ on the half-open interval and
$w=e^{\pi i(\alpha-1)}$. Then
$U_N(Gf)(x)=G(x)w^N f(x+N\alpha)$ even at a wrap. The floor signs
cancel. In periodic coordinates the Fourier basis diagonalizes the
one-step unitary, with eigenvalues
$\lambda_k=w e^{2\pi i k\alpha}$, $k\in\mathbb Z$.
They are countable and dense. Lean gives the full circle as spectrum
and $[-1,1]$ for the self-adjoint part $(U+U^*)/2$.
A finite block of modes $0,\dots,M-1$ has for each fixed $n>0$
$$
\left|\sum_{k=0}^{M-1}\lambda_k^n\right|
\le 2/|1-e^{2\pi i n\alpha}|.
$$
The normalized traces vanish in the limit at each such $n$.
This is neither uniform in $n$ nor a trace of the infinite unitary.

Unwrapping the modes to $2\pi(k+1/2)$ gives only linearly many positive
levels up to height $T$, even with bounded multiplicity. The
[zero count](https://arxiv.org/abs/2107.06506) grows as
$T\log T/(2\pi)$. This external comparison excludes that assignment
as well as a direct use of the bounded self-adjoint part. It leaves
different operators open.

### 7.2. The clock

On the support of a wire cut, $-\log\rho$ has just one energy
$c\log 2$. Its phases all have period $2\pi/\log 2$.
A separate obstruction concerns a trace construction assigning
prime-power **lengths** directly to integer word times. In angular
frequency units the [Guinand–Weil formula, Lemma 4](https://arxiv.org/pdf/1708.04122#page=17)
samples frequencies at $\pm j\log p$. Even $\log 2$ and $\log 3$
cannot both be integer multiples of a single tick. Their ratio would
be rational, equating powers of coprime bases. This test does not
exclude variable return times or a more general
[trace interpretation](https://arxiv.org/abs/math/9811068).

For a finite menu of times, the rational span bounds how many distinct
primes can have a nonzero integer multiple of their logarithm appear as
a period sum. A roof that reads consecutive symbols yields a sharper
bound from closed-walk edge counts. On the logistic four-shift a roof
reading two consecutive labels has 16 transitions and four vertices.
Its cycle space has dimension 13, which bounds the number of primes even
after a common rescaling and a telescoping correction on periodic seeds.
The unit-return and letter clocks of both golden suspensions together
span a single rational line in any common unit.

A positive continuous roof with unbounded lookahead can read the bits
following a marker and realize total $\log n$ for every integer $n\ge2$.
Lean gives periodic time readings on the smoothed disk survivor. The
periodic lifts used to compute the symbolic orbit product come from a
separate written contraction proof. Two primitive symbolic cycles
already contribute time $\log 6$, outside prime-power support.
[Clock proofs and orbit product](proofs/physics-spectral-roof.md) ·
[Independent review](proofs/referee-report-polygons-clocks.md)

### 7.3. What arithmetic occurs without fitting a spectrum?

A translation $2Ex$ in §1 has coefficient $x\in O$. Ask for a nonzero
additive reading $f:O\to\mathbb F_p$ with $f(\zeta x)=a f(x)$.
Normalize by $f(1)=1$, since a zero value there would annihilate the
power basis. The relation on fifth roots forces $\Phi_5(a)=0$,
and every such evaluation works. Distinct evaluations have distinct
kernels. For $p\ne5$ the Frobenius map on primitive roots returns in
$d=\operatorname{ord}_5(p)$ steps. The first two numeric columns below
follow from [Lean](../TDCSG/Physics/PrimeModes.lean). The last uses
[external cyclotomic splitting](proofs/physics-primes.md) for the
Dedekind zeta function of $\mathbb Q(\zeta)$, with $T=p^{-s}$.

| Prime | Readings | $d$ | Local factor |
|---|---:|---:|---|
| $p\equiv1\pmod5$ | 4 | 1 | $(1-T)^{-4}$ |
| $p\equiv4\pmod5$ | 0 | 2 | $(1-T^2)^{-2}$ |
| $p\equiv2,3\pmod5$ | 0 | 4 | $(1-T^4)^{-1}$ |
| $p=5$ | 1 | ramified | $(1-T)^{-1}$ |

These colors have actual physical representatives above $R$. Given
a positive integer $b$ in the desired residue class,
$x_k=b\alpha^{(p-1)k}$ keeps its color by Fermat's theorem since
$\alpha$ is a unit. The translations tend to zero and eventually
have strict words valid on a common positive ball about $-E$.
Thus the color cannot vary continuously with displacement. Choosing
a maximally entangled pair of quotient registers gives entropy $\log p$
in natural units by [Lean](../TDCSG/Physics/PrimeEntropy.lean).
Translation invariance also permits a uniform product state with zero
entropy. The state choice is essential.

Scalar readings miss whole residue classes. Even all Frobenius cycles
give the wrong weights for the rational zeta function. Away from 5
the negative logarithmic derivative gives
$4\log p\sum_{j\ge1} T^{dj}$ for $|T|<1$, where the desired expression
is $\log p\sum_{j\ge1}T^j$. The constant line of the permutation action
on the four roots would contribute one rational factor. We have no
dynamical construction selecting and combining those lines into a
trace formula. [Sutherland's verification page](https://math.mit.edu/~drew/erh/)
concerns separate formal challenge statements. No such development
is imported here. These tests establish no conclusion about RH.

### 7.4. Two signed orbit determinants

The positive logistic rim supplies the binary strip paths and the
ternary full-layer paths. Their signs compare each traversed rotation
lift to the shortest lift of the same planar rotation. A chosen
substitution converts the labels into two sharp fivefold loop
histories. One marked block stretches the distinguished history by
$n$ and raises its phase to the $n$th power. The exact stretch gives
clock time $\log n$ and the finite torsion action gives a character
reading. The legal words, integer enumeration, letter stretch and
power law are [Lean theorems](proofs/holonomy-loop-growth.md).

For base $b=2$ or $3$ the written signed primitive product per side
is $(1-b^{1-s})L(s,\chi)\det(I-b^{-s}P_b)/(1-b^{-s})$, where $P_b$
maps each residue basis vector to its $b$-multiple modulo the
character modulus. The full product squares this expression. In the
full layer opposite signs cancel in the pointed trace before passing
to primitive cycles. Dividing away the known elementary factors
recovers the same continued scalar series from both bases. A signed
modulus-three readout gives an off-line zero, and the operator kernel
test depends on the sequence norm. The [written proof and controls](proofs/physics-orbit-determinants.md)
and [exact finite experiment](../scripts/physics/OrbitDeterminants.lean)
address different parts of that construction.

### 7.5. Which phase readings give one Dirichlet L-function?

For a nonzero period-$q$ readout $a$, use the table $A_{u,n}=a(un)$.
The rows run over units modulo $q$ and the columns run over all residues.
This is the amplitude table obtained by applying the inverse unit
permutation controlled by a uniform register and normalizing $a$. It has
rank one exactly when the periodic Dirichlet series is a finite ordinary
Dirichlet polynomial times a Dirichlet L-function. Its unit character
determines a primitive character of conductor $f$, and the polynomial
coefficients are uniquely supported on the divisors of $q/f$.

In general the rank counts the contributing primitive blocks. Their
relative squared norms are the eigenvalues of the reduced unit register.
With $a(1)=1$, taking every residue as a row instead tests complete
multiplicativity. The readout $1-2[3\mid n]$ has unit rank one and fails
that stronger test. Its zero at $\log 2/\log 3$ comes from the polynomial
factor. For rank above one, the zero count in a fixed strip inside
$1/2<\Re s<1$ follows from an external theorem of Saias and Weingartner.
[Formal rank and product tests](proofs/physics-phase-sector.md) ·
[Independent review](proofs/referee-report-phase-sectors.md) ·
[External zero theorem](https://arxiv.org/pdf/0807.0783)

### 7.6. What survives erasing the unit control?

Keep only the residue register of the phase preparation above. At modulus six
a qubit encoded at residues $1,2$ can be recovered exactly. The two possible
unit branches use the pairs $(1,2)$ and $(5,4)$. A decoder maps each pair
to the same two logical outputs with a common syndrome for that branch.
It preserves the off-diagonal matrix units and coherence with an arbitrary
untouched reference. Every nonzero input has two squared Schmidt weights
equal to $1/2$.

At modulus $q>0$, a character of conductor $f$ supplies a sector of
dimension $\tau(q/f)$, with $\tau$ the number of positive divisors.
For prescribed squared Schmidt weights the smallest dimension among the
positive-weight sectors sets the exact code capacity. Requiring full rank
gives capacity two when $q\equiv2\pmod4$ and one otherwise.
[Phase code and capacity](proofs/physics-phase-code.md) ·
[Independent review](proofs/referee-report-phase-code-projections.md)

### 7.7. Does a longer period buy a qubit?

Five inverse turns about each centre return zero and give the identity
affine map. With chosen increments $2,5$ modulo six, their concatenation
adds one to a separate history register. Reading residues $1,4$ in
that register gives the same sequence as reading residue $1$ modulo
three. Literal repetition preserves the scalar series, the Schmidt
weights and the erasure tests for every lifted input.

![Repeated period-three rows alongside the six-residue decoder](figures/physics/11-period-lift.svg)

The repeated input space has one odd direction under $n\mapsto-n$,
which limits correctable full-rank codes to dimension one. Allowing
all six amplitudes gives two odd directions and makes the decoder
above possible. At equal Schmidt weights every correctable qubit
has an input whose squared norm outside the repeated subspace
is at least $1/2$. The code using markers $1,2$ attains that
squared distance for every normalized input.
[Period lift and distance proof](proofs/physics-period-lift.md) ·
[Independent review](proofs/referee-report-period-lift.md)

How well can the decoder do below the distance needed for exact
recovery? For a fixed isometric encoding $J$ of dimension $K>0$,
project its columns onto each character sector with $P_\psi$.
Lean proves the best entanglement fidelity on the maximally mixed
input is
$$
 K^{-2}\sum_\psi
 \left(\operatorname{Tr}\sqrt{J^*P_\psi J}\right)^2 .
$$
One finite decoder attains it on the full residue register.

For the three-to-six lift, require equal sector probabilities only
on the maximally mixed qubit. With squared distance at most $\delta$
for **every** input, the best fidelity is
$1/2+\sqrt{\delta(1-\delta)}$ up to $\delta=1/2$. A bound on the
**mean** squared distance already permits perfect recovery at $1/4$.
The optimization over encodings and the corresponding half diamond
distance $1-F$ are written results, including lifts with sectors
absent at the smaller period.
[Decoder and sharp recovery curves](proofs/physics-qubit-recovery.md) ·
[Independent review](proofs/referee-report-zoom-qubit.md)

### 7.8. Can the preparation itself read out an extra zero?

Let $P_n e_j=e_{nj}$ on residues modulo twelve. At additive orders
$1,2,3,4,6,12$ give $v$ the amplitudes $0,-1,-1,0,1,1$. Its squared
norm is nine. Using this same vector on both sides gives
$a(n)=\langle v,P_n v\rangle/9$. Every unit fixes $v$, and the unit
table of $a$ has rank one. Across the modulus-four and modulus-three
coordinates $v$ has rank two. Off one the continued series satisfies

$$
9 F_a(s)=\zeta(s)\left(9-5\,2^{-s}-10\,3^{-s}-8\,4^{-s}
                         +2\,6^{-s}+12\,12^{-s}\right).
$$

The finite factor changes sign between $1/2$ and one. Zeta has no
real zero in that open interval. The finite state checks are in
`import TDCSG`. The product and extra real zero use the separate
`import TDCSG.Physics.PhaseCompression`. Written proofs show that twelve
is the smallest modulus for such an extra zero in $\Re s>1/2$ within
a single unit-character space. They also identify the rightmost
polynomial zero, construct nonreal zeros approaching its real part and
give sharp bounds using sums of angles over primes. The state is specified
on a finite register. Its preparation by disk motion remains open.
[Compression proof](proofs/physics-phase-compression.md) ·
[Independent review](proofs/referee-report-spin-compression.md)

### 7.9. What does tangency contribute to the spectrum?

Take centres zero and one, radius $1/2$ and a logistic activation of
width $h$ in squared radius. Make one block of $qN$ letters about each
centre, where a letter turns through the activation divided by $q$ in
revolutions. The first block followed by $z\mapsto1-z$ defines an
auxiliary step $T$. The physical two-block word is $T^2$.

On a compact subsystem for $N\ge3$ and $0<h\le1/(4096N^3)$,
each step carries a winding label $1\le j_i\le N-2$ and a side
label. The circle-intersection test allows exactly the consecutive
windings with $j_i+j_{i+1}\le N-1$. Each choice of sides is
possible. At $N=8$ there are 84 marked fixed points of the
two-block word in this subsystem.

![Computed fixed points beside the winding triangle and its limiting spectrum](figures/physics/12-tangent-spectrum.svg)

For fixed $p$, the number of distinct records of fixed points of $T^p$,
divided by $(2N)^p$, tends to the volume of
the cyclic triangle constraints. This holds jointly as $N\to\infty$
and $h\to0^+$. For $p\ge2$ this volume is the $p$th spectral moment
of the operator $Kf(x)=\int_0^{1-x}f(y)\,dy$, with eigenvalues
$2(-1)^j/(\pi(2j+1))$ for $j\ge0$. The physical word gives the even
moments. Comparing the lift of each powered block with the
shortest-turn lift inserts the separate sign $(-1)^{j_i}$.
On the selected subsystem the signed transfer has spectral radius
asymptotic to $2\sqrt{N/\log N}$ per auxiliary step, compared with
$4N/\pi$ for the unsigned transfer.

Lean proves the [boxed trajectory and its periods](proofs/smoothing-tangent.md).
Compact conjugacy and the limits have written proofs. The record
limit uses elementary estimates, while its extension to all
isolated fixed points uses an external uniform finiteness theorem.
[Proof and Lean experiment](proofs/physics-tangent-spectrum.md) ·
[Independent review](proofs/referee-report-tangent-spectrum.md)

Mark the first winding bin before the first block and read a radial
profile before the second. On the subsystem that keeps only the upper
source side at the saturation edge, the first $M$ physical periods
determine every weight on its $M$ bins. Lean proves recovery from the
decorated records over commutative rings with two invertible.
[Each selected record](proofs/referee-report-tangent-lens.md) of positive
even length has a unique marked physical lift in its boxes.
The written integer calculation gives Smith factors $1,4,\ldots,4^{M-1}$
and the sharp raw-count error amplification $2\cdot4^{M-1}-1$.
[Radial scan](proofs/physics-radial-scan.md) ·
[Independent review](proofs/referee-report-radial-laminar.md)

On that one-side selection the shortest-turn signed transfer has
spectral radius one at every size. Lean gives the exact signed powers
and the marked counts. At even size $M$, every physical period has
signed count $M$. The written perturbation proof shows a transition
at $|\eta|$ of order $1/M$ when each saturation edge receives the
same extra weight $\eta$. Comparing spin lifts uses a reference path
for each block or a coherent reference for their product.
[Signed saturation edges](proofs/physics-signed-edge.md)

Change at most one direction in each reflected pair and keep the
middle multiplicity fixed. A cut on the shallow half splits the
pair weights into two multisets. The signed totals and raw prefix
counts recover both in two periods for additions and deletions.
They miss the directions, even at all cuts. An ordered four-bin
observation detects each interior direction. Lean proves local
elimination, inversion of the transfer polynomial and the ordered
test. The link from the determinant to the counts is a written proof.
[Signed cut recovery](proofs/physics-spin-multiset.md) ·
[Independent review](proofs/referee-report-clock-multiset.md)

In the unsigned system mark a cut after bin $B$ and subtract the
fraction $B/M$ of the total count. Lean proves that doubling the grid
and copying the centered weight substitutes $2z/(1-z^2)$ into the
counting series. Substitution by its formal inverse recovers the
coarse series. The written continuum calibration turns even moments
of the quarter cut into special values of $L(s,\chi_{-8})$ at positive
odd integers $s\ge3$. The auxiliary odd half-returns give the positive
even values of $L(s,\chi_8)$. The finite measurements use exact selected
marked returns and a radial comparison in the gap between winding bins.
[Centered return proof](proofs/physics-dyadic-return.md) ·
[Independent review](proofs/referee-report-dyadic-spin.md)

At eight bins, adding the lower side on either the edge from one to eight
or the edge from two to seven changes the signed quarter count by the same
amount at every period. The second unsigned totals distinguish the two.
With the original edges, Lean verifies the rational formula for
the actual even record series and two shifted evaluations that
separate the pair of residue coefficients. At four bins the
unshifted quarter cut already gives the normalized modulo-eight
character after the change of variable and expansion at zero.
[Finite resolvent and path test](proofs/holonomy-return-resolvent.md) ·
[Independent review](proofs/referee-report-resolvent-selector.md)

Suppose the rational continuation on one exact doubling orbit agrees
after a fixed affine calibration with a normalized analytic germ at
zero. For positive contracting bases, Lean forces the calibration
and gives completely multiplicative single-cut coefficients only
at fractions $1/2,1/4,1/6$ up to reflection. Nonnegative mixtures
also allow equal weights at $1/10,3/10$ and at $1/12,5/12$.
Lean classifies the normalized alternating tables at all sizes by
an elementary product obstruction. The general mixture reduction
and a separate Fourier proof of the size bound are written.
The observer supplies the analytic clock assumption and chooses
the cuts.
[Arithmetic clocks](proofs/physics-return-clock.md) ·
[Independent review](proofs/referee-report-clock-multiset.md)

For one interior cut and an unknown offset and nonzero gain, Lean
proves that any five distinct positive exponents determine the
reflected cut fraction and normalized base. They decide whether
an integral subdivision gives completely multiplicative
coefficients after normalization. The sharp obstruction at four
fixed exponents and the four-reading adaptive rule for rational
fractions have written proofs. Both concern exact readings of
the continued inverse.
[Finite clock](proofs/holonomy-finite-clock.md) ·
[Independent review](proofs/referee-report-finite-loop.md)

The centered unsigned counts also determine the distribution
of the time a fair walk takes to reach either endpoint of
$[0,2M]$ from $2a$.
At four bins and cut one the first two counts $6$ and $148$ are
half the mean time and half the raw second moment. Lean proves
the transform for every period and its composition under grid
refinement. The Brownian exit law and its Fourier symmetry for
four primitive character tables have written proofs. A positive
eight-bin mixture has the same symmetry and its Mellin transform
has a zero off the critical line. At the same two cuts a different mixture
with weights $1$ and $12$ illustrates a change under refinement.
Its exit time fails infinite divisibility under addition at eight
bins. Every integral refinement by a factor of at least two
gives an infinitely divisible law. The
[time threshold test](proofs/holonomy-exit-walk.md#7-what-a-time-threshold-preserves)
also gives two erased registers with the same optimal recovery
probability and different memory requirements.
[Refinement proof](proofs/holonomy-exit-refinement.md) ·
[First exits](proofs/holonomy-exit-walk.md) ·
[Plate 14](figures/physics/README.md#14-a-first-exit-from-four-bins) ·
[Independent review](proofs/referee-report-exit-walk.md) ·
[Eight-bin control](proofs/holonomy-exit-zero.md)

The [reciprocity classification](proofs/holonomy-reciprocal-grid.md)
allows arbitrary interior starting laws. Reciprocity forces an even
grid of $M$ bins. At known scale $L=\pi\sqrt{M/2}$ exactly $M/2$
calibrated positive samples suffice in the worst case. Among the
reciprocal laws, multiplication of coefficients on coprime arguments
leaves the four primitive examples and one six-bin law. Its folded
midpoint weight relative to the first cut is $(\sqrt3-1)/2$.
Its series is $(1+\sqrt3\,3^{-s})L(s,\chi_{-4})$. Lean proves
the classification from the sine equation at every size and the
entire six-bin factorization. A separate comparison gives nonvanishing
on $\Re s\ge1$. The converse from zero-freeness on $\Re s>1$ to the
arithmetic classification uses an external zero-count theorem.
[Grid review](proofs/referee-report-power-grid.md) ·
[Five tables](proofs/holonomy-clock-classification.md) ·
[Arithmetic review](proofs/referee-report-triangle-clock.md)

In the profile experiment the gate tests the first site and the weight
is read at the second. The full and gated lists recover all
$M$ weights exactly when the gate width $b$ satisfies $2b-M\le 2$.
In the continuum the corresponding aperture is at most one half.
The coding, edge perturbation and fixed-gate criteria here have
written proofs, with exact finite checks for the transfer matrices.
[Marked returns](proofs/physics-marked-returns.md) ·
[Plate 13](figures/physics/README.md#13-which-edge-changed) ·
[Independent review](proofs/referee-report-marked-returns.md)

For the two lists, Lean proves that $P$ common periods must satisfy
$P\ge\max(\lceil M/2\rceil,b)$. With four bins and two periods,
width two gives sharp error amplification $125/18$ for independent
bounded errors on the four raw counts. Exact tests give $181/5$ at
width one. The best width can change when more periods are observed.
[Gate recovery](proofs/physics-gate-recovery.md) ·
[Independent review](proofs/referee-report-gates-fields.md)

With $M$ independent raw readings, take widths one through $M-1$ at
period one and width one at period two. The second-period reading fixes
the terminal prefix for backward recovery. Lean proves the exact
worst-coordinate amplification, including the lower bound for arbitrary
decoders on nonnegative profiles. For $M\ge4$ its sharp uniform bound
is $151/25$. All $M$ widths at period one give $4\cdot3^{M-1}-3$.
A written proof gives order $(\log M)/M^2$ for all widths at period
three with absolute errors on unnormalized counts.
[Square gate recovery](proofs/physics-square-gate.md) ·
[Independent review](proofs/referee-report-gate-spin.md)

Real detuning by moving both squared-radius parameters to $1/4-ah$
changes the limiting cut. A change of variables puts it on the same
triangle with an exponential weight. Complex continuation of the
limiting frequencies in $a$ gives permutations and logarithm windings
that test polynomial differential relations of the periodic readouts.
The physical counts concern real detuning. The spectral application
of the finite Lean jet test is a written argument.
[Detuned kernel and continuation](proofs/holonomy-jet-obstruction.md) ·
[Independent review](proofs/referee-report-jet-record.md)

### 7.10. Complete multiplication and polygon geometry

At prime order $p\ge5$ a fixed even nonprincipal character supplies
weights for all normalized pair distances. The regular polygon gives
that character as its Taylor sequence. Conversely, measured normalization
$a(1)=1$ and complete multiplication detect the regular polygon.
Testing positive factors through $2p(p-1)$ suffices, with readings
at their products. Lean proves the finite test, the forced least period
$p$ and the grid restriction for every visible distance. The written
argument counts all pairs and proves geometric regularity. It also gives
an observer with modified off-grid weights for composite orders and a
shorter test when the target character is known.
[Chord weights and proof](proofs/holonomy-multiplicative-spectrum.md) ·
[Independent review](proofs/referee-report-thermal-spin-spectrum.md)

### 7.11. What can a Gaussian probe recover?

Center $N$ visits and divide by their positive root mean square radius.
At inverse width $t>0$ average $e^{-t|z_i-z_j|^2}$ over all $N^2$
ordered pairs, including the diagonal. This equals both the calibrated
mean of the logistic odds and the purity of a coherent-state mixture.
The samples at $jt$ for $1\le j<\binom N2$ recover all squared
distances with multiplicity and hence every distance-weighted sequence
in §7.10. Normalization supplies the missing product of exponential
roots. Lean proves this inverse even when sites coincide.

Pair data alone can still lose the shape. For orders $m,n\ge3$ with
least common multiple five or at least seven, take any common radius
above the first infinite-orbit threshold. Along one strictly active
forward walk, two noncongruent selections of six visits have the same
readings at every width. Their third traces coincide at exactly one
positive inverse width. Their fourth traces differ there. With the
origin fixed at each centroid, the probability of measuring zero
photons separates these two preparations at every positive intensity.
Lean proves the progression, cyclic sum tests and strict ordering
of the two vacuum probabilities. The coherent-state
interpretation and the distinction between exact recovery and
continuous recovery on a dense orbit have written proofs.
[Gaussian records and cyclic traces](proofs/physics-heat-records.md) ·
[Independent review](proofs/referee-report-heat-records.md)

How many coherent states does a finite preparation need to approach
the minimum purity among all quantum states? At mean photon number
$t$, put $T=3t$. For unrestricted planar amplitudes, a gap of order
$T^{-5/2}$ requires and admits order $T\log T$ entries with freely
chosen positive weights. An equal list needs order $T^{3/2}$, even
allowing repeated sites. A strip near the edge forces the stronger
bound. Three equal radial nodes per ordinary band and regular polygons
attain that order. The rates have written proofs. Lean checks the
moment rule, Gaussian integral, diagonal estimates and weighted
Gram identity. The sharp gap coefficient at these list sizes and
the disk word cost of preparing such lists remain open.
[Finite preparations](proofs/physics-purity-list.md) ·
[Independent review](proofs/referee-report-purity-local.md)

### 7.12. Two pentagon laws with the same spectra

On a regular pentagon prepare label $j$ with probability
$p_j=1/5+\tan(\pi j/5)/50$, or double each label to obtain
$q_j=p_{3j}$. These positive algebraic laws are inequivalent
under rotations and reflections. Every coherent intensity gives
the same spectrum for the two mixtures with origin at the
circumcentre. In fact Lean proves equality of the characteristic
polynomials for every common nonnegative diagonal of mode masses.
The optical interpretation and the failure of uniform inversion
even on rational approximations use written arguments.

The phase-sensitive entry between modes one and zero separates
the laws whenever both modes have positive mass. At the sites,
the radial histogram around label zero misses the distinction.
A [calibrated disk test](proofs/walls-marked-mean.md) at label one
separates them at every $R>1$. The first law also belongs to
the [signed interpolation](proofs/holonomy-spin-germ.md) at
$t=-5/2$ and gain $1/10$. The opposite time gives its reflection.
[Pentagon proof](proofs/physics-blind-spectrum.md) ·
[Joint Lean check](../scripts/continuation/SpinMeasurement.lean) ·
[Independent review](proofs/referee-report-spin-blind-mark.md)

### 7.13. How much of a prime polygon can a single eigenvalue reveal?

For a law on an odd prime polygon write $F_k=\sum_j w_j e^{-2\pi i jk/p}$.
In its matrix $H_{ij}=F_{i-j}$ split the mode labels into two sets of
size at least two. At $p\ge5$, some cross block has rank one exactly
when the nonzero bands form a geometric progression in some unit
order. Lean proves this criterion and the resulting spectral equality
under common diagonal weights. Such cuts account for the pentagon
ambiguity in §7.12.

For arbitrary real probabilities, use intensities equal to the square
roots of $2p-1$ distinct rational primes other than $p$. Suppose the
two laws have a common nonzero eigenvalue at each reading, possibly
a different one each time. A written argument using
Lindemann–Weierstrass recovers the entire family of principal minors.
They identify the law up to translation and reflection, with the
additional unit relabelings of the exceptional progressions. The
test needs exact data. For a planar competitor the bounds and
hypotheses change.

[Classification and sampling](proofs/physics-prime-tensor.md) ·
[Exact finite cases](../scripts/physics/PrimeTensor.lean) ·
[Independent review](proofs/referee-report-prime-clock-spectrum.md)

### 7.14. Arithmetic from one disk flag

At every common radius $R>1$ and left order $N\ge3$, some strictly
legal left orbit avoids the right rim and yields exactly one rising edge
per period in the right-membership bit. Comparing delayed copies of
that edge against the stride-one reference yields the matrices of
multiplication on $\mathbb Z/N\mathbb Z$, including nonunits. Lean
proves independence of the starting tick and observation direction at
prime order, where the determinants give the Legendre symbol. Smaller
additive subgroups give the odd prime signs and the primitive signs
of conductors four and eight. The composite classification and the
raw block invertibility criterion have written proofs.

Using the determinants as weights of the calibrated spin interpolation
gives the ordinary Dirichlet coefficients at odd primes. The measured
sign at $-1$ selects the parity of the functional equation. Additive
translates of the determinant recover a labeled law given its total
mass. At five the unshifted determinant misses both laws in §7.12,
and the translated family separates them. The record supplies relative
tick labels. Comparing those labels with a preparation requires a
registration, and the analytic reading uses a chosen interpolation.
[Pulse proof](proofs/physics-pulse.md) ·
[Plate 18](figures/physics/README.md#18-one-edge-and-the-multiplication-table) ·
[Independent review](proofs/referee-report-pulse.md)

The [disk compiler](#69-choosing-the-spin-signs-on-a-disk-orbit)
implements supplied unit permutations below radius two. The pulse
instead measures multiplication using a delay reference. Extending
its unit action to all residues and choosing the interpolation gives
a [matrix Mellin integral](holonomy.md#the-mellin-integral-of-the-stride-matrix).
Its determinant can agree for different actions even when every
stride rank is known.

### 7.15. Can equal spectra hide a group table?

Give each cell of a four-by-four table $h$ distinct copies. A move
chooses a new state uniformly among those with the same row, the
same column or the same table entry, according to a chosen button.
Compare the entries $c-r$ in the cyclic and Klein groups of order four.
Any two different buttons in succession give the uniform distribution
on all $16h$ states. The joint spectra agree even for all words.

One more operation distinguishes the tables. Reuse a state label
in three transition probabilities. In [plate 20](figures/physics/README.md#20-a-six-edge-test)
the horizontal edges keep the row, the vertical edges keep the column
and the diagonals keep the entry. Multiply the six probabilities,
sum over all ordered assignments of four states and multiply by
$(16h)^2$. The result is **two versus four**. It counts solutions of
$d=-d$ in the group. With repetitions allowed, no smaller number of
edges can distinguish these tables by such a graph sum.

One signed disk word per button implements the move when we choose a
uniformly random power. The left order is $16h+1$. Both experiments
can use the same contact at any radius strictly between one and two.
The choice of power and the reuse of labels are external operations.

[Proof, mixed buttons and arithmetic realization](proofs/physics-tetrahedron.md) ·
[Lean matrices](../TDCSG/Physics/Tetrahedron.lean) ·
[Disk realization](../TDCSG/Physics/TetrahedronDisk.lean) ·
[Independent review](proofs/referee-report-tetrahedron.md)

### 7.16. How many entries detect cube and fifth roots?

Compare the same three buttons on a cyclic group of order $p^2$
and the direct product of two cyclic groups of order $p$.
All word traces agree. A hexagon with four extra edges counts the
solutions of $3t=0$ after normalization. At $p=3$ it gives **3 versus 9**.
An eight-vertex ladder counts solutions of $5t=0$ and gives
**5 versus 25** at $p=5$.

With repeated states allowed, the minima are ten and fourteen entries.
Limiting each state index to three entries raises them to twelve and
eighteen. Requiring distinct states changes the test. Even disjoint
edges then suffice at the original minima. Lean proves the two counts,
the star replacements and a lifting criterion at three. The general
graph bounds and the distinct-state comparison have written proofs.

[Contractions and minimality](proofs/physics-hexagon-tensor.md) ·
[Lean hexagon](../TDCSG/Physics/HexagonTensor.lean) ·
[Lean ladder](../TDCSG/Physics/HexagonTensorFive.lean) ·
[Independent review](proofs/referee-report-pulse-hexagon.md)

### 7.17. Which averaging schemes preserve the signal?

At order 49 put the same mixture of the three label projections on
every edge. Use rational coefficients and allow repeated states.
[Sixteen factors](proofs/physics-torsion-graph.md) suffice to tell
the two tables apart whenever all three coefficients and their sum
are nonzero. Dropping any one label lets a permutation of the states
match the entire matrix. [Cancellation](proofs/physics-torsion-signed.md)
is different. When only the sum vanishes, every product summed over
the shared indices agrees through degree sixteen. Repeating one edge
of a fixed graph suffices at degree seventeen. The cost counts matrix
factors per product. Computing the sum can require many products.

The choice of edge has a simple answer. Write $a,b,c$ for the
weights, assumed nonzero. The normalized difference of readings
before repetition is $84(abc)^5(a+b+c)$. Repeating any one of the
six original column edges gives $4116(abc)^5(a^2+b^2+c^2)$.
Repeating any of the other ten gives $4116(abc)^5(ab+bc+ca)$.
At zero total weight the latter is minus half the former, so
every choice works. At $(2,2,-1)$ the latter vanishes, even
though the tables could be distinguished before the repetition.

The [classification of edge colours](proofs/physics-fixed-edge.md)
explains the two expressions. Of all assignments of three colours
to the sixteen edges, just six give a nonzero difference. They
permute the original colours. One colour appears six times and
the others five times each. Repeating an edge pairs the weight of
that first colour either with itself or with a different weight.

**Can we infer the three weights?** Measure each graph on both
tables with a common positive replica count. For each graph subtract
the cyclic reading from the product reading. Repeat a row edge and
a difference edge together. In every surviving colouring each
colour now occurs six times. This gives a gap of $605052(abc)^6$.
It determines $|abc|$, and the sign of the column gap fixes the sign
of $abc$. The base and column gaps then yield $a+b+c$ and
$a^2+b^2+c^2$. These determine $ab+bc+ca$, giving all coefficients
of the monic cubic with roots $a,b,c$. The [recovery theorem](proofs/physics-mixture-recovery.md)
therefore identifies the unordered weights, even at zero total.
This uses three differences of graph readings. Each reading itself
sums over many assignments of the states.

**Could a different graph use fewer readings?** When the three
weights sum to zero, every [gap through degree seventeen](proofs/physics-single-repeat.md)
is a known multiple of $K=(abc)^5(a^2+b^2+c^2)$. This holds even
when the experiment demands distinct full states at different vertices.
One column repetition suffices to distinguish two values of $K$.
If two different unordered triples have the same nonzero $K$, the
joint repetition is optimal at eighteen entries. No such rational
pair is known. A square discriminant alone can mislead the search.
At $K=6$ the candidate cubic $T^3-3T-1$ has discriminant 81 and no
rational root.

For the repeated weights $(1,1,-2)$, $K=-192$. A second unordered
triple on this level would give [one of two integer systems](proofs/physics-repeat-fibre.md).
Conversely either system would produce such a triple. The first
requires a nonconstant arithmetic progression of three seventeenth
powers. In the second, two seventeenth powers sum to a square.
[Darmon and Merel](https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf)
exclude both under the primitivity and nontriviality conditions
proved here. Thus seventeen entries distinguish the reference
from every different **unordered** zero-total rational triple.
[Permuting the reference](../scripts/reviews/FibreCubicReview.lean) leaves
all these gaps unchanged. Lean proves the equivalence unconditionally
and the separation result assuming the two exponent-seventeen cases
of their theorem.

### 7.18. What if the addresses are hidden?

A hidden permutation changes both matrix axes together. For the
two tables at order 49, [nine distinct states](proofs/physics-anonymous-graph.md)
are necessary even with unlimited factors. Those same nine suffice
at the minimum degrees of sixteen and seventeen above. Allowing
every invariant polynomial with rational coefficients gives the same
minimum degree.

There is a second way to measure the cost. Choose one of the three
colours and a pair of addresses, then observe the exact entry.
Use the same uniformly random permutation throughout. Even when
each query depends on all the earlier answers, every transcript
through fifteen queries has identical probability for the two
tables. At sixteen a fixed list gives different probabilities of
seeing a hit every time. That supplies statistical evidence from
the chosen colours. For a single run, a [shared transcript](proofs/referee-report-tensor-cost.md)
rules out perfect identification through **49 queries**. This last
bound is a written argument. The exact minimum for perfect identification
and the query cost for mixed entries remain open.

## 8. What to verify

1. **Geometry.** Use the [plate generator and replay instructions](figures/physics/README.md)
   to compare A with X and the two hidden exterior tests with an exposed
   record. The drawings are numerical. The word checks and coverage
   inequalities live in the linked Lean modules.
2. **Information.** Inspect [the recovery proofs](proofs/physics-approx.md)
   for the two separate counting conditions, and
   [the spectrum proof](proofs/physics-entropy.md) for the flatness
   needed to turn log rank into entropy.
3. **Scope.** The pentagrid extensions, full closed-record erasure
   classification, unequal Fibonacci blocks, optimum over unrestricted
   channels, fermionic Hamiltonian, spectral comparisons with zeta and
   prime-sum boundaries are written arguments here or in the linked
   notes. External papers supply comparisons and stated inputs. The
   [research questions](planning/physics-directions.md) identify the remaining
   obstacles, especially at order seven.
4. **Tangency.** Run the standalone Lean experiment in the
   [plate 12 instructions](figures/physics/README.md#12-the-winding-triangle-at-tangency).
   Check the two highlighted returns, the 21 lattice pairs and
   the separate signed and unsigned traces. In
   [plate 13](figures/physics/README.md#13-which-edge-changed),
   compare the two edge changes, the calibrated quarter counts and the
   ranks of the gated profile measurements. In
   [plate 14](figures/physics/README.md#14-a-first-exit-from-four-bins),
   compare the first-hit counts with the two moments, remembering
   to weight paths by their length-dependent probabilities.
5. **Smooth phase return.** In
   [plate 15](figures/physics/README.md#15-four-smooth-orbits-and-a-two-phase-return),
   follow the two marked paths through the signed letters and compare
   their endpoint phases. Run the exact search to check how fixing one
   orientation per center changes the shortest lengths.
6. **Random passage.** In [plate 16](figures/physics/README.md#16-first-passage-for-random-twists)
   compare the path with the dashed contour. The table counts words
   whose first crossing takes longer than the numerical drift integral.
   Compare that integral with the two asymptotic approximations printed
   by the script before using a high-level formula at a finite level.
7. **Selected visits.** In [plate 17](figures/physics/README.md#17-two-selections-on-one-walk)
   compare the fifteen distances in the two rows. Run the experiment
   to locate the crossing of the third traces and check the sign of
   the fourth-trace difference there. Compare the probabilities of
   zero photons at intensity one.
8. **Binary record.** In [plate 18](figures/physics/README.md#18-one-edge-and-the-multiplication-table)
   follow the clockwise site labels through the right-membership bit
   and its rising edge. Match column two of the stride-three delay
   table with the stride-one reference, then follow the resulting
   multiplication permutation to obtain its sign.
9. **Hidden disk.** In [plate 19](figures/physics/README.md#19-two-reflected-loss-disks)
   locate the three gold centres. Compare the two errors on the
   fixed qubit with the optimal dimensions over all encoders.
   Check which restored centres are missing from the dictionary.
10. **Shared states.** In [plate 20](figures/physics/README.md#20-a-six-edge-test)
    compare the two diagonals in each outlined square. Count the
    rectangles with both diagonals matching, then include the 16
    constant assignments before normalizing.
11. **Frozen transfer losses.** In [plate 21](figures/physics/README.md#21-exact-memory-after-two-reflected-losses)
    find the nine gold centres that share two lost words. Compare the
    bare and announced dimensions, then check the two late crops where
    a marker distinguishes photographs with the same bare word.

For the formal development run
`lake build TDCSG.Physics TDCSG.Continuation TDCSG.Smoothing`
from the repository root. See the review reports on
[geometry](proofs/referee-report-physics-geometry.md),
[information](proofs/referee-report-physics-information.md) and
[kernel checks](proofs/referee-report-physics-kernel.md) for their
respective scopes.
