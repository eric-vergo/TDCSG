# Exterior disk rotations and decagonal patterns of discontinuity circles

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../LICENSE)

**Abstract.** A turn about either of two centres fixes its closed disk and rotates the strict exterior. For equal rotation orders above two, every unrestricted motion between mobile endpoints can be executed by a word whose turns all activate. We characterize the discontinuities of completed words and the union of these loci. At order five, the centres of circles observable by words with at most $2m$ disk switches come from two copies of the $A_4$ lattice with an exact length bound. In the left family the minimum displacement changes at Fibonacci budgets. Rescaling by successive golden contractions gives exact agreement on every bounded window with one of four uncolored phases, determined by the stage modulo four. At every positive rational scale a single bounded disk distinguishes all four. Each phase is aperiodic, Delone and Meyer. The four phases have simultaneous patch returns with bounded gaps at nonintegral rational scales. At integral scales each phase has a patch with only the zero return. Eventual repetition at a fixed observer occurs exactly in the fifth cyclotomic field. At observer $9$, intersections and five-neighbor tests on four consecutive observations recover bounded patches of a one-sided Penrose point set. The four-corner test recovers its rhombic tiles. The vertices have sharp covering radius $1/\varphi$ for unit edges. The two middle levels give exact disk exposure thresholds and finite words with persistent discontinuities. Their translated charts cover the plane from radius two. Agreement in disk orbit on every overlap then starts at the necklace radius, where stable orbit readout and correction of unknown disk words on point codes both cease. With free placement, one known erasure and a common disk word on the survivors, the maximum logical dimension for even $N\ge4$ binary registers drops from $2^{N-2}$ to $2^{N-2}-1$ at the necklace radius. A parity decoder attains both bounds. At that radius normalized area becomes the unique invariant probability on the disk union and the group action becomes weakly mixing. Explicit Fibonacci waves rule out a spectral gap throughout the weak mixing range. From $r=\sqrt{24-11\varphi}$ onward, the shortest signed fivefold word moving zero to distance less than $\varepsilon$ from $1/4$ has length between $1/(36\varepsilon)$ and $44\sqrt5/\varepsilon$ for $0<\varepsilon\le1/4$. Shortest Penrose walks have an exact integer-coordinate length. The two one-sided Penrose graphs and the square grid on $\mathbb N^2$ admit injective maps into a disk orbit with uniformly bounded turns per edge exactly above the fivefold critical radius $\sqrt{3+\varphi}$. The constructed maps preserve graph distances up to constant factors in the disk word metric. At and below the threshold, any fixed one-site edge budget forces arbitrarily high multiplicity in every sufficiently large square or Penrose ball. The same strict threshold permits a Borel encoding of the whole plane with bounded turns on vertex edges and a different disk orbit for each nearest-vertex displacement. Its image has zero area. Above the threshold an affine pair in the disk intersection recovers the displacement with a uniform error bound. With two distinct sites in the disk union the bounded-edge threshold includes equality. At equality a common word of at most 24 letters moves a grid edge and 288 suffice for a Penrose edge. A Borel plane encoding retains the displacement under independent disk words and excludes exchange of the two roles. Distinct sites with equal stabilizers have at most linearly many ordered images in the word budget. Consequently a binary alphabet transported along the grid or either Penrose graph has maximum logical dimension $2^{N-2}-1$ for even $N\ge4$ throughout the feasible range, including the critical radius. A single decoder for the paired plane encoding returns the displacement as a classical output and preserves every logical matrix entry after a known one-register erasure and an unknown common disk word on the survivors. For every common rotation order at least two and every common radius, three distinct sites with equal stabilizers have finite ordered orbit. At order five a one-register point code with an infinite site orbit has at most two symbols. Two given distinct sites with one infinite orbit form such a code exactly when their stabilizers agree.

## 1. Rerouting an unrestricted motion

Take centres $-1,1$ in the complex plane and radius $r$. A letter turns about its centre by $2\pi/n$ or its negative, acting as the identity when the distance to the centre is at most $r$. Read words in temporal order. The *unrestricted* action uses each rotation everywhere, and its group $G_n$ consists of affine isometries. Call a test *active* when the distance is strictly greater than $r$. The mobile set is

$$
M_r=\{x:|x+1|>r\text{ or }|x-1|>r\}.
$$

Each physical turn is a bijection with the reverse turn as inverse. The intersection of the two closed disks is fixed pointwise.

**Exterior rerouting theorem.** Let $n\ge3$ and $r\in\mathbb R$. If $x$ and $g(x)$ both lie in $M_r$ for $g\in G_n$, there is a word with unrestricted action $g$ whose every test activates at $x$. It follows that the physical orbit of a mobile $x$ is $G_nx\cap M_r$. At order two the endpoint classification can fail at every positive radius, even though escape by indefinitely repeating an active translation is possible. [Orbit theorem](proofs/walls-orbit.md) · [Escape and half-turn example](proofs/walls-escape.md)

To see why the conclusion retains the entire affine map, write $g(z)=sz+b$ and $y=g(x)$. First obtain translation words at $x,y$ that activate on every forward repeat, with nonzero displacements $d,e$. Choose a word translation $c$ transverse to $d$ with $sc$ transverse to $e$. Conjugating $d$ by a turn gives $\zeta d$, where $\zeta=e^{2\pi i/n}$. Either $c=\zeta d$ works or $c=\zeta d+d$ works. The active detour lemma realizes translations by $Kc$ at $x$ and $Ksc$ at $y$ for all sufficiently large integers $K$. A fixed unrestricted word for $g$ is active outside the finite union of its pulled test disks, so it works at $x+Kc$ for large $K$. Follow that middle leg by the reverse of the detour at $y$. The unrestricted composite is $g$ because $g(z+Kc)=g(z)+Ksc$. Conversely, deleting idle letters at one input gives an unrestricted word with its physical endpoint. [Active translation detours](proofs/walls-detour.md) · [Rerouting in Lean](../TDCSG/Walls/Orbit.lean)

At orders $3,4,6$ the mobile orbits have finite intersection with every bounded disk. At every other order $n\ge3$ they are dense in $M_r$. The square and triangular lattices give the finite bounds in the first case. In the dense case, the proof uses an auxiliary interior radius large enough for interior density. The original exterior radius is unrestricted. At fivefold order the mobile orbit is the intersection with $M_r$ of the five cosets $\zeta^j(x+1)-1+2(\zeta-\zeta^2)\mathbb Z[\zeta]$ for $0\le j<5$. Some cosets can coincide. [Density and fivefold formula](proofs/walls-orbit.md)

The motivating interior model turns points in the closed disk and fixes the exterior. There the fivefold group becomes infinite at $r=\sqrt{3+\varphi}$, and density for seeds in the disks starts at $r=2\sqrt{4-\sqrt5}$. For the exterior model, changing $r$ changes the mobile set, with $r=1$ the first contact of the two closed disks. The same rerouting and mobile-orbit density theorems apply on both sides of that contact and at contact itself. [Hearn et al., Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950) · [Interior critical and dense regimes](../README.md#when-every-orbit-becomes-dense)

For the interior model with orders $m,n\ge3$, suppose an unrestricted
word connects two sites of the closed disk union at radius $r\ge25$.
An active signed word realizes the same unrestricted affine map and
preserves the two integer exponent sums. At $r>25$, endpoints in the
open union admit one common smaller test radius for the whole word.
The proof controls each exchange with a six-block bound and uses a
two-direction translation lattice to keep subsequent exchanges within
reach. It also determines the actual spin action over the chosen site.
[Mixed-order spelling](proofs/walls-mixed-spelling.md) ·
[Independent review](proofs/referee-report-mixed-spelling.md)

## 2. Which circles carry jumps?

A test circle in starting coordinates has centre equal to the inverse image of the letter's centre under the prefix used up to the test. For a literal word, branch histories are lists of active and idle answers. On a given history, retain just the active letters and use their prefixes to pull the tests back. The history cell is the intersection of the strict exterior conditions for the active tests and closed disk conditions for the idle tests.

**Branch criterion.** The completed word is continuous at $x$ exactly when the affine formula of every history whose cell closure contains $x$ takes $x$ to the actual output. One takes the closure of the entire cell after intersecting the tests. This handles coincident and simultaneous contacts. Equivalently, continuity at $x$ holds exactly when the word preserves distances from $x$ for all sufficiently close inputs. [Branch proof](proofs/walls-branches.md) · [Lean criterion](../TDCSG/Walls/Branch.lean)

On a connected arc of a positive-radius test circle away from all other possible circles, there are at most two incident histories. The boundary uses the inner history, and the other side uses the outer history. If the two affine formulas differ, they can agree at at most one point of the arc. For each fixed word and order there is a finite set of candidate exceptional radii, obtained from distances of possible affine coincidences to possible pulled centres. Off that set, continuity at any point is equivalent to agreement with one affine formula on a neighbourhood. Another criterion applies to $k$ identical consecutive letters with a strictly active prefix and a suffix active at the unrestricted output of the block. At equality in the block's test, the completed word jumps if $r>0$ and $n$ does not divide $k$. A full multiple of $n$ gives the identity block. [Arc and block proofs](proofs/walls-branches.md) · [Exceptional radii in Lean](../TDCSG/Walls/BranchExceptions.lean)

![For the word ab at radius two, the second circle changes centre across the first test](figures/walls/01-word.svg)

**Union of jumps.** For $n\ge3$ and $r>0$, let $C_n=G_n\{-1,1\}$. The set where at least one physical word is discontinuous is

$$
\overline{M_r}\cap\bigcup_{c\in C_n}\{x:|x-c|=r\}.
$$

For necessity, follow the word to its first discontinuous prefix. Its last test is at equality, and the active letters before the test give an unrestricted formula at the contact. For sufficiency at mobile $x$, choose the desired circle through $x$ and send its centre to one of the original centres by an unrestricted motion. A further turn about that centre can make the new endpoint mobile while keeping the centre in place. Reroute the composite with an active word. Its tests stay active on a neighbourhood, where appending the chosen letter produces jumps exactly on the intended circle. At a nonmobile point on the boundary of the lens, a single turn gives a jump on an initial circle. For instance $x=0$ at $r=1$ is fixed by every word and is a discontinuity of a single turn. The locus is empty at $r=0$ and locally a finite union of clipped circles at the crystallographic orders. [Locus and isolated tests](proofs/walls-locus.md) · [Orbit review and examples](proofs/referee-report-walls-orbit.md)

The positive-radius locus is null for planar area and meagre. For noncrystallographic orders the regular and discontinuous points are both dense in the mobile set. The regular mobile set is zero-dimensional. Two open disks of the original radius with unrestricted centres, chosen almost tangent at the target, have an arbitrarily small intersection containing it. Their traces on the regular set are clopen and form a basis. [Regular points and the disk basis](proofs/walls-regular.md)

The words form an invertible family of planar piecewise isometries. Partition into histories and interaction with discontinuities also occur in studies of piecewise rotations such as Goetz's two-half-plane map. The branch and orbit assertions above concern this two-generator family with circular boundaries and a specified convention at equality. [Goetz, Dynamics of a piecewise rotation](https://www.aimsciences.org/article/doi/10.3934/dcds.1998.4.593)

## 3. Prefix records and observable circles

A new radial record among the centres of unrestricted prefix tests has an exposed arc on which the corresponding physical prefix jumps. If the record rises by $\delta$, one can take an open arc of length $2\min(\delta,r)$ strictly outside the previous radial bound plus $r$. Successive centres are at most two apart. Thus at order at least two and $r>0$, a word whose farthest centre has norm $H$ certifies disjoint arcs on distinct circles of total length at least $2\min(1,r/2)(H-1)$. The same argument works with directional records and parallel strips. These are jumps of the physical prefixes ending at their tests. An excursion followed by its inverse preserves the completed action while adding arbitrarily many exposed prefix circles. [Arc growth](proofs/walls-growth.md) · [Literal records and cancellation](proofs/walls-record.md) · [First wall review](proofs/referee-report-walls-first.md)

At order five the pulled tests can trace any finite walk in the fivefold edge directions, including finite walks from a Penrose rhombus tiling, up to the choice of initial vertex and the specified scale and orientation. This is a statement about programmed directions. The pentagrid construction of Penrose tilings specifies the actual edge adjacency and tiling structure. [Fivefold edge walks](proofs/walls-record.md) · [de Bruijn, Algebraic theory of Penrose's non-periodic tilings](https://research.tue.nl/p/en/research-outputs/algebraic-theory-of-penroses-non-periodic-tilings-of-the-plane-i)

For a criterion in terms of completed words, count one switch when adjacent letters test opposite disks. The first disk is free, and reversing the turn direction on the same disk costs zero. Call a radius-$r$ circle *observable* at a given budget if some word within that budget is discontinuous at infinitely many points of the circle.

**Observable centres.** At order five, for every $r>0$ and every integer $m\ge0$, the centres observable with at most $2m$ switches are exactly

$$
\{\pm(-1+2P(a)):a\in A_4,\ L(a)\le2m\},
\qquad
A_4=\{a\in\mathbb Z^5:\textstyle\sum_j a_j=0\},\quad
P(a)=\sum_{j=0}^4 a_j\zeta^j,\quad L(a)=\sum_j|a_j|,
$$

where $\zeta=e^{2\pi i/5}$. The two families are disjoint. This bound permits both first disks, both turn directions and every feasible physical history. [Observable-circle proof](proofs/walls-intrinsic.md) · [Lean classification](../TDCSG/Walls/Intrinsic.lean)

The upper bound follows because each word has finitely many possible test circles and every discontinuity lies on one of them. Infinitely many points on the observed circle force equality with such a circle. Along the corresponding history, each switch of disks gives a signed unit increment to the label. If the first and target test disks differ, changing the reference centre to normalize the label costs at most one extra unit. On $A_4$ the length $L(a)$ is even, so the bound $2m+1$ reduces to $2m$.

For the lower bound, every pair of successive left and right forward runs can add a prescribed difference $e_i-e_j$ to the label of the next left test, with each run of length at most five. Decomposing $a$ into such differences takes $L(a)/2$ pairs. To make the last test observable, choose a supporting direction and order the increments so every earlier centre scores strictly below the terminal centre. The point at distance $r$ in that direction from the last centre is strictly beyond all previous test disks. The strict inequalities persist on a relatively open arc, where the completed word jumps. This construction gives the same word for every positive radius, and exchanging the disks by $z\mapsto-z$ gives the opposite family. [Run budgets and ordering](proofs/walls-path.md) · [Supporting normals](proofs/walls-normal.md) · [Visible terminal tests](proofs/walls-visible.md)

## 4. Successive golden minima in the left family

Write $P^*(a)=\sum_j a_j\zeta^{2j}$ for the internal projection and $\varphi=(1+\sqrt5)/2$, $\tau=\varphi-1$. The maps $P,P^*$ are the two complex embeddings used for the physical and internal planes. The operator $(Ta)_j=a_{j+1}+a_{j-1}$ on cyclic indices is invertible on $A_4$, with $T^{-1}=I+T$. It gives

$$
P(Ta)=\tau P(a),\qquad P^*(Ta)=-\varphi P^*(a),\qquad
5\sum_j a_j^2=2\bigl(|P(a)|^2+|P^*(a)|^2\bigr).
$$

Let $F_0=0,F_1=1$ be the Fibonacci sequence. At budgets $F_{k+2}\le m<F_{k+3}$, the closest left centres distinct from $-1$ have displacement $2|1-\zeta|\tau^k$. The ten minimizing labels are exactly $\pm T^k(e_i-e_{i+1})$. These labels have length $2F_{k+2}$. [Golden projection bound](proofs/walls-golden.md) · [Exact switch minimum](proofs/walls-switch.md)

The exclusion argument illustrates why both projections matter. Put $b=T^{-(k+1)}a$ for a competitor. Its physical norm is at most $|1-\zeta^2|$ and its internal norm is at most $5/2$, using $|P^*(a)|\le L(a)$ and $2F_{k+3}\le (5/2)\varphi^{k+1}$. Parseval gives $\sum b_j^2<4$. This is a positive even integer, so $b$ is a root $e_i-e_j$. A side of the pentagon gives the next, unaffordable level $k+1$. A diagonal gives level $k$, since applying $T$ to a diagonal gives a signed side.

![The ten nearest left centres at each of eight Fibonacci thresholds](figures/walls/02-budget.svg)

## 5. The decagon and exact bounded patches

For integers $p\ge0$ and $q>0$ put $m_k=\lfloor pF_{k+2}/q\rfloor$. Use the left family at budget $2m_k$, translate $-1$ to zero and divide displacements by $2\tau^k$. The resulting set $S_k$ eventually agrees on each fixed closed bounded disk with

$$
S_{p/q}=\{P(a): a\in A_4,\ P^*(a)\in W_{p/q}\},
\qquad
W_{p/q}=\bigcap_{j=0}^4
\{v:q|\operatorname{Re}(v\zeta^{-j})|\le p\varphi\sqrt5/2\}.
$$

For $p>0$ this is a closed regular decagon, and for $p=0$ the set is the singleton at zero. The stabilization is exact, including at the boundary of the observation disk and at internal label projections on the window boundary. The threshold on a fixed disk works for every positive radius. [Exact patches](proofs/walls-window.md) · [Decagon and boundary](proofs/walls-decagon.md) · [Visibility at every scale](proofs/walls-visible.md)

Indeed $P(a)\in S_k$ means $qL(T^ka)\le2pF_{k+2}$ because $L$ is even. For $k\ge1$, the formula $T^ka=(-1)^k(F_{k-1}a-F_kTa)$ turns this into

$$
q\sum_j |t a_j-(Ta)_j|\le2p(2+t),
\qquad t=F_{k-1}/F_k.
$$

Use the 32 sign choices to write the test as a conjunction of affine inequalities in $t$ with integer coefficients. At the irrational limit $\tau$, any equality forces both coefficients to vanish, so that inequality holds throughout the sequence. Every strict sign eventually persists. For a bounded physical patch, the internal norms of all accepted labels have a common bound, by $|P^*(T^ka)|\le L(T^ka)$ and Fibonacci growth. Parseval leaves only finitely many candidate labels. Their individual thresholds give a common threshold. The limiting sum of absolute values is $(4\varphi/\sqrt5)\max_j|\operatorname{Re}(P^*(a)\zeta^{-j})|$, giving the five strips.

![The scale-three-halves physical patch, its internal decagon and finite budget discrepancies](figures/walls/03-window.svg)

**Finite computation.** At scale $3/2$ the closed observation disk of radius eight contains 351 limiting points. Stage three already matches, stage four adds 30 points, and all stages from five onwards match. The entire tail in this disk is certified by checking a Fibonacci-ratio bracket, with exact comparisons in $\mathbb Z[\varphi]$. [Generator and fifteen plates](figures/walls/README.md) · [Plate review](proofs/referee-report-walls-plates.md)

## 6. Arithmetic of patch repetition

For positive rational $p/q$, the left limit is aperiodic and Delone, meaning it is uniformly discrete and has bounded gaps. It is Meyer as well, meaning its difference set is uniformly discrete. Repetitivity here requires that every bounded closed disk pattern return by translation with bounded gaps. A return must preserve all occupied and empty positions in that disk. [Model-set proof](proofs/walls-model.md) · [Lean theorem](../TDCSG/Walls/ModelSet.lean)

**Arithmetic criterion.** The left limit is repetitive if and only if $q$ does not divide $p$. At equality in the window test, half the sum of the absolute residuals $\tau a_j-(Ta)_j$ is an element $u+v\varphi$ of $\mathbb Z[\varphi]$. Equality therefore forces $qu=qv=p$. Conversely, at scale $h\in\mathbb Z_{>0}$ the internal projections of $h(e_i-e_{i+1})$ lie on vertices. Their five oriented physical offsets occur together at exactly one translation, zero. For each strip normal two of those vertices give opposite constraints on any return shift. All the internal components of the shift must vanish, so its label is zero. Thus an entire patch containing those points has a single occurrence. [Boundary criterion and the unique occurrence](proofs/walls-decagon.md)

At nonintegral rational scale there are no internal boundary hits. Only finitely many labels need testing in a fixed disk and a bounded internal window. All membership decisions in the patch persist under sufficiently small internal translations. The eligible physical shifts have bounded gaps, by a rounding argument followed by taking a preimage under a suitable power of $T$, which reduces internal errors while rescaling the bound on physical errors. Bounded internal norms of differences and the golden projection bound give uniform separation. A period would have all its multiples in the pattern with bounded internal projection, forcing zero internal projection and hence zero period. [Exact returns, separation and periods](proofs/walls-model.md)

![The five oriented offsets occur once at unit scale and 61 times in the displayed range at scale three halves](figures/walls/04-returns.svg)

The construction uses the cut-and-project scheme $(P,P^*)(A_4)$, a full rank lattice in the product of the two planes. The lattice assertion follows from Parseval and the two projections on the real zero-sum subspace. Injectivity in the physical plane follows from the fifth cyclotomic polynomial, and density in the internal plane follows by rescaling two independent projected roots with powers of $T^{-1}$. A polygonal window is regular in the measure-theoretic sense of having boundary of zero area, including here at integer scales. Avoidance of projected labels on the boundary is the stronger nonsingularity condition relevant to patch returns. General model-set results give the context for Meyer separation and nonsingular repetition. The divisibility test and explicit obstruction at every integral scale come from the switch window proved here. [Moody, Model sets: a survey](https://arxiv.org/abs/math/0002020) · [Baake, Lenz and Moody, Characterization of model sets by dynamical systems](https://arxiv.org/abs/math/0511648)

The cyclotomic plane and decagonal window also appear in projection models for the Tübingen triangle tiling. In that construction the centred decagon gives a singular model set, and almost every displacement of the window gives a nonsingular one. Window placement, scale, orientation and treatment of the boundary matter in identifying a specific set. Rhombic Penrose tilings have their own window and adjacency data. Our construction gives point sets of circle centres with a specified normalization. [Baake et al., Discrete tomography of planar model sets, §3.2.1(d)](https://arxiv.org/pdf/math/0609393#page=12) · [Mazáč, Patch frequencies in rhombic Penrose tilings](https://journals.iucr.org/a/issues/2023/05/00/nv5007/index.html)

## 7. Four phases of the full observable pattern

Keep the same normalization $z=(c+1)/(2\tau^k)$ and include both families at
budget $2m_k$. Write $\Omega=5e_0-(1,1,1,1,1)$. A right centre
$c=1-2P(a)$ gives $z=P(b)/5$ for $b=T^{-k}(\Omega-5a)$.
Since $T^{-1}=I+T$ triples a common residue modulo five, every
coordinate of $b$ has residue $-3^k$ modulo five. The exact finite
right budget is $L(T^kb-\Omega)\le10m_k$. [Right-layer reindexing and stabilization](proofs/walls-coset.md)

Write $G(b)=\sum_j|\tau b_j-(Tb)_j|$. The limiting right layer $D_k$
consists of those $P(b)/5$ for weight-zero $b$ with the required residue
and $qG(b)\le10p(2+\tau)$. Equality would force $2u+v=0$ for the sums
$u$ of the $b_j$ and $v$ of the $(Tb)_j$ over the positive residuals.
Modulo five, $2u+v$ equals four times the common residue times the size
of that nonempty proper index set. This is nonzero, so the right window
has no boundary labels at rational scales. The offset and budget rounding
contribute a bounded error before division by $F_k$. The strict gap in
the window test and the finite search on each bounded disk then give
eventual exact agreement with $X_k=S_{p/q}\cup D_k$, uniformly for all
positive physical radii. [Local stabilization in Lean](../TDCSG/Walls/CycleLimit.lean)

**Four uncolored limits.** For $p,q>0$, each right residue class has
points inside its window. After multiplying physical coordinates by
five, injectivity of $P$ on $A_4$ separates the four nonzero residue
classes from each other and from the left class of residue zero. Thus
distinct phases intersect in precisely $S_{p/q}$ and a single fixed
disk distinguishes all four, even in the actual finite patterns for
sufficiently large stages and different positive physical radii.
Also $X_{k+2}=-X_k$. At unit scale the real points $1,\varphi,-1,-\varphi$
distinguish the four phases in that order. The radius-six patches
contain 186, 181, 186 and 181 points, with 101 in common. [Four phases and their geometry](proofs/walls-phases.md) · [Exact plate computation](figures/walls/README.md#5-four-limits-in-one-color)

![Four uncolored limits at unit scale with one real-axis witness per phase](figures/walls/05-cycle.svg)

Each phase contains the left model set at scale $p/q$ and is contained,
after dilation by five, in the left model set at scale $5p/q$.
This gives bounded gaps and uniform separation of the phase and its
difference set. Bounded internal projection excludes nonzero periods.
At nonintegral scale, shifts by $P(a)$ with small internal projection
preserve the left window decisions in a given patch. They add $5a$ to
the right labels, preserving all four residues. The right boundary
exclusion gives a common tolerance for these shifts. Thus a relatively
dense set of shifts returns all four patches simultaneously. At integral
scale $h>0$, dilation by five sends the five oriented offsets of scale
$h$ into the unique pentagon of scale $5h$ in the left window, so only
the zero shift can return a patch containing those offsets.
[Exact return and geometry theorems](../TDCSG/Walls/CycleGeometry.lean)

The distinct phases are classified here as subsets of the fixed
normalized plane at rational scale. The results leave open the
corresponding classifications at irrational scales and along odd
switch budgets.

## 8. Which observers see repeating patches?

At stage $k$ an observer at $c$ subtracts $c$ from the observable
centers and divides by $2\tau^k$. The budget remains
$2\lfloor pF_{k+2}/q\rfloor$. For $p,q>0$, a single positive stage
shift repeats every bounded patch eventually exactly when
$c\in\mathbb Q(\zeta)$. The threshold may depend on the observation
disk and works for independently chosen positive physical radii.
The proof supplies an even period and leaves the least period open.
[Observer period theorem](proofs/walls-observer-period.md)

A point repeating at two distinct stages already forces $c$ into the
field. A uniform bounded-hit radius on every bounded family of
observers makes this criterion apply to eventual patch repetition.
In the field, clearing a denominator reduces the lift of a point to
a lattice congruence and a length inequality. The congruence is
eventually periodic on a finite residue space. On each parity each
signed length inequality has an eventually fixed decision. When the
limiting Fibonacci coefficient vanishes, the fixed observer offset
decides the boundary case. [Bounded hits and field arithmetic](proofs/walls-observer.md)

## 9. Penrose patches from four observations

At $c=9$ and unit scale, write $W_k$ for the full uncolored
observation at stage $k$. Set $A_j=W_j\cap W_{j+2}$. In every
bounded patch, $A_j$ eventually retains just the left window with
an alternating boundary decision. The right residue classes at
the two stages are disjoint. On a fixed disk the retained points
agree with a closed decagon test after adding a sufficiently small
$(-1)^j\varepsilon$ to the internal projection.
[Two-stage intersection](proofs/walls-offset.md) · [One-sided boundary rule](proofs/walls-offset-shift.md)

Let $Y(S)=\{z:z-\zeta^i\in S\text{ for every }i\}$. The five
neighbor tests intersect five translated decagons in a pentagon.
The two intersections from four consecutive observations give

$$
Y(A_k)\cup\tau Y(A_{k+1})\cup(-\tau)Y(A_k)\cup(-1)Y(A_{k+1}).
$$

On any fixed disk this expression eventually equals the patch of
the four-window Penrose model with internal test shifted by
$(-1)^k\varepsilon$, for every sufficiently small $\varepsilon>0$
and every positive physical radius. The four pentagons on weight
classes $1,2,3,4$ modulo five are $K,-\varphi K,\varphi K,-K$,
where $K$ is the convex hull of the fifth roots of unity.
[Neighbor extraction](proofs/walls-pentagon-star.md) · [Four windows](proofs/walls-penrose-window.md) · [Four-stage theorem](proofs/walls-observer-penrose.md)

For each disk one can choose a single reciprocal integer
$\varepsilon$ that realizes all sufficiently late patches, with parity
choosing its sign. At both shifts there are no label projections on
any supporting line of the four windows, so strict inequalities give
the same acceptance tests. [Nonsingular shifts](proofs/walls-penrose-generic.md)

![Rhombs recovered at observer 9 and the two parity choices at the patch boundary](figures/walls/06-penrose.svg)

Observations 12–15 give 246 vertices in the closed radius-eight
disk. Joining every four points of the form
$v,v+\zeta^i,v+\zeta^j,v+\zeta^i+\zeta^j$ for $i\ne j$ gives
65 thin and 125 thick rhombs wholly in the disk. At radius two
the two parities give 16 vertices each, with ten in common. The
unshifted closed windows give 30, of which eight occur in neither
parity. [Exact plate computation](figures/walls/README.md#6-rhombs-from-four-observations)

The four pentagons are the internal projections of the slices of
the unit five-dimensional cube at coordinate sums $1,2,3,4$.
For a nonsingular shift, the accepted labels are exactly the labels
of the open cells of an associated pentagrid. At each crossing,
two coordinates can each take two consecutive integer values,
giving the four corners of one unit rhomb. A convex potential
whose active slopes are the projected labels proves that the
dual rhombs cover the plane. [Cube slices](proofs/walls-penrose-slice.md) ·
[Pentagrid](proofs/walls-pentagrid.md) · [Coverage](proofs/walls-potential.md)

The converse also holds. Four accepted vertices of a candidate rhomb
give four open grid cells around a single crossing, so the four-corner
test recovers exactly the crossing rhombs. Distinct tiles meet along a
whole edge, at a common vertex, or have empty intersection. Tiles
meeting a disk of radius $R\ge0$ have all corners in the disk of radius
$R+4$. Agreement on this larger disk therefore transfers the tiling
to either one-sided limit and recovers its tiles meeting the smaller
disk from four sufficiently late observations. The proof gives the
unmarked rhombs and leaves their edge markings for the Penrose matching
rules open. [Four-corner test](proofs/walls-corners.md) ·
[Shared faces](proofs/walls-pentagrid-faces.md) · [Tiling](proofs/walls-tiling.md)

The odd limit contains the vertex $1$ and the even limit omits it.
The doubled real components of the physical and internal label projections
are conjugate quadratic integers in the corresponding directions. A vertex
can change its acceptance only at a tight internal window test. Conjugating
that test places the vertex on one of twenty fixed physical lines. A closed
disk of radius $R$ contains at most $40(\lfloor 2R/\delta\rfloor+1)$ differing
vertices for a fixed $\delta>0$ independent of its centre. For every $R\ge0$,
a disk of radius $R$ far enough along the positive real ray has identical
vertices and identical unmarked rhombs meeting it in the two limits.
The test at $1$ reads parity from sufficiently late observations at any
positive physical radius. The two unweighted vertex sets have the same
ball autocorrelation and diffraction by a written window count and Fourier
argument. Arrow markings require a separate test.
[Defect lines and local readout](proofs/walls-penrose-defect.md) ·
[Unweighted correlations](proofs/walls-golden-correlation.md)

Bob Hearn's observation concerns a single **interior** orbit just above
the first critical radius. With zero as a test seed, every bounded
crop of either tiling here occurs in that orbit after sufficient
golden contraction, with strict words for its edges. The exterior
observer supplies the selection rule in this section. Identifying
the seed, scale, orientation and selection rule of the original
overlay remains open.
[Interior orbit](proofs/physics-single-seed.md) ·
[Research questions](proofs/walls-next.md)

## 10. Covering radius and exposed walks

Write $s$ for the rhomb edge length. Every point of a recovered
one-sided tiling is within $s/\varphi$ of a vertex, and some point is
exactly that far from the nearest vertex. The short diagonal splits a
unit rhomb into two congruent triangles. If $d$ is the dot product
of the unit edges at an acute corner, the circumradius is
$1/\sqrt{2+2d}$. The larger value belongs to the thick rhomb, where
$d=(\varphi-1)/2$. Its circumcenter has three vertices at that
distance. The edge-to-edge geometry excludes a closer vertex of
another tile. Both one-sided tilings contain a thick rhomb, as does
every generic shift. The recovered point sets are also Delone and
Meyer and contain no infinite arithmetic progression with nonzero step.
[Covering upper bound](proofs/walls-rhomb-radius.md) ·
[Sharp hole](proofs/walls-rhomb-hole.md) ·
[Separation and aperiodicity](proofs/walls-penrose-periods.md) ·
[Penrose rhomb geometry](https://tilings.math.uni-bielefeld.de/substitution/penrose-rhomb/)

![The sharp covering by vertex disks and a thick rhomb attaining the bound](figures/walls/08-covering.svg)

Keep only the vertices of weights two and three. Their covering
radius is $s$. At each crossing both intermediate corners belong
to these levels and cover the entire rhomb with disks of radius $s$.
An explicit hole has five neighbors at distance $s$ and none closer.
At generic shifts, two such vertices inside the unit-scale radius-$B$
disk can be joined by unit edges within radius $B+12$, using only the
middle levels. The proof replaces every two-edge visit to an outer
level by a walk of at most four edges.
[Middle-level covering](proofs/walls-deep-cover.md) ·
[Bounded walks](proofs/walls-deep-detour.md)

For the disk model the ordered test centers have edge length two in
source coordinates. The factor of two is the separation of the
original disk centers. The full vertex set then has covering radius
$2/\varphi$. The fivefold interior TDCSG group at this numerical radius
is finite, since $2/\varphi<\sqrt{3+\varphi}$. This compares the
covering geometry to the interior model’s critical radius.
[Scale and finiteness](proofs/walls-rhomb-hole.md)

In either one-sided tiling at scale two,
every middle-level site has a contact strictly outside all other
middle-level disks exactly for $0<r<2/\varphi$. At least one site
has such a contact exactly for $0<r<2$. The first bound also gives
the sharp universal threshold for the final contact of every
simple middle-level walk. A walk of 18 sites visits all five
unit neighbors of its final site. Their disks cover the final
contact circle at equality and at every larger radius.
[Exposure thresholds](proofs/walls-deep-cover.md) ·
[Sharp walk](proofs/walls-deep-ring.md)

![A simple 18-site walk, a clear terminal contact below the threshold, and terminal-circle coverage at equality](figures/walls/07-deep-ring.svg)

Every simple middle-level walk at a generic shift compiles into a
finite exterior word with one switch per edge. Below $2/\varphi$,
the final contact and each noninitial contact give an open arc of
discontinuities of the same completed word. For the 18-site walk,
a single word with 17 switches gives arcs on all 18 circles
throughout this strict range. At and above the threshold the
obstruction applies to final contact reached through a strictly
active prefix with those ordered ring tests. Other activation
histories can move the test centers.
[Word construction](proofs/walls-deep-program.md) ·
[Persistence through the suffix](proofs/walls-deep-persistent.md)

## 11. Folding the plane into the two disks

The middle levels give a way back from the exterior construction to
the **interior** model. From here on a disk turn rotates its **closed**
disk and fixes the exterior. Write $D_r$ for the union of the two closed
disks and $G_r$ for the group generated by these fivefold turns. For
either one-sided tiling, choose a middle-level label $a$ with
$|x-2P(a)|\le r$. Its weight decides which disk receives the point.
The address $a$ specifies the translation

$$
f_a(x)=x-2P(a)+d_a,\qquad d_a=2\operatorname{wt}(a)-5\in\{-1,1\}.
$$

Every point of $D_r$ has a preimage, using just one address per layer.
Every point of the plane has an address exactly when $r\ge2$.
Retaining the address gives the inverse $y\mapsto y-d_a+2P(a)$.
The address set is countable. **No finite tag suffices**, even with
arbitrary choices of both address and tag at every point. On the
doubled middle-level vertices, the displacements from the selected
centres lie in a bounded part of a uniformly separated difference
set. There are only finitely many folded values on these infinitely
many vertices. Some value and tag must recur infinitely often.
[Charts and loss](proofs/walls-folding.md)

Set $S=2\sqrt{4-\sqrt5}$, the necklace radius. For $r\ge S$ and
any two valid addressed points,

$$
f_b(y)\in G_r f_a(x)
\quad\Longleftrightarrow\quad y-5\in G_5^{\rm aff}(x-5),
$$

where $G_5^{\rm aff}$ denotes the unrestricted group of Section 1.
Indeed $f_a(x)-(x-5)=2\sum_j a_j(1-\zeta^j)$ is an unrestricted
translation vector. A prescribed unrestricted motion between shifted
points, with the two changes of chart, admits a word valid at the
folded input with that same unrestricted affine action. For $r>0$,
even one valid source tested against **all** valid targets detects
this threshold. [Affine orbit test](../TDCSG/Walls/FoldingOrbit.lean)

## 12. What survives erasing an address?

There is an important distinction between recovering an arbitrary
point and recovering a state deliberately encoded across several
points. Use three registers with five possible values each. For
logical amplitudes $x_j$, encode the state as

$$
\frac{1}{\sqrt5}\sum_{j,i\in\mathbb Z/5}x_j\,|i,i+j,i+2j\rangle.
$$

Any pair of entries determines $j,i$, and each single entry at fixed
$j$ runs through all five values once. When the location of one lost
register is known, relabel the surviving pair by $j$ and the lost
value. Summing over that value recovers every entry of $xy^*$ for
arbitrary inputs $x,y$, including the off-diagonal entries that
record relative phases. A normalized input leaves the lost register
maximally mixed, with matrix $I/5$.
[Three-register proof](proofs/walls-fold-code.md) ·
[Cleve, Gottesman and Lo, How to share a quantum secret](https://arxiv.org/abs/quant-ph/9901025)

For a geometric realization take $h=(3,1,-2,-2,1)$ and the five addresses
$h+e_a$. Place the basis triple $(a,b,c)$ at
$2P(h+e_a)+u(b,c)$. With representatives $0,\ldots,4$ for the symbols,
either choice below gives 125 distinct locations. For $r\ge1/2$ the
indicated charts send them to 25 points $-1+u(b,c)$ in the left disk.
The encoding uses 25 of the 125 triples. Address erasure means summing
the diagonal address blocks of the density matrix, retaining both
indices of the surviving matrix.

* **Direction and radius.** With $u(b,c)=\zeta^b(c+1)/10$, a left
  turn cycles all directions at each radius. The full folded matrix
  recovers the state. Tracing out direction too leaves $I/5$ for
  every normalized input. Separately, every orbit-invariant event in
  a position measurement has input-independent probability.
* **Radius alone.** With $u(b,c)=(5b+c+1)/50$, the 25 points belong to
  distinct actual disk orbits. An orbit relation would make the five
  coordinates of $m e_0-n e_d$ equal modulo 100 for two numerators
  $m,n$ and a phase $d$. A coordinate outside $\{0,d\}$ forces the
  common residue to be zero, hence $d=0$ and $m=n$. Relabelling the
  two matrix indices by these orbits preserves exact recovery. A
  classical measurement instead gives each label for logical symbol
  $j$ probability $|x_j|^2/5$. It loses the relative phases.

![The five address patches and two ways to store the surviving pair in the left disk](figures/walls/09-fold-code.svg)

This use of orbit labels assumes coherent access to a matrix in a
basis indexed by 25 chosen orbits. At $r\ge S$ the closure of each
orbit is all of $D_r$. No positive coordinate tolerance can distinguish
arbitrary members of different orbits. The spacing of the selected
representatives alone gives no such guarantee.
[Radial proof and limitations](proofs/walls-fold-radial.md)

## 13. When the disk word is unknown

The threshold $S$ has two different effects on information. Above
and including it, folded images from overlapping charts agree in
orbit. Stable readout and correction of arbitrary disk permutations
on a point code are possible strictly below it.

| Property | Radii for $r>0$ |
| --- | --- |
| Valid address everywhere | $r\ge2$ |
| Valid address everywhere and orbit agreement on every overlap | $r\ge S$ |
| Nonconstant 1-Lipschitz invariant on $D_r$ | $r<S$ |
| Point code in $D_r$ for any prescribed finite alphabet of size at least two, correcting all disk words | $r<S$ |

**Two charts suffice to detect disagreement.** For $2\le r<S$, take
$a=h+e_3$, $b=h+e_2$ and $p=\mathrm i\tan(\pi/5)$. At
$x=2P(a)+1+p$, both charts are valid. Their values are $p$ and
$-\sqrt5\,p$. The first has a finite orbit made of two pentagons
sharing two vertices. The second has squared distance $26-10\sqrt5$
from each centre and misses both pentagons. At equality $r=S$ the
affine orbit test already ensures agreement.
[Overlap proof](proofs/walls-fold-overlap.md)

![One point in two left charts, with one image on the necklace and one off both pentagons](figures/walls/10-fold-overlap.svg)

**Stable classical readout.** A 1-Lipschitz function changes by at most
the displacement of its input. Below $S$, choose a slightly larger
radius $t$ with a finite orbit $O$ meeting the open left disk at
radius $r$. Then $\min(t-r,\operatorname{dist}(z,O))$ is 1-Lipschitz
and invariant under $G_r$. Nearby reference points turn with the
input in the larger disk. Along a short segment this function reads
the displacement exactly. Any finite alphabet can be spaced along
that segment with a positive error tolerance around every orbit
image. The tolerance can depend on the radius and alphabet size.
At $r\ge S$, density forces every continuous invariant to be constant
on $D_r$. [Stable readout](proofs/walls-fold-stable.md)

**Unknown permutation errors.** Give each logical basis symbol $i$
one orthogonal point state at $P_i\in D_r$. The Knill–Laflamme
equations require that for all $g,h\in G_r$,

$$
\mathbf1_{gP_i=hP_j}=\alpha(g,h)\,\mathbf1_{i=j}.
$$

Off the diagonal this requires disjoint orbits. On the diagonal it
requires equal stabilizers, the subgroups fixing the points, since
$gP_i=hP_i$ means $h^{-1}g$ fixes $P_i$. These conditions let us
label each reached point $gP_i$ by $(i,gP_0)$. The second entry,
called the *syndrome*, records the effect of the error independently
of the logical symbol. Discarding it recovers the logical state.
A finite coherent sum of errors similarly factors into a logical
amplitude and a syndrome amplitude. The unnormalized density matrix
acquires the squared norm of the syndrome as a scalar.
[Equations and decoder](proofs/walls-fold-knill-laflamme.md)

Below $S$ a finite orbit avoids both boundaries. A short segment
offset from one of its vertices supplies as many points as needed.
Every word acts rigidly near the vertex on the same small ball.
Lengths of positive offsets distinguish their orbits, and agreement
at one offset forces agreement throughout the segment. At $r\ge S$
equal stabilizers force equal points on $D_r$, excluding every such
code of dimension at least two. The obstruction concerns one point
per logical basis vector. Codes whose basis vectors are themselves
superpositions in a single register obey a finite-support bound.
[Common syndrome](proofs/walls-fold-syndrome.md) ·
[Stabilizers](proofs/walls-fold-stabilizer.md) ·
[Finite-support bound](#finite-support-for-superposed-codewords)

## 14. Erasing an address and applying an unknown disk word

At every $0<r<S$, the three-register code of Section 12 admits a
placement that corrects both errors together. The location of the
erasure is known. Its value $i$ is lost, and the unknown permutation
$g_i$ may depend on that value. Choose 25 points $P_s$ on the
common-syndrome segment in the open left disk. Place the five copies
at the weight-two addresses in the Penrose charts. The resulting 125
bulk sites are distinct and the prescribed charts are valid on every
tiling side.

For a surviving pair $s(i,j)=(i+j,i+2j)$ modulo five, the conditional
error on logical symbol $j$ is $E_{i,g}|j\rangle=|gP_{s(i,j)}\rangle/\sqrt5$.
The combined Knill–Laflamme equations are

$$
\langle E_{i,g}j,E_{d,h}k\rangle
=\tfrac15\,\mathbf1_{i=d}\,\mathbf1_{gP_0=hP_0}\,\mathbf1_{j=k}.
$$

Tracing out the disk syndrome restores the address-erased matrix on
pairs. The address decoder then recovers every entry of the logical
outer product. The same decoder works for any choice of the five
permutations $g_i$. At $r\ge S$, fixing one lost address gives the
point-code obstruction of Section 13, even when the surviving sites
can be placed anywhere in $D_r$. The obstruction also applies to
any code with a nonzero conditional branch that sends each logical
basis state to a scalar multiple of one point state. More general
conditional superpositions in one surviving register remain open.
[Joint equations and physical decoding](proofs/walls-joint.md)

## 15. Codes for finite families of errors

Fix finitely many actual permutations generated by the interior
disk turns. Every nonempty open ball contains an open subball on
which each pair of errors either agrees everywhere or has disjoint
images. Each generator and inverse agrees locally with an isometry
away from its test circle. To compose two such maps, choose the ball
for the second map in the first ball's isometric image and pull it
back. For any pair of errors, shrink around a point where their
images differ if one exists. Finitely many such refinements suffice.

The sites of the subball satisfy the point-code equations, with the
same syndrome across all sites. In the point basis indexed by plane
coordinates, the subball gives continuum many orthogonal sites. In
particular, at every positive radius and any finite word-length
budget, there are arbitrarily large finite alphabets in $D_r$ obeying
the equations for all words within the budget. The length counts
both generators and their inverses. The argument supplies an open
subball for each family. The radius and the separation of selected
error images can depend on that family.
[Finite error families and word balls](proofs/walls-finite-errors.md)

## 16. A uniform finite set of fixed-point tests

At fivefold order and $r\ge S$, for every $\varepsilon>0$ there is a
finite set of disk permutations such that two points of $D_r$ with
the same fixed-point answers for every permutation in the set have
distance less than $\varepsilon$. The tests record only whether a
specified permutation fixes the input. The same set works throughout
the closed disk union, including at $r=S$. Fixed-point answers can
jump at disk boundaries. Below $S$ there are
distinct points with equal stabilizers. At a tolerance equal to their
distance, even testing all group elements fails to certify a distance
strictly below the tolerance.

A compactness argument first moves a varying input to a limit in the
open union, avoiding the eight exceptional necklace points at equality.
It keeps track of both the limiting position and the slope of each
affine branch. If such access failed, changes between disks could occur
only at the prescribed finite exceptional set or at intersections of the
two boundary circles. The finitely many resulting rotation cycles and
slopes would enclose an actual finite orbit. This contradicts the
infinite-orbit theorem. More generally, for equal orders on a nonempty
closed disk union, infinite orbits everywhere are equivalent to having
a finite family of moves that takes every input a uniform positive
distance inside a disk and away from any prescribed finite set.

If two limiting inputs differ, a dense unrestricted translation can
send the first into the open union and the second outside the closed
union. Strict endpoint realization gives a word acting by that
translation with slack at the first limit. Matching fixed-point tests
force both varying trajectories to follow the same rigid steps along
this word, yielding a contradiction. For eventually constant pairs,
the equality-of-stabilizers theorem gives the conclusion directly.
Applying this argument to families of pairs indexed by finite sets of
tests gives the uniform finite set.

Each finite test set fits inside some word-length budget. The
point-code equations with the identity error force every pair of
code sites to agree on those tests. Thus at $r\ge S$, for every
$\varepsilon>0$ there is a budget after which the diameter of any
correctable point alphabet in $D_r$ is less than $\varepsilon$.
The budget works for all alphabet sizes. Below $S$ a fixed two-site
code of positive diameter works for every budget. The proof gives
existence of a budget as a function of the tolerance.
[Strict separator](proofs/walls-uniform-separation.md) ·
[Uniform access and finite tests](proofs/walls-uniform-access.md)

### Locating a seed with one returning word

A signed turn supplies one bit of a different kind. It records
membership in the current closed disk, including its centre even
though the point stays fixed there. Read the next bit at the actual
image. At fivefold order and positive radius, one predetermined word
per tolerance can locate every seed in the closed union and return
every point of the plane to its starting position exactly when
$r\ge S$. Below $S$ an open ball gives identical records for all
words. At any common order, every fixed $N$-letter word leaves a
closed ball of radius $r/(4N+2)$ indistinguishable. Lean also proves
that a local estimate on the number of differing bits extends to the
whole union at linear cost by repeating a coarse schedule and trying
every route.
[Threshold](../TDCSG/Walls/Scan.lean) ·
[Area bound](../TDCSG/Walls/ScanArea.lean) ·
[Hamming distance](../TDCSG/Walls/ScanLift.lean)

The [written constructions](proofs/walls-scan.md) at fivefold $r\ge S$
use $O(N)$ turns. Two rim crossings sampled on a Fibonacci grid give
error $O((t+1)/N)$ after $t$ substitutions in the raw observations.
A protected running parity gives $O(1/N)$ error under a small fixed
fraction of output substitutions. Choosing comparisons adaptively
gives $O(N^{-4/3})$ error under a small fixed fraction of raw bit
substitutions. These guarantees require reliable motion and, where
used, reliable memory and controls.
[Independent review](proofs/referee-report-scan-annulus.md)

## 17. Unique invariant probability and ergodicity

For the interior fivefold action at $r>0$, write $D_r$ for the closed
disk union, $\lambda$ for planar area and $P_r$ for normalized area on
$D_r$. Each disk turn preserves area by rotating one Borel piece and
fixing its complement. The closed union is invariant, so $P_r$ is
invariant. It is the unique invariant Borel probability carried by
$D_r$ exactly when $r\ge S=2\sqrt{4-\sqrt5}$. The action of the full
group on $(D_r,P_r)$ is ergodic in the same range. This means that
every Borel set invariant up to area zero under each word has
probability zero or one. [Probability and ergodicity](proofs/walls-measure-transport.md)

At $r\ge S$, the interior endpoint theorem realizes every unrestricted
word translation between two points in $D_r$. To translate a Borel set
with both endpoints in $D_r$, partition it according to the first word
in a countable enumeration realizing the translation at each point.
Each piece preserves mass, and the translated pieces are disjoint.
The resulting dense family of translations extends to every local
translation inside the open union by regularity of finite Borel
measures. Integrating the equality for translated intersections gives
a common ratio of mass to area on Borel subsets of the open union.
A finite cover by translated boundary
patches then gives zero boundary mass. Thus every finite invariant
measure $\mu$ carried by $D_r$ satisfies

$$
\mu=\frac{\mu(\mathbb C)}{\lambda(D_r)}\,\lambda|_{D_r}.
$$

Conditioning $P_r$ on any positive-measure invariant set preserves
invariance, so uniqueness gives ergodicity. For $0<r<S$, strict
sublevel sets of the stable readout from Section 13 have intermediate
probabilities and yield an interval of distinct invariant probabilities
by conditioning. Each is absolutely continuous with respect to area.
The condition of being carried by $D_r$ matters because every exterior
point is fixed. [Local area uniqueness and the boundary](proofs/walls-local-haar.md)

### Weak mixing at the same threshold

For $r>0$, weak mixing holds exactly when $r\ge S$. In spectral terms,
every finite-dimensional subspace of complex $L^2(P_r)$ invariant under
pullback by all disk words consists of almost everywhere constant
functions in that range. The same equivalence holds in every complex $L^p(P_r)$.
Below $S$ a sublevel set as above gives a nonconstant invariant indicator.

To see the constraint at $r\ge S$, collect representatives of a basis
in a vector $F$. Each generator acts on $F$ by a fixed matrix almost
everywhere. Remove a null set and all its translates so that the equations
hold on an invariant set. Extend $F$ by zero elsewhere. Each generator
fixes an open patch in the other disk. On this patch all values of $F$
lie in the fixed subspace of its matrix. Strict turns propagate the
constraint across the open union with the eight necklace points removed.
The omitted points and the boundary have area zero. Ergodicity now
forces $F$ to be almost everywhere constant.
[Propagation and weak mixing](proofs/walls-weak-mixing.md) ·
[Independent checks](proofs/referee-report-weak-mixing.md)

## 18. Almost invariant waves and the spectral gap

For every $r>0$ and every constant $C$, there is a continuous complex
function $f$ with mean zero on $D_r$ such that

$$
\int_{D_r}|f|^2\,d\lambda >
C \int_{D_r}\left(|f(Az)-f(z)|^2+|f(Bz)-f(z)|^2\right)\,d\lambda(z),
$$

where $A,B$ are the interior fivefold turns. At $r\ge S$, ergodicity
makes the constants the only invariant $L^2$ functions. The failure
of this Poincaré inequality in that range means the group action
has no spectral gap on $L^2(D_r,P_r)$.

Take $F_n$ to be the $n$th Fibonacci number, put $k_n=2F_n$, and write
$\psi=1-\varphi$. The mode

$$
W_n(z)=\sum_{j=0}^4 e^{2\pi i\operatorname{Re}(k_n\zeta^j z)}
$$

is invariant under rotation about zero, which permutes the five terms.
The identity $F_{n+1}-\varphi F_n=\psi^n$ places every phase at each
disk centre within $|\psi|^n$ of an integer number of turns. Conjugating
the origin rotation by the centre translations gives a bound of
$20\pi|\psi|^n$ for each generator defect, uniformly over all plane
points and radii. Off its disk the generator acts as the identity.

On $D_r$ the Riemann–Lebesgue lemma makes the integral of $W_n$ tend to
zero. Of the 25 terms in $|W_n|^2$, the five diagonal terms integrate
to $5\lambda(D_r)$ and all other integrals tend to zero. Subtracting
the area mean gives continuous functions of integral zero whose squared
norms still approach $5\lambda(D_r)>0$. The squared generator defects
have integrals tending to zero. The construction controls both generators
and hence any fixed finite family of words by summing the uniform bound
along each word. These almost invariant waves coexist with weak mixing.
[Mode construction and proof](proofs/walls-golden-modes.md) ·
[High-frequency integrals](proofs/walls-wave-integrals.md)

### How closely can short words average a signal?

Consider the full area $L^2$ space, allowing a finite-dimensional detector
at each point. Compose and add disk pullbacks and bounded measurable
detector fields, then take operator norm limits. Every resulting operator
$T$ satisfies $\|T+K\|\ge\|T\|$ for every compact $K$. Indeed multiplication
by $W_n$ asymptotically commutes with $T$, takes each vector weakly to
zero and multiplies its norm in the limit by $\sqrt5$. Lean proves this
fivefold bound at every radius. A nonzero finite-rank orthogonal projector
has distance exactly $1/2$ from the algebra. Its distance to each contraction
in the algebra fixing its range pointwise is one.

For scalar signals and $r\ge S$, a different error measure gives convergence.
Charge the maximum length $L$ of a word transferring values between points.
The best error in approximating the area mean on
$\|f\|_\infty+\operatorname{Lip}(f)\le1$ has order $1/L$ in every
$L^p(P_r)$, $1\le p\le\infty$. A positive part of $\Re W_n$ cannot reach
a negative patch at the chosen depth. For the matching upper bound,
finite routes lead into a translation patch where two irrational rotations
supply grids for averaging. These projections converge strongly while
their operator norm distance from averaging stays one. Below $S$ a
positive error persists at every depth. The rates and the general
finite-rotation argument are written proofs.
[Spatial propagation](proofs/walls-spin-propagation.md) ·
[Independent review](proofs/referee-report-spin-compression.md)

### How many turns approach a quarter?

Let $m_r(\varepsilon)$ be the least length of a signed word in the interior
fivefold action that moves zero to distance strictly less than $\varepsilon$
from $1/4$. Every letter counts, including inverses and idle turns. With closed
disk tests,

$$
\frac{1}{36}\le \varepsilon m_r(\varepsilon)\le 44\sqrt5,
\qquad 0<\varepsilon\le\frac14,\qquad r\ge\sqrt{24-11\varphi}.
$$

The certified radius is below $5/2$ and hence below the necklace radius $S$.
At tolerance $1/4$ the empty word lands on the boundary of the target ball.
The lower bound applies to any word reaching the open target ball at any
radius.

When $F_n$ is odd, the real-axis wave is antipodal at zero and a quarter.
Select $n$ so the phase stays close to its value at the quarter throughout
the target ball. The uniform defect bound then charges a cost proportional
to $1/\varepsilon$. A stronger constant follows from the affine lattice.
For every endpoint $z$ reached from zero in $L$ letters, $4\operatorname{Re}z-1$
has odd algebraic norm, and its conjugate has absolute value at most $8L+1$.
This gives $1\le4|z-1/4|(8L+1)$ and excludes an exact hit.

Two seed words and their reflections translate along the interval
$[-(3\varphi-4),3\varphi-4]$ by steps of lengths $t$ and $t/\varphi$,
where $t=(5-\sqrt5)/\varphi^2$. The exact certificates include rim contacts.
Successive differences yield shorter steps on the same interval. Greedy
refinement gives the same upper bound for approaching any target in that
interval from any starting point in it. For each pair and tolerance, one
word works at every certified radius.
[Proof and constants](proofs/walls-golden-cost.md) ·
[Seed words](proofs/walls-golden-seed.md) ·
[Independent review](proofs/referee-report-walls-golden-cost.md)

## 19. Penrose edge words in one disk orbit

The closed disks now carry the rotations as in Sections 11–18. Put
$R=\sqrt{3+\varphi}$, $\tau=\varphi-1$, $E=\zeta-\zeta^2$ for
$\zeta=e^{2\pi i/5}$, and write $P$ and $I$ for the physical and internal
projections of an integer label. The kernels of $P$ and $I$ both consist
of constant labels, since doubling the indices sends one projection to
the other. Thus the internal coordinate determines the physical vertex.
Each vertex has a unique lift of weight 1, 2, 3 or 4, and the internal
coordinates of both one-sided sets have norm at most three.
[Vertex code](proofs/walls-star-code.md#why-the-internal-coordinate-retains-every-vertex)

For either side and any real radius $r$, there exist $c,d\in\mathbb C$,
$d\ne0$, and an integer $B$ such that every directed basis edge
$a\to a+e_j$ can be carried by at most $B$ turns from $c+dI(a)$ to
$c+dI(a+e_j)$ **exactly when $r>R$**. The bound is common to all edges.
Each edge can select a word using its full source and direction. Inverting
a word realizes the reverse edge with the same bound.
[Sharp threshold](proofs/walls-star-walk.md)

Above $R$, the constructive result gives one radius $s<r$ and one tolerance
$\rho>0$. For every sufficiently large $n$ the map
$$
 C_n(P(a))=-E+2E\tau^n I(a)
$$
injects each side into the orbit of $-E$ at radius $s$. For a common offset
$\|u\|\le\rho$, all the points $C_n(P(a))+u$ lie in the orbit of $-E+u$.
For each signed direction there is a single translating word, valid at
every source of either side and throughout this offset ball. The choices
of $s$ and $\rho$ are common to all sufficiently deep deflations. Words
may depend on the depth. At $r=11/5$, depth 16 and tolerance $1/100$
suffice. Here $R<11/5<S=2\sqrt{4-\sqrt5}$, so a finite necklace orbit
coexists with an orbit carrying the whole graph. At $r\ge S$ another
encoding, $2E\tau^{16}I(a)$, works in the orbit of zero. Its finite edge menu
allows the choice of word to depend on the source and offset.
[Uniform words and the two seeds](proofs/walls-star-code.md#a-fixed-disk-word-for-every-occurrence-of-a-direction)

For the converse, the internal starts of each positive basis edge are
dense in the open lens where both endpoints have norm less than $5/4$.
A uniform length bound gives finitely many words. Along an actual
trajectory one can delete the inactive letters. An unrestricted affine
word whose action differs from the requested translation can agree with
it at at most one point. The remaining words have closed validity domains
formed by intersecting equal-radius test disks. Where these domains cover
an open set, failure of strict validity forces two distinct test circles
to meet. Indeed, if every word valid near a boundary point used the same
tight test disk, it could not cover points just outside that disk. The
possible single-point agreements and circle intersections together give a
finite exceptional set. Compactness then gives a common smaller radius
for the steps on any compact patch avoiding the exceptions in the internal
disk of radius $6/5$.
[Strictness off a finite set](proofs/walls-star-finite.md)

Two horizontal segments in that disk can be shifted together to miss
any finite set. Starting on the first segment, apply $+e_0$ when the real
phase is nonpositive. For positive phase apply $-e_2,-e_3$, using the second
segment between those steps. The real phase stays in $[-1,1]$ while the
real physical projection increases by $1$ or $\varphi$ at every completed
move. Thus the patch forces an infinite orbit at the common smaller radius
$s$. The fivefold finiteness theorem gives $R\le s<r$. An injection of the
vertex set into a single orbit at some $s<r$ already requires $r>R$ without
any edge condition. At the stated radius $r=R$, the orbit of zero is infinite
and can hold an injection of the countable vertex set. Section 21 excludes
a uniform edge bound at equality for every such injection.
[Compact walk](proofs/walls-star-walk.md) ·
[Critical orbit of zero](../TDCSG/CriticalRadius/Five.lean)

### The complete orbit seen in the other plane

The Penrose test prescribes the edges to seek. We can also start with
a single orbit, keep **every** point and ask what patterns it supplies.
Fix $r>R$ and a seed $x$ of infinite closed orbit. Write $T(y)$ for
the first radius at which $y$ has infinite orbit. For each rotation
index $i=0,\ldots,4$ take every integral label $a$ of weight zero and
use the physical endpoint
$$
p_i(a)=\zeta^i(x+1)-1+2P(a).
$$
Keep $I(a)$ exactly when $T(p_i(a))\le r$. The five lists of retained
physical endpoints together give [the entire orbit](proofs/walls-star-model.md).
The internal points form five aperiodic Meyer sets. Each has bounded
gaps, and even the differences between its points are uniformly separated.
This recipe uses neither a word-length cutoff nor a choice of tile edges.

A contact is a label for which $T(p_i(a))=r$. There are finitely
many per chart. The following [test for repetition](../TDCSG/Walls/StarModelRepetition.lean)
uses only those labels. Can arbitrarily small translations move
**all** their physical endpoints at once to $T<r$? If so, every
bounded patch, including the empty spaces between its points,
[recurs with bounded gaps](../TDCSG/Walls/StarModelTransfer.lean)
in every chart of every infinite seed at that radius. If the test
fails, some finite pattern of occupied sites occurs just once in the
source and is absent from every repetitive chart at that radius.

At $r=4$, the seed $5$ in chart zero gives a
[two-point witness](../scripts/walls/StarModel.lean). An internal pair
$t,t-5$ occurs precisely at $t=0$. Its endpoints in the physical
plane have separation ten. The only way to achieve that displacement
in the disk union is to use the opposite tips $5,-5$. At the same
radius there are seeds with all five charts repetitive. Which
observations reproduce the tiling in Hearn's image remains open.

### The radii where repetition fails

Call $r>R$ exceptional if at least one chart of one infinite orbit
fails to repeat. For a finite nonempty set $A$ of weight-zero labels,
ask where the prescribed internal sites $I(a)$ can first occur
together, allowing translation. Their threshold is
$$
m(A)=\min_{p\in\mathbb C}\max_{a\in A}T(p+2P(a)).
$$
[The exceptional radii](proofs/walls-star-exception.md) are
**exactly** these minima above $R$. Below a minimum the pattern
cannot occur. Suppose $m(A)>R$. At $m(A)$ each occurrence needs
a contact, so each chart contains only finitely many occurrences
and some chart contains at least one. At any $r>m(A)$ a strict
placement gives bounded gaps in every eligible chart.
The endpoint matters. At $R$ the [zero-seed test](../scripts/reviews/StarInverseReview.lean)
exhibits infinitely many threshold contacts in one chart.

Every exceptional chart has $x,r^2\in\mathbb Q(\zeta)$.
To see the arithmetic restriction, choose finite disk tests that
certify the minimizing placement. Their pulled-back centres have
smallest enclosing radius $r$. The contact equations determine
the centre and squared radius [in the rotation field](../TDCSG/Walls/StarExceptionField.lean).
The exceptional pairs $(r,x)$ therefore form a countable set.
The same dense set of seeds outside the field works for all radii
at which those seeds have infinite orbit and $r>R$.

Nevertheless, the exceptional radii are **dense** in $(R,\infty)$,
even using [just two sites](../TDCSG/Walls/StarException.lean).
Choose any two radii in that interval. At the larger radius two
strictly accepted points can be farther apart than the diameter
of the smaller window. Perturb their displacement slightly to
$2P(a)$, retaining both inequalities. The first placement of the
pair then falls strictly between the chosen radii.

### Recognizing the exceptional orbits

At any **fixed** $r>R$, only [finitely many physical orbits](../TDCSG/Walls/StarExceptionalOrbit.lean)
have a nonrepetitive chart. There are also only finitely many such
charts up to translation. A minimizing placement has two distinct
contact centres. Their half-difference is bounded in the physical
plane by $r$ and in the internal plane by its conjugate radius.
In the two embeddings together these [simultaneous bounds](../TDCSG/Walls/StarExceptionalOrbitContacts.lean)
leave only finitely many possibilities after recentering.

There is a finite list of patterns of occupied sites. A chart fails to
repeat exactly when it contains one of them. Each pattern has a unique
possible physical placement. To get uniqueness, start with a minimizing
pattern and add a site to exclude each competing placement. One hit
then determines the whole chart relative to that hit and identifies
the physical orbit. The list can depend on the radius, and this test
does not bound where one must look for a hit.

[At four](../TDCSG/Walls/StarExceptionalOrbitFour.lean) a single test
suffices. Look for two occupied internal sites $t$ and $t-5$.
Every chart of the orbit of the physical point $5$ contains this
pair. Every chart of every other infinite orbit is repetitive and
omits the pair. The [arithmetic sieve](../TDCSG/Walls/StarExceptionalOrbitFourArithmetic.lean)
restricts the possible contact offsets to ten directions. Shifting
the labels reduces them to the four physical points $\pm5,\pm3$.
At $\pm3$ the contacts can move together to the strict side.
Only the two tips survive.

**Can frequency detect this exception?** At radius four the tip pair
occurs exactly once in chart zero at seed $5$. Its limiting frequency
is zero. In fact all finite patterns, even those prescribing vacancies,
have the same frequencies on this chart as on any repetitive chart at
four. A single observation can supply information missing from the
whole family of frequency tables.

For each fixed $r>R$, count occurrences with an occupied anchor inside
a large disk and divide by the number of occupied sites inside it.
Check all the specified offsets, including those outside the disk.
The [limit](proofs/walls-patch-frequency.md) is the area of the allowed
physical placements divided by the area of the full window. Convergence
is uniform over eligible seeds, chart indices and disk centers.
For occupied offsets alone, the limit is positive exactly when the
pattern fits at some smaller radius. Between any two radii above $R$
there is a two-site placement minimum. Thus **which calibrated pairs
have positive frequency determines the radius**, even without the
values of those frequencies.

### Every pair repeats and one triangle occurs just once

There is an exceptional radius that **no pair can detect** by
its first placement. Put
$$
r=\frac{18+\varphi}{4},\qquad x=-1-r,\qquad v=2(\zeta-\zeta^4).
$$
In chart zero the three physical offsets $0,10+v,10-v$ have
[a unique placement](proofs/walls-star-triangle.md). The first
point sits on the far left tip. The other two touch the right
circle. Indeed any possible base $p$ has $\Re p\ge -1-r$, and the
average of the last two squared distance tests gives
$$
(\Re p+9)^2+(\Im p)^2\le(8-r)^2 .
$$
So $p=x$. The associated three internal sites occur only at their
original translation.

To see why this test needs three sites, consider an arbitrary
two-site minimum above the necklace radius. The sublevel is the
disk union. Placing the pair symmetrically about the two assigned
centres shows that its squared minimum is
[an algebraic integer](../TDCSG/Walls/StarTrianglePair.lean).
But for $q=r^2$ one has $687q-16q^2=116281/16$, a rational
noninteger. This rules out every pair. At this radius any two
occupied sites have copies with bounded gaps in every eligible
chart. [Three sites are necessary and sufficient](../scripts/walls/StarTriangle.lean)
to witness this particular threshold.

The [paired diagrams](proofs/inverse-plates.md) compare the unique
pair at four with this triangle. Even [all directed displacements](../scripts/reviews/StarInverseReview.lean)
can agree with those of a repetitive chart missing the triangle.
The [inverse problem](proofs/inverse-synthesis.md) explains what
survives if we also forget directions.

### Reading the radius without labels or directions

Retain only the **set of squared distances** in one internal
chart of an infinite orbit. Discard multiplicities, directions,
label coordinates, the seed and the rotation index. In the units
of $I$, this record [determines the radius](../TDCSG/Walls/StarMeter.lean),
including at $R$. It need not decide whether the chart is
repetitive. At the triangle radius every chart has the very same
distance set, including those missing the exceptional triangle.
At four, squared distance $25$ distinguishes the chart of the two
tips from every repetitive chart. [Both tests](../scripts/walls/StarMeter.lean)
use the full distance set. If we keep only distances whose starting
sites have bounded gaps, strict inclusion of these sets agrees
exactly with strict radius order for $r>R$.

A quantitative version works on a finite crop. Suppose a nonempty
bounded list or set of real readings is within Hausdorff distance
$\epsilon$ of the squared distances of each of two nonempty crops
of radius $N\ge1$. This means every reading has a match to that
precision in each crop, and conversely, with the distance understood
as an infimum. The crop centres can differ. For candidate disk
radii $r,s$, there is a universal $C>0$ such that
$$
2\epsilon(1+\max(r,s))^2<5\quad\Longrightarrow\quad
|s-r|\le C/N .
$$
For errors $\eta$ in matched point positions the corresponding
bound on squared distances is $8N\eta+4\eta^2$. Every fixed
bounded crop above $R$ can stay unchanged under a sufficiently
small increase in radius, so exact finite identification fails.

Two estimates drive the proof. For weight-zero labels of different
physical lengths the [sharp arithmetic gap](../TDCSG/Walls/StarMeterGap.lean)
is
$$
5\le\left||P(a)|^2-|P(b)|^2\right|
      \left||I(a)|^2-|I(b)|^2\right| .
$$
When $s-r>C/N$, [rounding a long chord](../TDCSG/Walls/StarMeterSeparation.lean)
produces two sites in any specified crop at $s$ farther apart
physically than any pair at $r$. The arithmetic gap then separates
their squared internal distance from every reading at $r$.
The constant is existential. Extracting practical bounds on
sample size and removing the calibration are open tests.

## 20. Physical walks and disk word lengths

Let $x=P(a)$ and $y=P(b)$ be vertices on one side, with the lifts of weight
1 through 4. Their shortest physical walk has length
$$
 d_{\mathrm{graph}}(x,y)=\sum_{j=0}^4 |a_j-b_j|.
$$
A unit edge changes precisely one coordinate by one, giving the lower
bound. For the opposite inequality, match a bounded neighborhood of the
two vertices by a generic pentagrid. Join points in their two open grid
cells by a straight segment. The first unit step of the induced cell
walk reduces the integer coordinate distance by one, since each grid
height on the segment lies between its two endpoint heights. The next
vertex lies within one physical unit of the source, so it belongs to the
same matched patch. Iterating this argument gives a walk of the claimed
length in the one-sided set. The graph distance satisfies
$\|x-y\|\le d_{\mathrm{graph}}(x,y)$ and
$d_{\mathrm{graph}}(x,y)^2\le 2\|x-y\|^2+81$.
[Shortest physical walks](../TDCSG/Walls/StarCodePath.lean)

Fix a depth and a test radius that supply the words for $C_n$. At every
larger radius the minimum actual disk word length $m$ from $C_n(x)$ to
$C_n(y)$ satisfies, for one constant $B$ common to both sides and all those
radii,
$$
 2\varphi^n\|x-y\|\ \le\ m\ \le\ B\lceil\|x-y\|\rceil.
$$
The lower bound counts all letters, including idle turns. After deleting
idle turns, affine nonresonance at $-E$ forces the remaining word to be a
translation between the codes. One unrestricted letter contributes at
most one long chord to the internal norm of its translation label. The
Galois map $\zeta\mapsto\zeta^2$ takes $\tau$ to $-\varphi$ and the coded
translation to a displacement of norm
$2|1-\zeta^2|\varphi^n\|x-y\|$, giving the stated factor. The same lower
bound holds for the code about zero and at any other nonresonant seed.
[Word lower bound](proofs/walls-star-lower.md)

For the upper bound, pairs within distance three have only finitely many
possible label differences, because their weights and both projections
are bounded. Take the largest length among translations for these
differences. For a more distant pair, move two units toward the target
and take a vertex within one unit of that point. Each such step costs at
most the chosen bound and reduces the remaining distance by at least one.
The same concatenated word works throughout the common offset ball. For
the offset-zero metric, the physical graph comparison and uniform vertex
separation therefore also give linear bounds in shortest-path distance.
The constants are for a fixed encoding and test radius.
[Metric bounds](../TDCSG/Walls/StarCodeMetric.lean)

![The same 106 vertices in physical and magnified disk coordinates, with word-length bounds from 4,414 to 5,545 for the highlighted positive basis edge](figures/walls/11-star-image.svg)

### Every endpoint at a given word depth

For the interior fivefold orbit of zero, let $D_N(r)$ consist of all
distinct endpoints of at most $N$ signed closed turns. Write
$R=\sqrt{3+\varphi}$ and $x^\star$ for the conjugate under
$\zeta\mapsto\zeta^2$. At every radius,
$|x^\star|\le |1-\zeta^2|N$ for $x\in D_N(r)$ and distinct sites in
$D_N(r)$ are separated by at least $|1-\zeta|/(2N)$. In each fixed
central patch $|x|\le\rho<r-R$ of positive radius, the minimum depth
is also bounded above by $C(\lceil|x^\star|\rceil+1)$, uniformly over
the five affine classes. Its short words pass every test at one
common smaller radius. For large $N$, translation endpoints cover
the patch to accuracy $O(1/N)$, and $\Theta(N^2)$ distinct endpoints
lie inside the patch.
[Depth, coverage and count](proofs/walls-depth-window.md) ·
[Independent review](proofs/referee-report-depth-window.md)

For $r>R$ and every sufficiently large depth, the full depth image
and a full Penrose vertex crop disagree in a two-way match at inverse
depth scale, uniformly at every similarity scale. Lean gives the
nine-site test on a fixed central seed ball
with $3ρ<r-R$. A written translation-lens argument reaches every
fixed central ball with $ρ<r-R$. For a crop centered at zero a pair
already excludes the matching Penrose model if its diagonal $b$ is
present. A crop of radius $45|b|$ with error $1/(100N)$ suffices.
[Finite depth tests](proofs/walls-golden-pair.md) ·
[Independent review](proofs/referee-report-pairs-flags.md)

For a fixed physical crop radius $\delta$ with $0<\delta<r-R-3\rho$,
the number of distinct photograph sites grows quadratically with depth.
At inverse-depth tolerance, a two-way match with any tested similarity
requires quadratically many insertions and deletions in total. One side
also needs edits exceeding a uniform fraction of its original crop
count. Bounded motion of retained sites is allowed by increasing the
crop radius by the motion bound and reducing the tolerance by twice
that bound. Partner sites may lie anywhere in the compared sets.
[Crop counts and edit bounds](proofs/walls-golden-crop.md) ·
[Independent review](proofs/referee-report-dimension-crop.md)

A written argument gives the normalized internal sets a common
limiting convex body with decagonal symmetries at every radius of
left continuity, including every radius from the fivefold all-orbits
threshold. Every compact subset of its interior eventually fills in
each affine class. For $r\ge25/8$ the body is a regular decagon.
In this range one whole four-window Penrose tiling can account
for at most $1/(5\sqrt5)$ of the points in an unfiltered golden
zoom. The maximum is attained by choosing the scale and translating
to an affine class that avoids all boundary contacts. In a fixed zoom
limit the least missed fraction with at most $m$ complete embedded
tilings is of order $1/m$.

[Limiting convex body](proofs/walls-depth-window.md#the-limiting-convex-body) ·
[Exact decagon and Penrose density](proofs/walls-depth-decagon.md)

At these left-continuity radii the full zoom from zero differs in
unweighted autocorrelation and diffraction from every similarity of
either one-sided or any generic Penrose model. On the even subsequence
preserving the classes, some displacements occur with positive frequency
while their $\varphi^4$ multiples are absent. In a Penrose set the
frequency of the multiple is at least $\varphi^{-8}$ times the original
frequency. Lean proves the window coefficient and finite crop tests.
The limits and the diffraction formula have written proofs.
[Pair frequencies and diffraction](proofs/walls-golden-correlation.md) ·
[Independent review](proofs/referee-report-census-correlation.md)

Can an observer pick out one complete embedded Penrose tiling?
For $r\ge25/8$ on the even golden subsequence preserving the classes,
let the observer see the exact oriented displacements around each
site. A bounded radius identifies the coarse affine class. In a
limiting zoom, even giving the observer this class leaves a member
and a nonmember with identical patches at any fixed radius. In a
crop of radius $L$, a sufficiently large multiple of $L$ distinguishes
every site when the patches can extend beyond the crop. Lean proves
the radius theorems and the collisions for closed four-window sets
and both signed real limits. A written argument shows that every rule of
radius $o(L)$ has positive limiting lower error, even with a separate
rule for each crop. At maximum tiling density the optimal limiting
error is $3/(25\sqrt5)$ of all sites. The same lower bound holds
on actual depth images when the crop and all its observations fit
in a fixed closed central disk of radius less than $r-\sqrt{3+\varphi}$
before zooming. The target there is the fixed limiting tiling.

One extra bit at each site can change the answer. In the limiting
zoom, align a single phase of the exterior circle centres at observer
$9$ with the prescribed placement. Mark coincidences with that pattern.
For a centred one-sided model of the matching parity, a fixed marked
patch then suffices for exact selection. For fixed source and
placement, almost every internal shift that fits defeats exact
selection by this marking scheme. Both results have written proofs.
[Local selection and marks](proofs/walls-golden-local.md) ·
[Independent review](proofs/referee-report-purity-local.md)

Registered phases give an exact arithmetic criterion for the shifts
with zero limiting error when source and target edges are nonparallel.
A proper list of phases allows internal labels in the available residues.
All four phases allow the larger set $D^{-1}O$, with $O=\mathbb Z[\zeta]$
and $D=1-\zeta$. Exact selection also tests the tie direction on
singular lines. Parallel source edges can supply missing tests from
index five onward. A written counting argument gives discrepancy
$O((1+s)/L)$ for all radius-$s$ decisions in a circular crop of radius
$L$. A separate orbit experiment just above the first radius compares
trained tables on the observed sites at two signed depths.
[Registration criterion](proofs/walls-golden-registration.md) ·
[Independent review](proofs/referee-report-memory-registration.md)

At $r\ge200$ a written proof also settles singular scales on the
even golden subsequence preserving the five classes. For budget
$\lfloor\lambda\varphi^j\rfloor$, any site on the internal boundary
forces $\lambda\in\mathbb Q(\sqrt5)$. A positive conjugate excludes
all such sites. A negative conjugate admits them except at two
antipodal corners whose shortest slope paths miss the starting
slope. Countably many complete tilings cover the entire limit.
Lean checks the coordinate minimum, lower bounds on actual words
and an example where the missing starting slope costs one extra turn.
[Boundary rule and covering proof](proofs/walls-zoom-boundary.md) ·
[Independent review](proofs/referee-report-zoom-qubit.md)

### Holding the observer fixed

At $r^2=3+\varphi+1/100$ start at zero and keep the magnification
$q=\varphi^6x/(1-\zeta)$ fixed. Train a table on the 191 sites in $|q|\le8$
through signed depth 67. It reads 69 fixed offsets within distance
one, with a coincidence bit on each occupied offset from stage 17 of
the exterior observer at 9. For the prescribed placement $q=-1+2y$
with internal shift 1, the marked table classifies all training rows
correctly. Expanding the radius to 12 at the same depth gives two errors
on recognized inputs. At depth 84 in that larger disk, 751 of 773 rows
have inputs absent from the training table. Only 26 of the 143
prescribed vertices are present. Missing vertices supply no row to
classify.

For a separate loss test on the same sites, freeze 1,391 offsets
within distance five. Each of the reflected disks of radius $\tau$
about $\pm\varphi^2\zeta^2$ erases 22. Nine training rows have the same
pair of erased words. At depth 84, five still have that pair and the
other four give four different pairs. All 1,546 surviving marked
words at this depth are distinct, and none occur in the training
dictionary.

In the growing zoom $T=\varphi^{6j}$ at $r\ge200$, take the placement
$x=-2\sqrt5\,y$ of index five with doubled source apothem $20\sqrt5$ and
shift $u=i/(2\operatorname{Im}\zeta)$. Only direction zero has target
ties. Lean verifies the trace conditions and the integer depth cut.
The written schedule places each fixed source boundary point in the
limit with one extra turn beyond $\lfloor4\varphi\sqrt5\,T\rfloor$,
except for the two exceptional corners which need two. With zero,
one or two extra turns, opposite relative side interiors supply either
tie decision. A visible registered phase supplies the residue.
[Transfer test and boundary proof](proofs/walls-golden-transfer.md) ·
[Independent review](proofs/referee-report-golden-transfer.md)

![The depth-84 crop, fixed observer and parallel boundary budgets](figures/walls/18-golden-transfer.svg)

### Allowing new occupied ports

Permit an old key to match a later row when all its occupied
ports and marker bits agree and at most $k$ ports are added.
On the 191 training rows the largest uniform guarantee is
one addition. At depth 84, six additions retain all old keys
by centre but nine old centres also match the opposite label.
For one opposite-label pair the stage-17 marker vanishes on
every frozen port for arithmetic reasons. The same obstruction
holds at every stage congruent to one modulo four. The central
stage-18 bit separates the pair.
[Replay and argument](proofs/walls-golden-additions.md) ·
[Plate 19](figures/walls/19-golden-additions.svg) ·
[Independent review](proofs/referee-report-surplus-golden.md)

### What happens at newly reached sites?

Freeze those 191 centres and compare 69 with 71 marked ports. In
[nine fresh bands](proofs/walls-marker-annuli.md) the 7,130 first
arrivals include no prescribed Penrose vertices. Two extra ports cut
false positives from 157 to zero and conflicts from 113 to two.
They also increase unmatched rows from 4,751 to 5,669. None of the
opposite-label matches lay in the predicted cost window of 23 to 27.
The first arrivals test rejection of negatives. They give no estimate
of recognition among new positives.

Of 312 target vertices at chart radii above 13 through 22, 198 were
already present by depth 151 and 114 remained absent at depth 361.
The count alone cannot distinguish an unreachable site from a slow
arrival. One of the missing targets supplies a sharp test of that distinction.
[Earlier crops](proofs/walls-marker-holdout.md) ·
[Exact register replay](../scripts/walls/MarkerAnnuli.lean) ·
[How reversing one route costs a dimension](physics.md#511-can-the-order-of-the-surviving-ports-change-capacity)

### One opening changes forty sites into an infinite orbit

![A tree of 312 targets and the unique opening on the forty-site orbit](figures/physics/fivefold-opening.svg)

Take the prescribed vertex with chart address $(-3,6,8,4)$, in the
basis $1,\zeta,\zeta^2,\zeta^3$. Write $y$ for its point in the disk
plane. The [contact theorem](proofs/walls-pin-germ.md) gives the exact
radius at which the orbit of zero first contains $y$,
$$
R=\sqrt{14753-9114\varphi}\simeq 2.497644.
$$
The closed moves work at equality. Strict moves require $r>R$.
This proves that increasing the depth at the original squared radius
$3+\varphi+1/100$ can never recover this vertex.

**The same radius works for all 312 prescribed vertices.** In the chart
$q=\varphi^6x/(1-\zeta)$ take the listed shift-one Penrose targets with
$13<|q|\le22$. A [rooted tree of paths](proofs/walls-target-tree.md)
connects them to zero. Its 312 links use 1,694 signed turns in total,
with at most 12 turns per link. A route from zero may need several
links. Lean checks that the vertices are distinct, verifies the window
and annulus conditions and replays every turn. An executable checks
that the list exhausts the filtered crop. The one vertex $y$ supplies
the matching lower bound for the entire list under both rim conventions.

The same computation describes a whole neighborhood. Let $v$ have
cyclotomic coefficients $(-96,11,-68,-46)$, so that $|v|=R$.
For every complex $h$ of norm at most $1/1000$, the first radius
giving $y+h$ an infinite orbit is
$$
r(h)=|v+h|.
$$
At exactly $r(h)$ the strict orbit has **40 points**. Just one
point and disk center realize equality. Allowing the boundary opens
a 103-turn path to $\zeta^4h$, whose orbit is already infinite.
The level sets in this neighborhood are pieces of circles centered
at $y-v$. The range fills $[R-1/1000,R+1/1000]$.

The starting point at the other end of this path moves with $h$.
Only at $h=0$ does the stated path end at zero. The calculation
concerns the specified chart and selected vertex in one fivefold
system. The seed and registration of Hearn’s photograph remain open.

### A whole Penrose patch first appears at one radius

Set $p=y+h$, $a=\zeta^4h$ and $t=r(h)$. Choose either of the two
prescribed limiting Penrose patterns. Keep **every tile meeting a
given bounded disk**, including tiles that cross its rim. Translate
the scaled pattern to the anchor $a$, using the golden scales $c_k$
of the [fivefold construction](../TDCSG/Physics/SingleSeedPenrose.lean).
For all sufficiently large $k$, each corner $q$ of every retained
tile satisfies
$$
D(p,a+c_k q)=t,
$$
where $D$ is the infimum of the radii admitting a path. The equality
is attained. At this same scale, one word per directed side works
wherever that side occurs in the patch.

The choice of words survives a change of seed. The
[uniform theorem](../TDCSG/Continuation/SeparationSynthesisPin.lean)
chooses the scale cutoff for the whole neighbourhood $|h|\le1/1000$.
At any later scale, choose a corner $q$. There is one word $w_q$,
independent of $h$, so that the 103-turn entrance followed by $w_q$
reaches $a+c_kq$ from $y+h$ at radius $|v+h|$. Every internal word,
including each direction word, works at radius $12/5$ from its
specified starting point. The entrance price changes with the seed.

The [proof](../TDCSG/Walls/GoldenDescentPenrose.lean) separates the
journey into two parts. Reaching $a$ from $p$ costs exactly $t$.
Starting at $a$, the corner and side paths work at a common radius
strictly below $t$. The reason no cheaper entrance can help is that
all forty sites of the strict orbit have norm at least $99/1000$.
The anchor has norm at most $1/1000$, and the whole scaled patch
eventually lies inside the smaller open disk of radius $99/1000$.

There is a useful control. For **any** unrestricted disk motion $g$
with $|g(a)|\le1/16$, the cost $D(p,g(a))$ is also $t$. One can
realize $g$ from $a$ strictly below $t$. Thus the coincidence of
first-access radii is a property of many possible point sets.
Recognizing Penrose edges from the disk operations alone would
require an additional rule for choosing neighbours.

The same forty-site certificate gives the best finite lower bound
from $p$ for **every** target $z$ with $|z|\le1/16$, including points
that no word can reach. In the reverse direction the supremum of the
finite lower bounds is exactly $T(z)$, the strictly smaller threshold
for an infinite orbit from $z$. In this ball, finite
access from $p$ is equivalent to membership in the unrestricted orbit
of $a$. When access is finite, a path already exists at the bound.
This distinction is why the exactness question below concerns pairs
that can be related by an unrestricted word.
[Entry and both suprema](../TDCSG/Continuation/SeparationSynthesisPin.lean)

### Which orbits can carry these patches?

Fix the fivefold system. Write $F=\sqrt{3+\varphi}$ for its first
infinite-orbit radius. Write $T(x)$ for the first radius at which
the orbit from $x$ is infinite. The pin calculation extends to
[every starting point](proofs/walls-penrose-transport.md). Fix one
anchor before choosing the size of the crop. In every infinite
orbit at $r>F$ [all but finitely many points](../scripts/continuation/Resolution.lean)
can serve as that anchor. Each directed side
gets one word valid wherever **both endpoints** fit in the enlarged
crop disk. The words can depend on scale and crop size.

* Such an anchor exists exactly when $r>F$ and $T(x)\le r$.
  At $r=F$ the critical chord gives infinite orbits but this
  transport test always fails.
* A prescribed anchor $a$ works exactly when it belongs to the
  orbit from $x$ and $T(a)<r$. If some unrestricted word takes
  $x$ to $a$, the [infimum](../scripts/walls/PenroseWindow.lean) is
  $\max(T(x),T(a))$. It is attained precisely when $T(a)<T(x)$.
* At $r=T(x)>F$ every corner in every sufficiently deflated crop
  at a witness anchor has that same first-access price. The
  entrance can use the rim. The subsequent moves can be strict.

There is a quantitative cost to using the same word throughout a
region. Put a physical disk of radius $\rho>0$ about $a$. At golden
scale $c_k$ require one word for each shift $c_k d$, valid on the
intersection of that disk with its translate by $-c_kd$. For the
ten directed sides the infimal activation radius tends to
$T(a)+\rho$ as $k$ grows. At this radius every scale works,
including at critical centers. No smaller radius works at all
sufficiently fine scales. [Fixed-disk test](../scripts/reviews/LensReview.lean) ·
[Independent checks](proofs/referee-report-lenses.md)
For **all** differences
$d\in\mathbb Z[\zeta]$ that price is a **minimum** at every $k$.
It works even for $T(a)=F$. This explains why the cost alone
cannot select Penrose neighbours.
[Window bounds](../TDCSG/Walls/PenroseWindowCost.lean) ·
[Attainment](proofs/walls-midpoint-lens.md) ·
[Ten lenses and the midpoint margin](figures/physics/fivefold-lens-price.svg)

Why can the sharp price work at a critical center? For a nonzero
shift the lens is narrower than the disk. Every point in it lies
strictly inside a disk of radius $\rho$ about the midpoint of
the two centers. The extra room allows a second set of disk tests
at that midpoint. A walk using tests from either set works for
every starting point in the lens.

There is a useful distinction for an arbitrary affine disk word
$g$. Suppose $T(x)=T(y)=F$. Ask for a single word realizing $g$
on all $z$ with $|z-x|,|g(z)-y|\le\rho$, at radius $F+\rho$.
If $g(x)\ne y$ this is always possible. For $g(x)=y$ the lens
is a full disk. The answer then equals the answer for the single
point $x$ at radius $F$ itself. Whether every such aligned pair
works remains open. [Affine lens criterion](../TDCSG/Walls/MidpointLensGlobal.lean)

### How many sites certify a lower bound?

For order $n>0$, let $D(x,y)$ be the infimum of the radii of
words carrying $x$ to $y$, allowing infinity. A finite set containing
$x$ and excluding $y$ certifies $D(x,y)\ge r$ if every turn costing
strictly less than $r$ stays inside the set. For $r>0$ a certificate
exists exactly when the strict orbit of $x$ is finite and excludes
$y$. In that case the orbit itself is the
[smallest possible certificate](proofs/walls-finite-cut.md).
This explains why an infinite closed orbit at the threshold can
still admit a finite proof of optimality.

Suppose an infinite orbit exists at some radius and let $T(x)$ be
the first such radius for the seed $x$. The [best lower bound](../TDCSG/Walls/FiniteCutValue.lean)
obtainable as a supremum with $x$ as source is $\min(D(x,y),T(x))$.
Allowing either orientation raises it to
$$
\min\{D(x,y),\max(T(x),T(y))\}.
$$
A strict gap occurs exactly when both orbits are infinite at some
radius and remain separate at a larger one. Even when the supremum
agrees with $D(x,y)$, the [number of sites](../TDCSG/Walls/FiniteCutBudget.lean)
needed for successively better bounds can be unbounded.

At order five and $S=2\sqrt{4-\sqrt5}$, every pair with $D(x,y)=S$
has a realizing word and a certificate on at most **eight sites**.
One exit from the two pentagons requires all eight sites on one
side and admits no finite certificate on the other. For $D(x,y)>S$
finite, **one site** suffices. In that case at least one endpoint
lies outside both open disks at the optimal radius.
[Sharp bounds](../TDCSG/Walls/FiniteCutUpper.lean) ·
[Pentagons and the first exit](figures/physics/fivefold-necklace-exit.svg)

Three other examples show where the hypotheses matter.

* At the [first fivefold critical radius](../TDCSG/Walls/FiniteCut.lean)
  there are boundary points joined at that price whose strict
  orbits are both infinite and disjoint. Each smaller positive bound
  admits a finite certificate. No fixed budget works for all of them,
  and neither direction admits a finite certificate at the sharp price.
* In the [moving forty-point example](../TDCSG/Walls/FiniteCut.lean)
  above, the best bound from $\zeta^4h$ alone is at most
  $\sqrt{3+\varphi}+|h|$, strictly below $r(h)$. From $y+h$
  the least certificate at $r(h)$ has exactly forty sites.
* [At order ten](../TDCSG/Walls/FiniteCutTen.lean), above the
  overlap threshold $U_{10}$ the sharp uniform bound is ten sites
  for $r<2$ and one site for $r\ge2$. At $U_{10}$ itself the
  optimal word still exists. At that price one pair needs **52
  sites**. The seed $\sqrt5-2$ has 52 strict images. A ten-turn
  word reaches a point with infinite strict orbit, so reversing
  the direction cannot save sites. It remains open whether 52
  suffice for all pairs. [Exact example](proofs/walls-cut-descent-ten.md)

### A finite search detects every infinite fivefold orbit above a cutoff

Let $F=\sqrt{3+\varphi}$ be the first infinite-orbit radius. For
**each** $t>F$ there is a single integer $N$ such that, for all
$r\ge t$ and all $x$ in the plane,
$$
T(x)\le r
\quad\Longleftrightarrow\quad
\#\{w(x): |w|\le N\}>N .
$$
Use disk words at radius $r$ and count distinct endpoints. A search
that crosses this bound certifies infinitude. If it fails to cross,
the orbit is finite. The theorem gives existence of a depth for each
cutoff. It leaves the numerical size of that depth open.

The [geometric proof](proofs/walls-cut-descent.md) shows that above
$F$ every infinite orbit approaches zero **at its own radius**.
In the second plane of the fivefold lattice, follow the labels of
a long walk and construct a transverse walk from a small central
region. Both have step lengths at most one. When each walk spans the
strip containing the other, a pair of vertices lies within
$1/\sqrt2$ in that plane. This bound is sharp for perpendicular
unit segments with a common midpoint. The arithmetic of the two
projections turns proximity into a legal connection of the walks.

Consequently finite certificates in the two directions recover
$D(x,y)$ as a supremum on every pair related by an unrestricted
word. For each $t>F$ a single bound on certificate size works at
**every** finite price at least $t$. Among positive prices only $F$
lacks a uniform finite bound. Away from $F$ an optimal word exists
even if one prescribes the whole affine map. The critical example
above concerns failure of a finite certificate. It has an optimal
word. [Attainment and certificate sizes](../TDCSG/Walls/CutDescentAttainment.lean)

### What do all infinite orbits have in common?

For $r>F$, write $K_r=\{x:T(x)\le r\}$ and $U_r=\{x:T(x)<r\}$.
These are the seeds with infinite orbits for closed and strict
moves, respectively. If $O$ is any infinite orbit under the closed
disk rule, [one strict orbit](../TDCSG/Walls/CutDescentLimits.lean)
contains all but finitely many of its points. Moreover
$$
O'=K_r'=\overline{U_r},
$$
where the prime denotes the set of accumulation points. In particular,
different infinite orbits can be disjoint and still have exactly the
same accumulation points.

What could prevent $O$ from being dense in $K_r$? Only isolated
points of $K_r$. These are precisely the local minima of $T$ with
value $r$. For each cutoff $t>F$ there are only finitely many such
points across **all** $r\ge t$. One finite family of word tests
works throughout this range. If two distinct minima used the same
test, moving from the higher one towards the other would strictly
lower its cost, by strict convexity of the disks. Thus each test
can account for at most one minimum.

It follows that outside a finite list of possible exceptions above
each cutoff, every infinite orbit is dense in $K_r$. We do not know
whether the list ever needs to be nonempty. This density statement
concerns the set of infinite-orbit seeds, which can be smaller than
the disk union. [Tests and corollaries](../scripts/reviews/CrossingsReview.lean)

### Reading the radius from one orbit

Fix the centres at $-1,1$. Observe an infinite closed fivefold orbit
without its seed or its word labels. Its diameter determines the common
radius. Even its width in **one** fixed direction suffices. Both
claims include the first radius $F$.

Let $A,B$ be infinite orbits at $r<s$. The seeds can differ. For any
$z\in\overline A$, the ball of radius $s-r$ about $z$ lies in
$\{T<s\}$ by the Lipschitz bound on $T$. Taking closures places the
**closed** ball in $B'$. Thus, with $w$ denoting diameter or width
in a fixed unit direction,
$$
w(B)\ge w(A)+2(s-r).
$$
The resulting inverse has sharp Lipschitz constant $1/2$. For instance,
once the orbits are dense in the full disk unions their diameters
are $2(r+1)$ and $2(s+1)$.

For a reading $d=w(A)$ the exact inverse is the least $t\ge F$
with $w(K_t)\ge d$. When a nonempty sample lies in the orbit and
covers it to distance $\varepsilon$, applying this diameter inverse
to the sample returns a value between $r-\varepsilon$ and $r$.
Arbitrarily many points can be shared by orbits at different radii.
Sample count alone cannot certify the covering error.
[Proof and sharpness](proofs/walls-orbit-meter.md) ·
[Endpoint and sampling tests](../scripts/walls/OrbitMeter.lean)

### Recovering an orbit from the surviving bits

Imagine erasing half the internal plane. For $r>F$, the other half
of a single translated chart still determines the entire chart, the
radius and the physical orbit. The observer knows which sites were
erased and uses a fixed orientation and scale. The seed, chart index
and translation can all be unknown.

The [erasure theorem](proofs/walls-orbit-row.md) allows any erased
set whose complement contains disks of arbitrarily large radius.
To see why, compare two explanations with radii $r\ge s>F$. Unless
the explanations give the same chart and physical orbit at the same
radius, the sites occupied only in the first chart have bounded gaps.
One of them must survive. The order of the radii matters here.
[The tests](../scripts/walls/OrbitRow.lean) also check the opposite
inclusion for charts of the same seed at different radii.

**How large a surviving disk suffices?** Fix $F<a\le s\le r\le b$.
On a disk of sufficiently large radius $N$, require every occupied
site of the first chart to be within $\varepsilon$ of a site of the
second, using one proposed translation $u$. If
$2(r+s+2)\varepsilon<\sqrt5$, one weight-zero label corrects the
translation by at most $\varepsilon$ and makes that inclusion exact.
After this correction the radius difference plus the physical
endpoint error is at most $C(a,b)/N$. This conclusion uses the
direction from the larger radius to the smaller one. Near radius
four, even five exact crops can miss changes of order $1/N^2$.
[Bounds and examples](proofs/walls-chart-margin.md)

**Can the picture tell us which rotation a word performs?**
Keep the chart indices. Write $S_i(x,r)$ for chart $i$ of seed
$x$ at observation radius $r$, and $T(x)$ for the first radius at
which $x$ has infinite orbit. Suppose $r>F$ and $T(x),T(y)\le r$.
Choose a motion radius $s>\max(T(x),T(y))$. A strict word taking
$x$ to $y$ with rotation factor $\zeta^i$ exists exactly when
$$
  \big(S_0(y,r)+u\big)\setminus E = S_i(x,r)\setminus E
  \qquad\text{for some internal translation }u .
$$
The same set $E$ is erased on both sides **after** alignment.
Its complement must contain arbitrarily large disks. The
[proof](../TDCSG/Continuation/ReturnGermLimitFive.lean)
recovers a weight-zero label $b$ with $I(b)=u$ and
$y=\zeta^i(x+1)-1+2P(b)$. Strict slack at both seeds allows
a word with this particular affine action.

At $r=4$ and $y=5$ we can replace the comparison by just one
positive witness in the unerased chart. A pair $t,t-5$ occurs
in $S_i(x,4)$ exactly when this motion exists at $s>4$.
The [boundary tests](../scripts/walls/WindowSynthesis.lean) explain both
radius restrictions. At $s=4$ even aligned charts can predict a
rotation that fails the strict test. At $r>4$ the pair recurs
in charts of zero, although no strict word takes zero to five.

There is a finite version with a different hypothesis. Use a fixed
module of internal labels and describe a row by the radius and its
physical offset. Take finitely many disjoint compact sets of such
parameters, all above $F$. A finite set of surviving labels suffices
to decide which set contains the row. At each competing pair, one
test strictly separates the two. This persists under small changes
of the pair, so compactness gives a [finite menu](../TDCSG/Walls/OrbitRowMenu.lean).
The number and location of the tests can depend on the competing sets.

**Can the next question depend on the answer?** Take the
[six translates](proofs/walls-adaptive-readout.md) of a single
fivefold chart at $r=\sqrt{17/2}$. In increasing physical offset
order, three sites give the strings 011100, 001000 and 000001.
Ask the first site. After a hit use the second bit. After a miss
use the complement of the third bit. This recovers even parity of
the index starting at zero. Every fixed pair of sites fails. On
these offsets a single site can change at most twice, so two sites
cannot detect all five changes of parity. The three sites fit within
internal radius nine. The [lower bound](../TDCSG/Walls/AdaptiveReadout.lean)
allows fixed sites anywhere in the internal plane.
The [paired diagram](figures/physics/window-adaptive.svg) marks
the three sites in all six rows. Its [Lean generator](proofs/window-plates.md)
checks the crops and every answer used by the decision tree.

**What if each reading is a sum over many charts?** Assign complex
coefficients $c_i$ to distinct translated charts $S_i$, with
$\sum_i |c_i|<\infty$. Even after the same erasure as above, the
[surviving values](../scripts/reviews/ArcRowsReview.lean)
$\sum_i c_i\mathbf 1_{S_i}(u)$ determine every coefficient. This holds
even when infinitely many rows have the same radius. Surviving labels
still sample a dense set of physical positions on every translated
module. In physical
coordinates, [jumps across circular arcs](proofs/walls-arc-tomography.md)
isolate a short sum of coefficients at a single radius.
[Cancellation of the translated sums](../TDCSG/Walls/MaskSpectrum.lean)
then isolates each coefficient. Under a bound on total mass the
individual estimates are uniform above any fixed cutoff larger than
$F$. The [alternating examples](../scripts/walls/MaskSpectrum.lean)
show why inversion of the short sums in total variation is a
stronger requirement. For any bounded crop and finitely many extra
physical probes there is a pair of distinct radii whose readings agree
on all those observations. Their two charts differ with bounded gaps,
but the gaps can depend on the pair.

### What a single decrease of distance tells us

For a seed $x$, let
$$
K(r,x)=\bigcap_{s>r}\overline{O_{<s}(x)}.
$$
This allows approximation after every positive increase in radius.
The [descent criterion](../TDCSG/Walls/GoldenDescent.lean) now gives
a conclusion at every threshold, including $F$. **For each nonzero
$x$, some point of $K(T(x),x)$ lies closer to zero than $x$ does.**
One decrease at each seed suffices. Indeed $K(T(x),x)$ is compact.
Any point $y$ in it satisfies $T(y)\le T(x)$ and
$K(T(y),y)\subseteq K(T(x),x)$. A point of least norm would therefore
have to be zero.

This also gives a test involving only finite words at the specified seed.
Write $P_w(x)$ for the largest distance from the current point to the
requested disk centre along a word, and $g_w$ for its unrestricted
motion. Then
$$
0\in K(T(x),x)\quad\Longleftrightarrow\quad
T(x)=\inf_w\max\{P_w(x),\,F+|g_w(x)|\}.
$$
It can matter that this is an infimum. Every point on the critical
chord has $T(x)=F$ and satisfies the formula. Only countably many
points can be carried exactly to zero by a word. For the other chord
points the right side has no minimizing word. Their infinite orbits
already exist at $F$. The quantity missing its minimum is the cost
in the displayed formula.

For $T(x)>F$ a [minimizing word](../scripts/walls/CutDescent.lean)
can take $x$ arbitrarily close to zero. In fact the
[finite search](../TDCSG/Walls/CutDescent.lean) gives a single
finite family $\mathcal F$ of finite, nonempty word lists depending
only on $t>F$ such that
$$
\max(t,T(x))=\min_{W\in\mathcal F}\max_{w\in W}\max(t,P_w(x)).
$$
This time the formula works simultaneously at every seed, with the
values below $t$ clipped to $t$. For algebraic $x$, the threshold
itself is algebraic. The same conclusion holds for the value at
every local maximum. [Algebraicity and strict orbits](../TDCSG/Walls/CutDescentBounds.lean)

### The cost of walking between neighbours

Consider chart steps $q\mapsto q+2\zeta^k$ for $0\le k<5$ with
both endpoints in the list. There are 543 such requests. The
[edge search](proofs/walls-target-edges.md) finds one four-corner
rhomb on each side of each segment, testing the other corners
against the full window even if they leave the annulus. At $R$
the shortest individual paths take **45 to 63 turns**. A tree
whose links take at most twelve turns can therefore be a poor
guide to the lengths of local motions.

Now require a single word to carry several starts to their respective
destinations. Call it *fully active* if every test succeeds at every
start. With a 45-turn budget, 187 requests are feasible. They can
all be met with 28 fully active words. There are also 28 requests
no two of which share a word. At 46 turns these two counts separate.
Covering the 275 feasible requests needs 49 words, but only 47
requests can be pairwise incompatible.

For one triple of parallel edges the pairwise costs are 45, 45
and 46. The full triple takes **183** turns if all must be active,
and **52** if a point outside the selected disk may stay put.
A single point can discard an idle turn. For several points the
same turn may be essential elsewhere. Lean checks the two explicit
words on the physical points. The minima, the rhomb counts
and the covering results come from finite searches.

### When extra turns can never suffice

Here is a second triple, with a different obstruction. Prescribe
three destinations in the same chart,
$$
q_0=(3,6,0,-6),\qquad q_1=(3,10,8,2),\qquad q_2=(7,14,4,-2),
$$
and start at $p_i=q_i+(2,0,0,0)$. These are six distinct sites on
the list. All three requests specify exactly the same translation.
For **every** $R\le r<5/2$, the following hold.

* Any pair can share a fully active word. Omitting request 0, 1
  or 2 gives words of 45, 48 or 51 turns respectively.
* No fully active word serves all three, even at unbounded length.
  The source triple can visit exactly 21 ordered triples under
  simultaneous active turns. None has the required first endpoint.
* One 62-turn piecewise word serves all three. Every solution
  must move one point while another lies strictly outside the
  selected disk on that same turn.

The [Lean obstruction](proofs/walls-active-trap.md) uses the
physical action throughout. The three pair witnesses also induce
the very same unrestricted translation on the whole plane.
What differs is the set of starting points where every turn
is legal. The 62-turn word gives an upper bound. The argument
does not establish the shortest piecewise solution.

### Two depth scales near the first radius

Here $R=\sqrt{3+\varphi}$ is the first radius admitting an infinite
orbit. Set $r=R+\epsilon$ with $\epsilon>0$ small. If
$\epsilon(N+1)^2<1/28$, every word from zero of length at most $N$
has its critical endpoint and gives the same next disk tests.
Lean also checks a critical path of 36 letters to a tangent line
and the exit on the next turn at the enlarged radius. A written
Fibonacci construction gives first changes of itinerary and first
endpoints outside the critical orbit at depth $\Theta(\epsilon^{-1/2})$.
The scaled first depths have a nondegenerate interval of limit values.

In the shrinking patch $|x|\le c\epsilon$ for a fixed sufficiently
small $c>0$, the first nonzero site of each affine class needs
depth $\Theta(\epsilon^{-1})$. For $N\epsilon$ sufficiently
large the written bounds give $\Theta(N^2\epsilon^2)$ sites
per class in that patch. A prescribed Penrose crop fits at a
comparable scale. How an observer selects such a crop remains open.
[Two scales and fluctuations](proofs/walls-zoom-scale.md) ·
[Lean freezing and separation](../TDCSG/Walls/ZoomScale.lean) ·
[Independent review](proofs/referee-report-frame-zoom.md)

## 21. Bounded turns on arbitrary vertex assignments

Continue with the **interior** rotations of order five. The distance between
two points in one disk orbit is the least number of letters taking one to
the other. A letter is one turn or inverse turn of either disk, with its
actual test at the running point. Every letter counts, even for successive
turns of the same disk. Set the distance between different orbits to infinity.

**Sharp threshold.** Take either one-sided Penrose graph, or the square
grid on $\mathbb N^2$ with horizontal and vertical unit edges. Fix any
integer $J\ge1$. There is a map $f$ of the vertices into the plane with
at most $J$ preimages per point and a single finite upper bound $B$ on the
disk distance across every edge **if and only if**
$$
 r>R=\sqrt{3+\varphi}.
$$
In particular this holds for injections ($J=1$). A separate word can be
chosen for each edge. There is no affine hypothesis, no prescribed seed and
no requirement of validity at a smaller radius. Connectivity puts the image
in a single orbit. For the grid, one map and one budget work on all finite
squares at once. The same $J$ on every square bounds the whole fiber,
since any $J+1$ vertices fit in some square.
[Thresholds in Lean](../TDCSG/Walls/PortalPenrose.lean)

The obstruction is **local**. For every pair of nonnegative integer budgets
$B,J$, one can choose the following sizes before knowing $r\le R$ or $f$.

* In a square of side $N$ (that is, $N^2$ vertices), any assignment meeting
  the edge budget sends at least $J+1$ vertices to one point.
* In every closed ball of radius $D$ on either Penrose side, the same
  conclusion follows from the edge budget just for edges with both ends in
  the ball. The vertex patch is finite and the centre is arbitrary.

Restricting to the indicated square or ball gives the conclusion for
larger ones as well. The colliding vertices and their common image may
vary with the patch. These are sufficient sizes, with no claim of
optimality. [Finite squares](../TDCSG/Walls/PortalGridObstruction.lean) ·
[Finite patches](../TDCSG/Walls/PortalPenrosePatch.lean)

For example, at $R$ the four points
$-1+\zeta^{i+2j}$, $i,j\in\{0,1\}$, give an injective two-by-two square
with budget two. They are at distance one from the left centre, so one
or two positive-angle turns there realize the steps. In fact every finite
patch can be injected into the infinite orbit of zero if the budget may
depend on the patch. Conversely a constant map always works with the
empty word if multiplicity is unrestricted. The obstruction needs both
uniform bounds.

### Sampling and distances

Given a centre $c$, choose a Penrose vertex $g(i,j)$ within
$\tau=\varphi-1<1$ of $c+2(i+\mathrm i j)$ for each grid site. Distinct
sites cannot choose the same vertex. Neighbours give vertices at distance
less than four, so the squared graph distance is at most
$2\cdot4^2+81=113<11^2$ by Section 20. Each grid step thus costs at most
ten Penrose edges. The walks may intersect. For the first $N$ by $N$
sites, all sampled vertices are within $4N+1$ of $c$, and all the walks
stay within $4N+11$. Taking the square obstruction at budgets $10B,J$
therefore gives $D=4N+11$ for the Penrose obstruction.
[Sampling proof](proofs/walls-portal-penrose.md)

Above $R$, the deflated map $C_n$ of Section 19 works on the Penrose graph
and $C_n\circ g$ works on the grid, for example at $11/5$ with $n=16$.
For these particular maps the disk distance $m$ controls graph distance
in both directions. Here are two deductions from Section 20, with $B$ the
unit-edge budget there.

* For Penrose graph distance $q$, we have $q/10\le m\le Bq$. Indeed
  $m\ge 2\|x-y\|$, so $q^2\le m^2/2+81$. For distinct vertices $m\ge1$
  by injectivity. The upper bound follows by concatenation.
* For grid distance $p=|\Delta i|+|\Delta j|$,
  $2\varphi^n(\sqrt2-2\tau)p\le m\le 10Bp$. For $p\ge1$ the sampled
  vertices are at least $\sqrt2\,p-2\tau\ge(\sqrt2-2\tau)p$ apart.
  The coefficient is positive since $\tau^2=2-\varphi<1/2$.

The estimates concern minimum word length in the orbit. The encoded points
themselves stay in a bounded region of the plane. The threshold theorem
requires only an upper edge bound and a multiplicity bound.

### Why the critical orbit cannot carry large squares

Delete idle letters along each assigned edge at $r\le R$. The resulting
word still works at $R$ since every retained turn stays active. Write $b=B+1$
to have a positive budget even when $B=0$. For a proposed square let
$z=f(0,0)$ and $x=(z+1)/2$. Track a prefix output $y$ by
$$
 2(x-P(a))=\zeta^j(y+1),\qquad \sum_i a_i=0 .
$$
The two centre labels $a,a+e_j$ correspond to available turns exactly
when their respective projections lie in the closed window of radius
$R/2$ about $x$. Turning about one centre preserves its label. Switching
between available centres follows an edge of the graph joining such pairs.
After $m$ letters every coordinate of $a$ has absolute value at most $m$.
[Frame proof](../TDCSG/Walls/PortalFrame.lean)

Look at edges $a\to a+e_0$ crossing a level $a_0=l$. Their signed horizontal
midpoints relative to the window are
$$
 (1+\varphi/2)l+1/2-\operatorname{Re}x+(\varphi-1/2)(a_1+a_4).
$$
The ratio of the two coefficients of integers is $\varphi$. Irrational
rotation gives levels with bounded gaps where every midpoint is almost
half a period or more from zero. On such a level, an edge joining two
vertices that both have other neighbours must have $P(a)$ close to one
of four specified positions. These come from the extreme points of the
lenses cut out by a second neighbour in direction $1$ or $4$. Call the
weight-zero labels in those neighbourhoods *portals*. The gap bound
depends only on the chosen tolerance.
[Critical lens and recurring levels](proofs/walls-portals.md#crossing-a-cut-requires-a-point-near-a-lens-tip)

Choose two such levels $l<0<h$. Let $F$ consist of the five possible
left-centred outputs over each portal at the two levels with $|a_1|\le M$,
where $M=3bN$. For words of length at most $M$, avoiding $F$ from prefix
length $\min(-l,h)$ onward confines the output to the seed or a finite
set $A$ over the strip $l\le a_0\le h+1$. Indeed earlier prefixes cannot
reach a cut. With the portals removed, a crossing edge has an endpoint
of degree one, so a path from well inside the strip cannot continue past
the crossing without returning.
[Confinement](proofs/walls-portals.md#from-words-to-walks-between-two-cuts)

Let $W$ count the distinct permutations of words of length at most $b$
at $R$. One can fix $0<n<N$ independently of $z$ and place the levels
for that seed so that
$$
 bn\le\min(-l,h),\qquad JW|F|<n,\qquad J(|A|+1)<N(N-n).
$$
To see the different scales, fixing the weight and first two coordinates
leaves boundedly many labels in the window. The strip count is at most
$C(h-l+2)(M+2)$. Choose $N/n$ large with strip width at most $(2b+8)n$.
For any prescribed integer $H>0$, shrinking the tolerance separates
distinct portal labels at the same level and tip by more than $H$ in
coordinate one. This gives $|F|\le80(\lfloor M/H\rfloor+1)$. Choose $H$
large after fixing $N/n$, then take $n$ large compared with the resulting
gap bound. [Uniform choices](proofs/walls-portal-count.md)

Mark each grid vertex from whose image some word of length at most $b$
reaches $F$, including the empty word. Each permutation has just one
preimage per forbidden point. With multiplicity at most $J$, fewer than
$n$ vertices are marked. Hence a whole column among the first $n$ and at
least $N-n$ whole rows are unmarked. Travel along row zero to that column
in at most $bn$ letters, then up the column to an unmarked row and along
it in either direction. Every intermediate prefix on these last two legs
avoids $F$. The route uses at most $M$ letters. Thus at least $N(N-n)$
vertices map into $A\cup\{z\}$, contradicting the last inequality.
[Routing proof](proofs/walls-portals.md#an-intact-column-reaches-too-many-intact-rows)

![Schematic critical cuts with sparse portals, beside the route from row zero through an intact grid column to all intact rows](figures/walls/12-portal-obstruction.svg)

## 22. Encoding the plane at one disk site

Fix either one-sided Penrose set $V$. Choose a nearest vertex $p(x)$ for each
$x\in\mathbb C$ and write $u(x)=x-p(x)$. These coordinates can be chosen
Borel measurably. Only finitely many vertices lie within the covering radius
$\tau$, and at least one does. In a fixed enumeration of $V$ choose the first
minimizer. Each candidate's test is a countable intersection of closed
distance comparisons. This resolves ties everywhere. We have $|u(x)|\le\tau$
and $u(x)=0$ exactly on $V$.
[Nearest vertices](../TDCSG/Walls/PlaneFoldAddress.lean)

**One-site threshold.** There is a Borel injection $F$ of the plane into
the union of the two closed disks, with Borel inverse on its image, satisfying
all three conditions below exactly when $r>R$.

1. The image has zero area.
2. The encoded points $F(x),F(y)$ belong to the same disk orbit exactly
   when $u(x)=u(y)$.
3. A common finite turn budget suffices for all vertex edges $F(p)\to F(q)$.

At and below $R$, injectivity and the third condition alone contradict
Section 21. Above $R$ the construction works first on the entire product
$V\times\mathbb C$, including representations that the selector never uses.
[One-site theorem](proofs/walls-plane-fold.md)

### A separate orbit for each displacement

Use the words of Section 19 at test radius $s<r$ and tolerance $\rho>0$.
Choose a Borel embedding $\eta$ of $\mathbb C$ into the closed ball of
radius $\rho$ about $c=-E$ such that
$$
  w(\eta(u))=\eta(v)\quad\Longrightarrow\quad u=v,\quad w=\mathrm{id}
$$
for every unrestricted affine word, with equality to the identity as a map.
To do so take a short line segment through $c$ parallel to no nonzero
projected label. This excludes nonzero translations. Every other
nonidentity linear part rotates the line to a different direction since
the only real fifth root of unity is one. Delete the possible preimage
of the intersection for each such word. There are countably many words.
The remaining uncountable Borel set is Borel isomorphic to the plane.
This choice separates points in distinct orbits without requiring a
representative of every orbit.
[Transversal and area](proofs/walls-transversal.md)

For every sufficiently large $n$ take
$$
  H(p,u)=C_n(p)+\eta(u)-c,\qquad F(x)=H(p(x),u(x)).
$$
At every operating radius at least $s$, the chart value $H(p,u)$ is in
the orbit of $\eta(u)$. If a disk word takes one seed to another, delete
the inactive turns along this trajectory. The remaining unrestricted word
forces the displacements to agree. At common displacement $C_n$ separates
the vertices. Thus $H$ is injective, and each value has an infinite orbit,
placing it inside the disk union. Countability of $V$ makes $H$ Borel.
Both $H$ and its selected restriction have Borel inverses on their images.
For $F$ recover the pair and add its coordinates.

Different vertices give disjoint translates of the same measurable seed
range inside a bounded region. Infinitely many translates force the common
area to vanish. Their countable union and hence the selected image have
zero area. In particular the selected image has empty interior.

The area conclusion also holds for any Borel embedding that separates
distinct displacements into distinct orbits and uses only infinite closed
disk orbits. The address may be any countably valued measurable map, and
the orders and radii may be unequal. On each address fibre the image meets
each orbit at most once. Its saturation has area equal to the integral of
the number of distinct orbit points over that fibre image. The union of the
two disks has finite area and contains the saturation, so each fibre image
is null. For order five at and above $S=2\sqrt{4-\sqrt5}$ every point of the
closed union has infinite orbit, making the conclusion independent of the
choice of embedding. One-way displacement recovery suffices, including at
ties. [Orbit counting and area](proofs/walls-transversal-area.md)

Neither the selected fold nor its seed map is continuous on any nonempty
open patch, even within a single address cell. The local obstruction
applies to any injection whose patch image has zero outer measure.
A continuous injection on a positive-radius closed disk sends its open
disk over the open ball about the centre image extending to the nearest
rim image. This radius is positive and sharp. The same obstruction
applies to the general infinite-orbit encodings above.
[Local continuity and the sharp radius](proofs/walls-fold-continuity.md)

### Which motions survive selection?

At fixed depth a single word for each signed direction $d$ carries
$H(p,u)$ to $H(p+d,u)$ for every occurrence of that edge and every
$u\in\mathbb C$. More generally a single word per vertex pair works at all
displacements. The unrestricted stabilizer condition on $\eta(u)$ gives
the lower bound from Section 20. The shortest disk word length $m$ from
$F(x)$ to $F(y)$ for $u(x)=u(y)$ satisfies
$$
  2\varphi^n|x-y|\le m\le B\lceil |x-y|\rceil .
$$
Indeed $x-y=p(x)-p(y)$. The constant $B$ works for both sides, all
displacements and all radii at least $s$ and can depend on the depth.

A formal chart value $H(p,u)$ agrees with $F(p+u)$ exactly when $p+u$
selects $p$, including on ties. If $|u|$ is less than half a positive
vertex separation bound, this holds for every vertex at once. Thus the
selected image contains entire translated copies of the graph, each in a
different orbit. For an arbitrary $x$ the signed step $x\to x+d$ works
on the selected image exactly when its residual stays fixed. In fact
**every nonzero translation fails somewhere**, even allowing a different
word at each point. Preserving all residuals would preserve their zero set
in both directions, contradicting aperiodicity of $V$.
[Full charts](../TDCSG/Walls/PlaneFoldChart.lean) ·
[Selection](../TDCSG/Walls/PlaneFold.lean) ·
[Limits](../TDCSG/Walls/PlaneFoldLimits.lean)

## 23. Two synchronized disk sites

An ordered pair gives a geometric way to store the displacement. With
$p=p(x)$, $u=u(x)$ and a fixed $\sigma>0$, take
$$
 (z_+,z_-)=(C_n(p)+\sigma u,\ C_n(p)-\sigma u).
$$
Its mean recovers $C_n(p)$ and hence the vertex. The difference divided
by $2\sigma$ recovers $u$. The encoding has a Borel inverse on its image
and depends affinely on the displacement at fixed vertex.

Above $R$ choose $0<\sigma\le\rho$ small enough that, for all sufficiently
large $n$,
$$
  3|2E\tau^n|+\sigma\le r-R .
$$
Both sites lie in the **intersection** of the closed disks, since $-E$
lies within $R$ of both centres and $|u|\le\tau<1$. The same word for
a signed edge works simultaneously on the two sites by using offsets
$\sigma u$ and $-\sigma u$ in Section 19. This works on all formal
charts with $|u|\le1$, and in particular on the selected copies for
all sufficiently small common displacements. Depth 16 and $\sigma=1/100$
work at $r=11/5$.
[Pair construction](proofs/walls-plane-pair.md)

![Three points and their nearest Penrose vertices, with the residual recovered as a one-site orbit label or from a two-site difference](figures/walls/14-plane-residual.svg)

Measurement errors $e_+,e_-$ of size at most $\varepsilon$ change the
decoded residual by $(e_+-e_-)/(2\sigma)$, of size at most
$\varepsilon/\sigma$. This estimate needs no address decision. There is
no positive uniform tolerance for recovering the exact vertex. At vertices
both sites equal the same mean, and the infinitely many distinct means in
a bounded disk come arbitrarily close together. The two-site result gives
a construction above $R$. Section 21's obstruction concerns a single site.
[Pair limits](../TDCSG/Walls/PlaneFoldLimits.lean)

## 24. One erased register and a common disk word

A binary register has orthogonal basis states at two distinct sites $A,B$.
Use the same two sites in each of $N$ ordered registers. Any one register
can be lost. Its position $i$ is known to the decoder and its value is
unavailable. On the survivors a common unknown interior disk word permutes
the site labels. It may send both sites outside the input alphabet. We
allow its choice to depend on the lost bit. Each basis tuple is sent to
a basis tuple with coefficient one. There are no extra site phases, spin
rotations or permutations of the register positions.

**Sharp logical dimension.** Let $N\ge4$ be even. Call the pair a *block*
if any two images of $\{A,B\}$ under disk words are equal or disjoint.
For a fixed alphabet the maximum dimension is $2^{N-2}$ for a block and
$2^{N-2}-1$ otherwise. Allowing free placement of the two sites in the
closed disk union $D_r$ gives

| Registers | $0\le r<S$ | $r\ge S$ |
| --- | ---: | ---: |
| $4$ | $4$ | $3$ |
| $6$ | $16$ | $15$ |
| even $N\ge4$ | $2^{N-2}$ | $2^{N-2}-1$ |

Here $S=2\sqrt{4-\sqrt5}$ is the necklace radius. Each smaller dimension
is obtained by deleting logical basis vectors. These dimensions count
orthogonal states, so three means one qutrit. The upper bounds allow
arbitrary complex superpositions of all $2^N$ binary strings. Sections
13 and 14 leave open the corresponding superposition questions when the
surviving physical system is a **single** site register.
[Dimension theorem](../TDCSG/Walls/ErasureBoundSharp.lean)

### What the erasure tests

Write $V_k$ for the orthonormal encoding columns. Fix $i$ and let
$u_{b,k}(x)$ be the amplitude at the word formed by inserting bit $b$
at $i$ in the surviving bit string $x$. Write $gx$ for the ordered tuple
obtained by applying $g$ to the sites specified by $x$. The branch map
is $E_{b,g}|k\rangle=\sum_x u_{b,k}(x)|gx\rangle$. The conditional
Knill–Laflamme equations are

$$
 \sum_{x,y}\overline{u_{b,k}(x)}u_{d,l}(y)\,\mathbf1_{gx=hy}
 =c_{b,g,d,h}\,\mathbf1_{k=l}.
$$

The scalar may also depend on $i$. We test all pairs of lost bits and
words, including $b\ne d$. Positions are tested separately since the
decoder knows $i$. [Error model](../TDCSG/Walls/ErasureCodeBasic.lean)

For $K\ge2$ logical columns, some position has $2K$ independent branch
vectors $u_{b,k}$. Indeed at identity errors the branch spaces for
different $k$ are orthogonal and their two-by-two Gram matrices agree.
A dependence at a position gives the same nontrivial relation between
the two branches for every $k$. If every position had such a relation,
one could set all bits in turn to their determining values, making every
row of the encoding matrix proportional to a single row. This contradicts
orthonormality. Counting survivor coordinates now gives $2K\le2^{N-1}$.

If the pair fails the block test, two images meet at exactly one site.
Only one pair of constant survivor tuples can match, say $p^{N-1}$ on one side
and $q^{N-1}$ on the other. The bits $p,q$ can differ. For fixed $b,d$
the overlap is then an outer product, of rank at most one. A scalar matrix
of this rank vanishes when $K\ge2$. Varying $b,d$ shows that at least
one of the two tuples is missing from all branches at this position.
At the independent position this gives $2K\le2^{N-1}-1$, costing a whole
logical dimension. [Rank and collision arguments](proofs/walls-erasure-bound.md)

Below $S$ the segment in Section 13 supplies a block pair when $r>0$.
At zero the two centres suffice. At and above $S$ the stabilizer result
is directional. For any two distinct sites in $D_r$ we can fix either
one and move the other. For $K\ge2$, comparing each of these permutations
with the identity excludes **both** constant survivor tuples. Every word carrying
nonzero amplitude must therefore have at least two copies of each symbol.
For four registers this forces weight two.
[Directed separation](../TDCSG/Walls/FoldStabilizer.lean) ·
[Support theorem](../TDCSG/Walls/ErasureBoundWeight.lean)

### Decoding without learning the logical state

Pair each even-weight word $w$ with its bitwise complement $\bar w$ and
use the normalized sum $(|w\rangle+|\bar w\rangle)/\sqrt2$. Choose $w$
with first bit zero. Its last $N-2$ bits are free and its second bit fixes
the parity. Use every pair for a block alphabet. Otherwise omit the
constant pair. For four registers the remaining representatives are
$0011,0101,0110$. This qutrit works even for an arbitrary common
permutation of the plane. [Four-register code](../TDCSG/Walls/ErasureCodeQutrit.lean)

In branch $b$, one word of each pair contributes. Order the two physical
output labels by placing the image of $b$ first. This ordered pair is
the syndrome. The first label occurs an odd number of times and the
second an even number of times. Both occur for every nonconstant pair.
In the block case a single surviving label determines the whole unordered
pair, even when the second label occurs zero times. Read the first label
as zero, insert zero at $i$, and complement if necessary to restore the
representative with first bit zero.

Perform this relabeling coherently on the basis tuples. Each branch
becomes the logical state tensored with its syndrome, scaled by
$1/\sqrt2$. Tracing out the syndrome and summing the two branches restores
every logical outer product, including off-diagonal ones. The same decoder
works for every allowed pair of conditional words at that position.
[Decoder guide](proofs/walls-erasure-code.md) ·
[Recovery identities](../TDCSG/Walls/ErasureCodeRecovery.lean)

![The three qutrit complement pairs and the extra block pair, beside the ordered survivor equality classes and the sharp free-placement dimensions](figures/walls/15-erasure-qutrit.svg)

The full four-register basis also occurs in
[Grassl, Beth and Pellizzari's erasure code](https://arxiv.org/abs/quant-ph/9610042).
[Migdał and Banaszek](https://arxiv.org/abs/1107.3786) study loss of one
particle under collective $\mathrm{SU}(d)$ noise. Here the extra error
relabels sites, and the condition for retaining the constant pair is
the intersection pattern of the two-site images.

### One known erasure with arbitrary collective site phases

For $N=2t\ge4$ ordered binary registers at any distinct sites, allow
one common permutation and a unit phase for each input site, applied
identically on every survivor. The largest logical dimension under
the conditional scalar compression equations is
$\binom{2t-1}{t}=\tfrac12\binom{2t}{t}$. This gives three logical
states at four registers and ten at six. Varying the relative phase
at fixed output sites isolates each survivor weight of an arbitrary
complex encoding. An occupied weight gives the upper bound.

Pair each balanced binary word with its complement to attain the
bound. After conditioning on the erased bit, each logical column
has the same phase and the two label counts $t-1,t$. The counts
order the syndrome, so one coherent decoder per flagged position
recovers every logical matrix entry, including the off-diagonal
ones, for all distinct input sites. The code also works for
collective errors induced by spin lifts on one moving-frame line.
Sharp capacity for those lifts depends on their jointly available
permutations and relative phases.
[Channel and proof](proofs/walls-collective-phase.md) ·
[Independent review](proofs/referee-report-entropy-phase.md)

### Two flagged losses on the adjacent squares

The [two-harmonic smooth twists](proofs/smoothing-fourier-orbit.md)
have a six-site orbit of two squares sharing an edge at orders
three and four. On one moving-frame spin line, an unknown common
lifted word acts on ordered registers. If two positions are lost
and flagged, six registers are necessary and sufficient for one
qubit. The same threshold holds if one unknown position receives
an independent lifted word and all registers survive.

The encoder matches two triples using just three input sites.
It works for arbitrary common site permutations and phases, even
with an arbitrary local fault in the unflagged model. Lean verifies
the six-register scalar overlap tests and proves that the actual
forward words at both tuned orders supply the opposite quarter
phases and triple transport needed for the five-register obstruction.
The channel reduction, recovery construction and 1,800-dimensional
syndrome bound on this encoder's unflagged error span have written
proofs.
[Channel and proof](proofs/walls-matching-code.md) ·
[Lift review](proofs/referee-report-square-lift.md) ·
[Code review](proofs/referee-report-fourier-matching.md)

## 25. A common word on two critical chords

**Two-site threshold.** The quadrant $\mathbb N^2$ and either one-sided
Penrose graph admit injective assignments of ordered pairs with a bounded
common word on every edge exactly when $r\ge R$. At each vertex the sites
can be chosen distinct in the closed disk union. At $R$ the budgets are
24 letters per grid edge and 288 per Penrose edge. These are upper bounds.

Here one list of letters acts on both sites. At each letter the sites
test their own current distances from its centre. Both, either or neither
may turn. A word fixing a site can move it in the middle of the motion.
We count the whole list, including letters idle at one or both sites.
[Definitions](../TDCSG/Walls/PairedChordBasic.lean)

### Advancing just one index

On the second rotated copy of the critical chord, put
$$
 H_2(t)=1+\zeta^2(tE-1),\qquad c=3-2\varphi,\quad L=4-2\varphi,
 \qquad P_i(x)=H_2(c+L\{x+i\tau\}).
$$
Braces take fractional part. The grid point $(i,j)$ is encoded as
$(P_i(x),-P_j(y))$ for arbitrary fixed real phases $x,y$. Each sequence
is injective since $\tau$ is irrational. The first lies in the right
disk and the second in the left.

Use lowercase letters for clockwise turns about the left and right
centres, respectively $a,b$, and capitals for inverses. Read from left
to right. Let $W_I$ start with `bb`, concatenate the following blocks
in the order of the digits of $I$, then end with `BB`.
$$
  U_1=\mathtt{BabAABAB},\qquad U_2=\mathtt{abaaBAbb},\qquad
  U_3=\mathtt{abaBAB}.
$$
On the moving window this implements a rotation of the normalized
parameter by $\tau$. Write $v=13-8\varphi$, $w=5-3\varphi$.

| Starting $t$ | Word | Length | Change of $t$ |
| --- | --- | ---: | --- |
| $[c,v)$ | $W_{31}$ | 18 | $L\tau$ |
| $[v,w]$ | $W_{313}$ | 24 | $L\tau-L$ |
| $(w,c+L)$ | $W_{323}$ | 24 | $L\tau-L$ |

The segment checks include both endpoints of each row. At $v$ the
first word would reach the excluded upper endpoint, so use the second
to reach $c$. All three words fix **every** $-H_2(u)$ for
$c\le u\le c+L$. For example, on that interval the active letters of
block 3 are `abBA`, which cancel. At the moving site all six letters
of that block act. Activation at both endpoints suffices by convexity.
For an idle test the proof puts the second endpoint strictly outside
and a point beyond it on the same line inside.
[Word certificates and masks](proofs/walls-paired-chord.md) ·
[Exact tests](../TDCSG/Walls/PairedChordCheck.lean)

Thus the word advancing index $i$ can be chosen before either $y$ or
$j$ is known. Exchanging the two centres conjugates the action by
negation and yields the other control. The two sites are distinct since
one can move while the other returns to its starting point.
[Track control](../TDCSG/Walls/PairedChordTrack.lean)

![Exact advancing and returning turn paths and masks at the critical radius, beside the phase return and independent quadrant moves](figures/walls/13-paired-tracks.svg)

### From the grid to the Penrose graph and back

Index a vertex by the two floors of three times its real and imaginary
coordinates. Send each integer $m$ to $2m$ for $m\ge0$ and to $-2m-1$
otherwise. Each half-open cell has diameter $\sqrt2/3<1/2$. Distinct
vertices on one side are at least half a unit apart, so these indices
are injective on that side. Along a unit edge each floor changes by at
most three and each natural index by at most six. One can move in the
grid a coordinate at a time, reversing and inverting letters for a
backward step. The resulting budget is $12\cdot24=288$.
[Index and transport](proofs/walls-paired-penrose.md)

Conversely the sampled quadrant of Section 21 uses at most ten Penrose
edges per step. Below $R$ even one injective row is impossible. It
would lie in the finite product of the two starting orbits, even for
sites chosen anywhere in the plane. Above $R$ use Section 22's chart
at parameters zero and one. The orbits are disjoint and the same
edge word works at both sites. Sampling gives the grid as well.
[Grid threshold](../TDCSG/Walls/PairedChord.lean) ·
[Penrose threshold](../TDCSG/Walls/PairedPenrose.lean)

## 26. Recovering a displacement from two orbits

Fix a side and the selected coordinates $p(x),u(x)$ of Section 22.
There is a Borel embedding $F=(F_1,F_2)$ of the whole plane into pairs
of distinct sites in the closed disk union with all the following
properties exactly when $r\ge R$.

1. For any $x,y$, equality $u(x)=u(y)$ is equivalent to the existence
   of a single disk word taking $F(x)$ to $F(y)$. The same equivalence
   holds if each site can use its own word.
2. No two words can simultaneously take $F_1(x)$ to $F_2(y)$ and
   $F_2(x)$ to $F_1(y)$, even when $x=y$.
3. At equal residuals and adjacent selected addresses a single word
   of uniformly bounded length suffices. At $R$ the bound is 288.

The image is Borel and the inverse on it is Borel. The edge bound
applies in particular to the vertices and to every sufficiently small
common translation of the graph. At arbitrary displacements the
choice of nearest address matters. Restriction to the vertices gives
necessity by Section 25.
[Orbit laws](../TDCSG/Walls/PairedPlaneFoldBasic.lean)

### Two phases for one residual

At $R$ use the two indices of $p(x)$ from Section 25 and let the phases
encode $u(x)$. At index zero the two sites are $a+tv$ and $-a-t'v$,
where $a=H_2(c)$ and $v=L\zeta^2 E\ne0$. Choose
$t=1/2+s$, $t'=1/2+\alpha s$ with $|s|<1/2$ and $0<\alpha<1$.

Every unrestricted word has a fifth root of unity as linear part and
a projected integer label as constant term. Two translations preserving
the roles and taking parameter $s$ to $s'$ must have components along
$v$, in units of $v$, equal to $s'-s$ and $-\alpha(s'-s)$. Choose
$\alpha$ outside the countably many values $-b_2/b_1$ for components
$b_1,b_2$ of possible translations along $v$ with $b_1\ne0$. Then $s'=s$. For translations exchanging
the roles the equations instead determine $s+\alpha s'$ and
$\alpha s+s'$. Since $1-\alpha^2>0$, discard at most one starting
parameter per translation pair. A nonidentity rotational part turns
either line to a nonparallel line. Its possible intersections with the
two target lines cost only countably many more starting parameters.
The remaining uncountable Borel set admits a Borel isomorphism from
the residual plane. [Paired transversal](proofs/walls-paired-transversal.md)

Reach each indexed site from index zero using the critical words.
For any proposed orbit match, travel out from the first origin, apply
the matching word and return to the second origin. Delete idle letters
along each trajectory. The resulting unrestricted matches enforce the
phase tests above. Equal residuals conversely permit travel between
any two index pairs by common grid words. At fixed phases, injectivity
of the tracks recovers the indices, hence the address. All evaluation
maps are Borel, including the dependence on the countable indices.
[Critical construction](../TDCSG/Walls/PairedPlaneFold.lean)

Above $R$ use the chart of Section 22 at $u(x)+2$ and $u(x)-2$.
The two parameter ranges are disjoint since $|u(x)|\le\tau<1$.
A common word carries the two sites between addresses at fixed residual.
In both constructions the pair of orbit labels retains the residual
while allowing the address to vary. The exact Borel inverse on the
image gives no finite measurement tolerance. Section 23 supplies a
separate error estimate above $R$ for its affine encoding.
[Plane encoding guide](proofs/walls-paired-plane-fold.md)

## 27. Moving a binary alphabet

At the critical radius $R$, four registers can encode four logical states
if the alphabet is free to stay put. Require instead that its two sites
travel together along the edges of the grid or a Penrose graph. The
maximum falls to three, even if we choose the amplitudes separately at
each vertex.

**Joint threshold.** Use the interior action and the error model of
Section 24. Assign distinct sites in $D_r$ to the two symbols at each
vertex, injectively as an ordered pair, with a uniform bound on the
length of a common word per edge. For even $N\ge4$ registers, such an
assignment supporting logical dimension $K$ exists exactly when
$$
 r\ge R,\qquad K\le 2^{N-2}-1.
$$
This holds on $\mathbb N^2$ and on either one-sided Penrose graph.
The dimension bound holds at **every vertex** of every such assignment.
Conversely, Section 25 supplies the transport and the nonconstant
complement pairs of Section 24 give one amplitude matrix for the whole
graph. Keep any $K$ of its columns. Relative to free placement the
loss is exactly one dimension for $R\le r<S$. At and above $S$ the
maxima agree. The equations test the logical state at a given vertex.
They impose no recovery of that vertex after an unknown word.
[Joint theorem](../TDCSG/Walls/BlockCapacity.lean)

### How far can a block travel?

The stabilizer of a site consists of the disk permutations fixing it.
In a block $\{p,q\}$ the stabilizers coincide. Indeed a permutation
fixing $p$ makes the image meet the original set, so must preserve the
set and fix $q$ as well. The same argument starts at $q$.

**Growth bound.** For any distinct $p,q$ with equal stabilizers, at most
$A(M+1)$ ordered images of $(p,q)$ are reachable by common words of
length at most $M$. The constant $A$ may depend on $p,q,r$.
[Linear growth](../TDCSG/Walls/BlockGrowth.lean)

Conjugating by a prefix shows that every letter moves both current sites
or fixes both. Delete the letters fixing both. The remaining rotations
act on the pair as a single unrestricted motion. In particular the
displacement takes at most five values $\zeta^j(q-p)$. Fix one such
value $v$ and compare two images $(x,x+v)$ and $(x+\delta,x+\delta+v)$.
[Five orientations](../TDCSG/Walls/BlockOrbit.lean)

Suppose $\delta=tv+e$ with $0<t<1/2$ and
$4(|r|+1)|e|<t|v|^2$. When $r<|v|$ require also
$|\delta|<|v|-r$. If the first pair moves under one letter, work
relative to its centre. Both endpoints are in the closed disk, so
$$
 |x+tv|^2\le r^2-t(1-t)|v|^2.
$$
Since $r+|x+tv|\le 2(|r|+1)$, the distance to the boundary exceeds $|e|$. Hence $x+\delta$
is strictly inside. If fixed it must be the centre, and its distinct
fixed partner must be outside. This gives $r<|v|\le r+|\delta|$,
contradicting the extra condition. Reversing both segments and
interchanging the pairs handles the opposite discrepancy. The hypotheses
survive joint rotation. Every word therefore acts on these four points
by one rigid motion. [Cone argument](../TDCSG/Walls/BlockCone.lean)

Take a word $g$ carrying the first pair to the second. Applying $g^m$
to both shows that the segments at steps $m,m+1$ have equal displacement.
This displacement is always $v$, so the common rotation factor of $g^m$
on the two original segments is one. Consecutive first endpoints then
differ by $\delta$. Boundedness of the orbit forces $\delta=0$.

### Counting in one real coordinate

For $|\delta|<|v|/2$ and subject to the same extra condition when $r<|v|$,
the preceding exclusion gives
$$
 |\delta|\le (|v|+4(|r|+1))\,|\operatorname{Im}(\delta/v)|.
$$
Otherwise choose the direction of comparison making
$t=\operatorname{Re}(\delta/v)\ge0$. The triangle inequality gives
$4(|r|+1)|\operatorname{Im}(\delta/v)|<t|v|$, putting $\delta$ in
the excluded cone. [Projection estimate](../TDCSG/Walls/BlockProjection.lean)

Each first endpoint has the form $\zeta^d p+P(a)$ with
$|P^*(a)|\le |1-\zeta^2|M$ for a word of length at most $M$. At fixed phase $d$ the golden
minimum of Section 4 separates distinct endpoints by at least
$|1-\zeta|/(50(M+1))$. Cover the bounded orbit by finitely many small
balls where the projection estimate applies. In each ball and phase
the coordinates $\operatorname{Im}(x/v)$ lie in a bounded interval
and are separated by a constant times $1/(M+1)$. Counting along that
interval and summing over balls, phases and orientations gives the
growth bound. [Counting proof](proofs/walls-block-count.md)

From any grid vertex an $L$ by $L$ square supplies $L^2$ different
ordered images within $2LB$ letters for edge budget $B$. This contradicts
linear growth for large $L$. Each Penrose vertex connects to the
sampled grid of Section 25, so conjugation gives the same obstruction.
Thus the two-site set at every vertex has two images meeting in exactly
one site. Section 24 now gives the upper dimension bound.
[Transport proof](../TDCSG/Walls/BlockTransport.lean)

### The midpoint at equality

A pair with equal stabilizers and infinite ordered orbit must satisfy
$$
 r^2\ge R^2+|q-p|^2/4.
$$
Indeed whenever both sites move, the parallelogram identity puts their
midpoint in the concentric disk of radius $\sqrt{r^2-|q-p|^2/4}$.
Omitting common fixed steps therefore realizes every resulting midpoint
at this smaller radius. For each midpoint there are at most five possible
ordered pairs. An infinite orbit forces an infinite midpoint orbit and
hence a reduced radius at least $R$. At equality $r=R$ every such
distinct pair has finite orbit. The linear estimate above applies even
when this argument leaves finiteness open.
[Midpoint theorem](../TDCSG/Walls/BlockMidpoint.lean) ·
[Proof guide](proofs/walls-block.md)

## 28. Joint recovery of the residual and logical state

Use the interior action and the paired Borel encoding $F$ of Section 26.
Write $u(x)$ for the displacement from the selected nearest Penrose vertex.
One Borel function recovers $u(x)$ and the order of the two sites, even
when a different unknown disk word acts on each site. Enumerate two words
and a choice of order, and take the first test that carries the observed
pair into $F(\mathbb C)$. The actual inverses ensure a successful test.
Every success gives two orbit comparisons, which force the same order
and residual. The fold image and the set of observations first accepted
by each test are Borel. This construction uses exact site labels and
membership in the Borel fold image.
[Pair decoder](../TDCSG/Walls/HybridPairDecoder.lean)

Use $F(x)$ as the alphabet for the nonconstant complement code of
Section 24. Fix one known erased position. An unknown common disk word
acts on the survivors, with a word allowed for each value of the erased
bit. The normalized surviving word has even weight and both symbols
occur. The site of odd multiplicity is the image of the erased bit, so
the two sites in odd-then-even order determine the syndrome. Decoding
the survivor basis separates the logical index from this ordered pair.
The pair decoder gives a Borel readout of $(u(x),b)$ on each branch,
where $b$ is the erased bit.

**Joint recovery.** For any even $N\ge4$ one decoder for the known erased
position works at every $x$ and for all allowed words. It retains $u(x)$
as classical information and recovers all logical matrix units in dimension
$2^{N-2}-1$. For an event $U\subseteq\mathbb C$, restrict the syndrome
trace to syndromes with residual in $U$. Each of the two erased-bit
branches then contributes half the original unit when $u(x)\in U$.
For a finite classical mixture with logical matrices $M_a$ at points $x_a$,
the output on $U$ is $\sum_{a:\,u(x_a)\in U}M_a$. In particular, the
four-register qutrit preserves all nine matrix units. Combining this result
with the pair-fold threshold gives existence exactly for $r\ge R$ when
bounded Penrose-edge transport is part of the encoding.
[Joint decoder](../TDCSG/Walls/HybridErasure.lean) ·
[Proof guide](proofs/walls-hybrid.md)

The trace keeps a term between two survivor basis tuples only when their
ordered syndromes agree. Thus it removes every term between distinct
residuals. Even at a shared residual it removes terms between different
syndromes. The original address is ambiguous under a common word because
any two Penrose vertices have residual zero, and one common word can
carry the pair of sites at one vertex to the pair at the other. The
logical recovery equations cover collective errors on the survivors.
The independent-word guarantee applies to the two-site readout.
[Independent review](proofs/referee-report-walls-hybrid.md)

## 29. Three sites with equal stabilizers

Use the interior action for two disks of the same radius $r$ and the
same rotation order $n\ge2$. Three distinct sites whose stabilizers
coincide have finite ordered orbit at every $r$. At every reachable
configuration, a letter moves all three sites or fixes all three.
Removing the letters that fix them gives a common affine motion,
with an $n$th root of unity as its linear part.
[Triple finiteness](../TDCSG/Walls/TripleShift.lean)

Fix one orientation and suppose two attainable triples differ by a
short nonzero translation $\delta$. A cut at $\delta$ is a closed
disk of radius $r$ containing the first triple with its translated
copy strictly outside. Without a cut, replay the moving turns of a
word between the triples on the translated copy. Whenever a turn
moves the first triple, the pulled-back disk contains all three sites
and at least one translated site. If all translated sites were fixed,
the only one inside would be at the centre and the rest would be
outside. A pair distance $d$ would then satisfy
$r<d\le r+|\delta|$. Choose $|\delta|$ below every positive gap $d-r$
among the three distances. This forces a noncentral site inside the
disk, so the turn moves all three translated sites. The word therefore
advances the translated copy by another $\delta$. Iterating would
give an unbounded sequence of attainable sites, so a cut must exist.
Reversing the comparison gives a cut at $-\delta$.
[Replay](../TDCSG/Walls/TripleReplay.lean)

For opposite cuts at centres $c$ and $d$, the perpendicular bisector
of $c$ and $d+\delta$ separates the triple from its translate. If
such shifts tend to zero, a subsequence of the bisectors' unit normals
converges. The three sites then have equal projection on the limit
normal. The centres $c$ also have a convergent subsequence, and both
cut inequalities put the three sites on the circle of radius $r$
about its limit. A line meets a circle in at most two points. Thus
distinct attainable offsets in one orientation are separated by a
positive distance. Boundedness and the finitely many orientations
give the result.
[Disk cuts](../TDCSG/Walls/TripleCuts.lean) ·
[Proof guide](proofs/walls-triple.md)

**One-register point codes.** At order five, if distinct sites $p,q$
have equal stabilizers and the orbit of $p$ is infinite, then their
orbits are disjoint. If a word $g$ took $p$ to $q$, conjugation would
give $gq$ the same stabilizer as $q$. Injectivity gives $gq\ne q$.
Triple finiteness would then force $gq=p$. A swap requires linear
part $-1$, which is excluded for a fifth root of unity.

The Knill–Laflamme equations for unknown disk words on a point code
require disjoint site orbits and equal stabilizers. With one infinite
orbit, they are equivalent to distinct sites with equal stabilizers,
and the code has at most two symbols. The two-site criterion is
conditional on the given sites. Whether any such pair in the disk
union has infinite orbit for $R<r<S$ remains open.
[Point code theorems](../TDCSG/Walls/Triple.lean) ·
[Independent review](proofs/referee-report-walls-triple.md)

## 30. Prescribed rotations and point stabilizers

Use the interior action with equal orders $n>1$ and common radius $r>0$.
If the orbit of $p$ approaches the left centre and that centre has dense
strict orbit, active words from $p$ can approximate every point in the
closed union with any prescribed $n$th root of unity as linear part.
In particular, the endpoints of active translations are dense.
[Prescribed rotation](../TDCSG/Walls/PhaseSeparation.lean)

For a strict target from the left centre, choose a path at a smaller
radius. A full orbit path brings $p$ arbitrarily close to the centre.
Insert a power of the left turn at the start of the smaller-radius path
to correct the total linear part. This power fixes the centre and its
entire correction uses radius zero. The missing radius gives enough
room to replay the corrected path from the nearby point. The endpoint
error equals the initial distance to the centre.

Suppose $p$ has dense orbit and every conjugated disk turn fixing another
site $q$ in the closed union also fixes $p$. This implication persists under
common words by conjugation. A turn active at $p$ preserves the
distance between the two sites. A noncentral point in the active disk
moves, forcing the other site into that disk. A turn started at the
centre preserves the distance also when the other site is fixed
outside. Following a path into a punctured neighbourhood of the left
centre now bounds the separation by $r$. Hence even an active turn
at the centre admits replay at both sites. The dense set of translations
from $p$ then puts the translate of the entire closed union by $q-p$
inside that union. Compactness forces $q-p=0$ by maximizing projection
in the direction of the translation.
[Separation proof](proofs/walls-phase-separation.md)

The hypotheses hold throughout the closed union strictly above the
universal infinitude threshold for admissible equal orders. At orders
five and seven they also hold at the exact endpoints. Given distinct
sites, a conjugated disk turn fixes either prescribed site and cycles the
other through $n$ sites. For each fixed alphabet of at least two distinct point labels,
the identity and one other permutation already suffice to violate the
Knill–Laflamme equations. Repeated labels fail the identity test.
The two permutations fit in some finite
word ball. The bound can depend on the alphabet, since every fixed
finite word ball admits arbitrarily large finite point alphabets.
[Threshold and code results](../TDCSG/Walls/PhaseSeparationThreshold.lean) ·
[Finite-budget codes](../TDCSG/Walls/FiniteErrors.lean) ·
[Independent review](proofs/referee-report-walls-phase.md)

**Order ten at the overlap threshold.** For $r\ge U_{10}=\sqrt{34-14\sqrt5}$,
the exact frame criterion gives translation endpoints dense in the closed
overlap from each active site. Under the same supposition about conjugated
turns, companions of those endpoints must pass both disk tests, giving
the compactness contradiction on the overlap. Thus a conjugated turn
cycles any active $p$ through ten sites while fixing any $q\ne p$ in
the plane. At two this applies throughout the closed union, including
the centres and rims. The same pair of errors obstructs every fixed
alphabet with at least two symbols and one active site.
[Cycling and code theorems](../TDCSG/Walls/PhaseSeparationTen.lean) ·
[Proof guide](proofs/walls-phase-ten.md) ·
[Independent review](proofs/referee-report-walls-golden-isotropy.md)

**Separation from interior.** At equal order $n>1$, nonempty interior of
the orbit closure of $p$ suffices for a conjugated turn fixing any
distinct $q$ in the plane and cycling $p$ through $n$ sites. More
precisely, a common word sends $p$ into one closed disk away from its
centre and sends $q$ strictly outside that disk. If every such disk test
transferred to $q$, the simultaneous itineraries would have finitely
many possible displacements. Within any one displacement, replay of a
small shift would force a bounded set to contain a nonzero translate of
itself. At every equal order $n\ge8$, the radius-two density theorem
gives this hypothesis throughout the closed union for every $r\ge2$,
including the centres and rims. At eight and twelve the same separation holds
for $r>U$ whenever $p$ is active, with $q$ anywhere in the plane.
[Cone proof](proofs/walls-pair-cone.md) ·
[Annulus separation](proofs/walls-spin-kl-annulus.md)

### Finite support for superposed codewords

Take a single register with the sites as an orthonormal basis. The error
is any phase-free disk permutation and all positions are retained.
Encode $d\ge2$ logical symbols by orthonormal superpositions of $k$
listed sites. If the stabilizer of each listed site moves every other
listed site to at least $n>1$ distinct images, exact correction requires
$$
k(k-1)>n d(d-1).
$$
The stabilizer images may lie outside the list. An exact finite average
of the compressed permutation matrices singles out the fixed site.
Each other finite stabilizer orbit contributes a block of weight equal
to the inverse of its full size. Infinite stabilizer orbits give zero
columns. The trace bounds the total contribution of these blocks. At
equality the code would contain the indicator of every complement of a
singleton, which forces the code to contain all $k$ site states.
[Support theorem](../TDCSG/Walls/Suborbit.lean) ·
[Proof guide](proofs/walls-suborbit.md) ·
[Independent review](proofs/referee-report-walls-suborbit.md)

For a qubit this gives at least four sites at the fivefold endpoint,
five at the sevenfold endpoint and six at tenfold radius two, in each
case throughout the closed union and for every larger radius. The
same inequality applies from radius two for every equal
order $n\ge8$. Within the active core, it gives
at least five sites at eight and six at twelve for $r>U$, and at least
six at ten from $U_{10}$ including equality.
[Annulus support bounds](proofs/walls-spin-kl-annulus.md)

At every admissible equal order, infinite suborbits exclude all
square-summable codes of dimension at least two from the sufficient
radius in [Section 34](#34-phase-free-errors-on-one-register). At ten
the exclusion starts at forty, and the existence of a superposed code
for $2\le r<40$ remains open.
[Permutation equations](proofs/walls-permutation-kl.md)

## 31. Sharp fidelity for one known erasure in infinite dimension

Take $N\ge1$ registers with orthonormal basis labels in an arbitrary
alphabet $A$. An isometry encodes the logical Hilbert space $\ell^2(\mathbb N)$
into $\ell^2(A^N)$. The decoder knows which register was erased and applies
a fixed isometry to the surviving tuple. The erased label stays in the
environment. The loss in this section consists of the erasure alone.
[Isometric decoder model](proofs/walls-erasure-decoder.md)

Let $F_i(p)$ be the probability that the decoded logical system and its
reference pass the test for their original joint pure state after loss
of position $i$. The tested states are
$\sum_j\sqrt{p_j}\,|j\rangle|j\rangle$ with nonnegative weights summing to
one on finitely many labels of the chosen logical basis. Then

$$
\min_i\inf_p F_i(p)\le 1-\frac1N.
$$

The same proof bounds $\sum_i\inf_p F_i(p)$ by $N-1$. It also gives one
finite reference with total fidelity $\sum_i F_i(p)$ below $N-1+\varepsilon$
for every $\varepsilon>0$. The worst fidelity is an infimum. These test
states suffice for an upper bound when the worst case includes a larger
reference class.
[Upper bound](../TDCSG/Walls/ErasureDecoderBound.lean) ·
[Finite-reference proof](proofs/walls-infinite-erasure.md)

For the upper bound, project each decoded basis state onto the correct
logical label, leaving an environment vector $v_{ij}$. The fidelity is
$\|\sum_j p_j v_{ij}\|^2$, since both the reference and the ideal logical
state use square-root weights. Stack the vectors over loss positions and
take the nearest point to zero in the closed convex hull of the stacks.
After restricting the erased labels to a finite set $F$, each physical
tuple outside $F^N$ contributes to at most $N-1$ positions. Bessel's
inequality makes the encoded mass on $F^N$ tend to zero along the logical
basis. The nearest-point inequality, followed by removal of the label
restriction, bounds the squared norm of the nearest point by $N-1$.
Finite convex combinations give the stated fidelity bounds.
[Environment projection](../TDCSG/Walls/ErasureDecoderState.lean) ·
[Convex hull bound](../TDCSG/Walls/InfiniteErasure.lean)

The upper bound is attained by a **single excitation**. Add a vacuum
label and encode a logical basis state as the uniform coherent sum of
its excitation at each of the $N$ positions. If it survives, the decoder
returns its logical label and stores its location in an ancillary state.
The successful environment vector is independent of the logical label,
so superpositions and their reference correlations survive on that
branch. If the excitation was erased, the decoder returns a failure
flag. The two branches have squared norms $1-1/N$ and $1/N$. The same
encoder and fixed decoder at each position attain $1-1/N$ for every
finite reference tested in Lean, including fidelity zero at $N=1$.
[Single-excitation encoder and decoder](../TDCSG/Walls/SingleExcitation.lean) ·
[Independent review](proofs/referee-report-walls-infinite-erasure.md)

## 32. A single excitation under independent disk words

Use the interior action with admissible orders $m,n$ and a common
radius $r>0$. The orders can differ. Let $T$ be the first radius at
which every orbit in the closed union is infinite. A set $A$ of
point labels has a **common syndrome** if for any two disk words
$g,h$ and any $x,y,z\in A$,

$$
g(x)=h(y)\quad\Longleftrightarrow\quad x=y\ \text{and}\ g(z)=h(z).
$$

This is equivalent to the Knill–Laflamme equations for every finite
error family on the same labels. Within the open union there exists
an open ball with a common syndrome exactly when $r<T$. The same
criterion holds for a measurable set of positive planar area within
the closed union.
[Syndrome set theorem](../TDCSG/Walls/SyndromeBall.lean) ·
[Proof guide](proofs/walls-syndrome-ball.md)

Below $T$, choose a finite-orbit point in the open union. Nearby
points also have finite orbits. Choose one whose whole orbit misses
the two boundary circles, using countability of the group and area
preservation. Finiteness supplies a ball on which every word acts by
an affine isometry. Two distinct points in this ball distinguish
affine isometries that agree at its centre. Shrink around the second
point so that distinct images of its centre give disjoint image
balls. The resulting ball has the common-syndrome property. Conversely,
an infinite orbit of one point of a positive-area code would give
infinitely many disjoint images of the entire set with the same
positive area inside the bounded union.

Place the vacuum and the countably many logical symbols of the
single-excitation code inside such a ball. A fixed unknown disk word
may act independently on each register. Each received site determines
its original symbol and the image of the vacuum under that register's
word. After one known erasure, a surviving excitation therefore has a
unique logical label, position and vector of surviving vacuum images.
The decoder outputs that logical label and retains the other two
values in its environment. Every other survivor tuple produces the
failure flag with the tuple retained in a separate environment label.
The assignment is injective on the full survivor basis, so it extends
linearly to an isometry. The erased site itself remains inaccessible.
[Disk placement and decoder](../TDCSG/Walls/DiskExcitation.lean)

For any $N\ge1$, choose this encoder and the decoder for each known
erasure position before the words are given. For every tuple of words,
every erasure position and every finite reference of Section 31, the
entanglement fidelity is exactly $1-1/N$. The $N-1$ surviving excitation
positions share an environment vector independent of the logical
symbol, while loss of the excitation gives failure. At $N=1$ the
survivor tuple is empty and fidelity is zero. The upper bound follows
from the identity tuple of words in the erasure-only model. The proof
uses exact complex basis labels. The positive-area obstruction concerns
the whole label set. The actual encoding uses countably many points,
and sparse placements require separate analysis in regimes outside
[the stabilizer separation theorem](#30-prescribed-rotations-and-point-stabilizers).
[Fidelity theorem](../TDCSG/Walls/DiskExcitationFidelity.lean) ·
[Decoder guide](proofs/walls-disk-excitation.md) ·
[Independent review](proofs/referee-report-walls-disk-excitation.md)

## 33. Exact correction with spin lifts on one register

Turn the two closed disks of radius $r>0$ about $-1,1$ with equal
order $n$. Write $T_n$ for universal infinitude on the closed union
and $U_n$ for universal infinitude on the closed overlap. Choose one
complex amplitude per site in the first line of its moving frame. The
site Hilbert space uses counting measure. Every unknown spin lift $G$
acts as $|x\rangle\mapsto s_G(x)|gx\rangle$, where $g$ is the planar
permutation and $s_G(x)$ is a unit phase. The relative error for two
lifts $G,H$ is the lift $G^{-1}H$.
[Moving-frame lift](../TDCSG/Family/SpinKernel.lean) ·
[Site unitary and error equations](../TDCSG/Walls/SpinKLBasic.lean)

For $n=5$ or $n\ge7$, every alphabet that embeds into $\mathbb C$ has
orthonormal code columns satisfying exact Knill–Laflamme for $0<r<T_n$.
The columns can be distinct point kets in one open ball. They have a
common syndrome and the same answers to all transported closed-disk
tests, so each fixed lift has the same phase on all labels. At $r\ge T_n$,
two or more columns are impossible even with arbitrary square-summable
support in the closed union. The threshold equals $2\sqrt{4-\sqrt5}$
at five, $\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}$ at seven, and two at
every order from eight on. The model tests exact scalar compression
for unrestricted lifted words on one register on the first moving-frame
line, with no erasure.
[Exact spin threshold](proofs/walls-spin-kl.md) ·
[Lean code classification](../TDCSG/Walls/HeightConsequences.lean) ·
[Independent review](proofs/referee-report-supercritical-height.md)

A transported full turn fixes the plane and supplies a sign for one
disk test. Products of the corresponding two-outcome projections select
the sites agreeing on any finite bank of tests. Dominated convergence
then gives scalar compression on each full signature class. At any
site whose signature is unique, orthogonality and equal mass force both
amplitudes of a logical pair to vanish. At the first-infinite-orbit
radius every infinite-orbit site has this property. At order ten it
holds throughout the active core from $U_{10}$ onward, even when
$r<2$ and codes on other sites still exist. At eight and twelve, active
amplitudes vanish for $r>U_n$. These sitewise obstructions hold
regardless of support elsewhere. At radius two the active core is the
entire closed union, including both centres and the rims.
[Signature projections](../TDCSG/Walls/SpinKLSign.lean) ·
[Transported disk tests](proofs/walls-spin-sites.md) ·
[Annulus review](proofs/referee-report-supercritical-annulus.md)

For a seed in the closed union, either square root of a reachable
frame slope occurs as a lift phase at the corresponding endpoint.
A full turn in a disk containing the seed exchanges the two choices.
At ten, from $U_{10}$ onward the six exceptional closed orbits have
return phase groups of orders $20,4,4,4,10,10$. Every other active site has
exactly the two signs.
[Spin phase classification](proofs/walls-spin-sites.md#prescribing-a-phase) ·
[Independent review](proofs/referee-report-walls-spin-kl.md)

### Comparing two literal lifts

Coherent control of two lifted words with a common endpoint gives a
selector whose optimum reads their relative spin phase. For a transported
membership test, compare a reference word with the same word preceded
by the full-turn probe. The real setting separates hit and miss under
absolute optimum error strictly below $1/18$ with no third flag, or
$1/24$ with the balanced flag. One calibrated exact setting suffices
for closed-word phases at known order. An unconditional probe also
reads membership with a coherent superposition of the seed and a site
outside both disks and a projection onto that same state. A single-site
doublet can read the squared phase and loses a scalar sign.
[Literal-word selectors](proofs/walls-spin-selector.md) ·
[Independent review](proofs/referee-report-gate-spin.md)

### 33.1. Both moving-frame polarizations

At order ten and $r\ge U_{10}$, remove the six exceptional closed
orbits from the active core. Every remaining core site supports an
exact qubit on its two moving-frame coordinates. For every code with at
least two orthonormal columns, those same six orbits have zero amplitude
even when the rest of the square-summable support lies anywhere in the
plane. Any occupied site in the core bounds the logical dimension by two.
The core equals the closed union from $r=2$. The classification includes
both threshold equalities and uses closed disk tests throughout.
[Doublet proof](proofs/walls-spin-doublet.md) ·
[Independent review](proofs/referee-report-rectangle-doublet.md)

At a regular starting site the endpoint determines the affine slope
$s^2$. Multiplying the lower output component by this slope returns the
spinor up to the common phase $s$. A single phase convention gives this
rule on the regular core, with relative discontinuity at every site even
when restricted to one orbit. A choice on one countable orbit is Borel
on that orbit. Every positive-area completed-measurable core patch
contains a full tenfold cycle of actual lifts. This excludes even
almost-everywhere measurability of a gauge on such patches and gives
full relative outer measure for each color of a root-valued gauge.

With a classical pixel label and the observed spin projector, unbounded
words force optimal worst-case pure-state fidelity $1/2$ from a known
active seed whenever a pixel contains a nonempty relatively open core
patch. For countable measurable pixel records the same bound holds for
almost every active seed, including when its pixel has empty relative
interior.
[Decoder and regularity](proofs/walls-spin-doublet.md#the-decoder) ·
[Area and pixel fidelity](proofs/walls-spin-resolution.md) ·
[Independent review](proofs/referee-report-fold-resolution.md)

### 33.2. A quantum reference at one pixel

At order ten and $r\ge U_{10}$, fix a known active seed.
Send an unencoded qubit and $m$ reference spins
through the same unknown lift. The reference is independent of the
qubit and may be internally entangled. The decoder receives the
classical pixel label and one copy of the joint state. No register
is lost. Its optimal guaranteed pure-state fidelity is
$$
F_m=\begin{cases}
(1+\cos(\pi/(m+2)))/2 & 0\le m\le8,\\
1 & m\ge9.
\end{cases}
$$
One pixel containing a nonempty relatively open core patch suffices
for every active seed. With countably many measurable labels and
measurable singletons, the formula holds almost everywhere on the
core. The lifts realizing all ten slopes in one pixel can have
different endpoints.

Group a pure reference by the number of zeros modulo ten in the
moving frame. Let $a_j$ be the norm in class $j$. Discarding the
joint charge while keeping the data bit preserves populations and
multiplies both coherences by $\sum_j a_j a_{j+1}$, with cyclic
indices. Two equatorial inputs averaged over ten lifts prove
optimality. Finite mixtures cannot exceed the optimized guarantee
even with the preparation label revealed. Nine spins allow equal norms
in all ten classes and restore the identity on every matrix unit.
Lean checks the charge model with
isometric decoders and discarded finite environments. The reduction
from the full tensor product is a written argument.
[Charge model and proof](proofs/walls-spin-reference.md) ·
[Independent review](proofs/referee-report-seed-reference.md)

### 33.3. A tenfold Penrose fold with spin readout

At every $r\ge U_{10}$, a Borel embedding of the plane in the closed
active core assigns each selected nearest-vertex residual its own
regular orbit. The seed family saturates a Borel null set dense in the
core. The exact output site determines the outgoing slope from its
seed, so the endpoint gauge corrects the moving-frame doublet up to
a common phase. For $r>U_{10}$ one strict word per coded edge
displacement works across the chart at every common residual.
A written argument gives a source-dependent finite closed menu
at $U_{10}$ and a strict translation patch at a common smaller radius.
[Fold and gauge](proofs/walls-ten-fold.md) ·
[Independent review](proofs/referee-report-tenfold-strips.md)

## 34. Phase-free errors on one register

For equal orders $n=5$ or $n\ge7$, let $T$ be the universal infinitude
radius of the closed union. Put $k=\lceil4(T+10)\rceil$. If
$r\ge100(k+1)$, then for every distinct $p,q$ in the closed union the
closure of the images of $p$ under words fixing $q$ contains an open
ball. The single radius $47{,}700$ suffices for all those orders.
For $n\ge8$ the formula gives $4900$ because $T_n=2$, and the separate
tenfold construction gives the conclusion at $r\ge40$.

A common word places the sites across one rim. One fixed word turns
the inner site and translates both further into the disks, with strict
clearance on a neighbourhood of midpoint perturbations. A correction
from supercritical continuation fixes the second output at $b$, while
the first is dense in an open set. On some subball the inverse of a
word taking $q$ to $b$ agrees with a plane isometry. This returns the
second output to $q$ and gives interior in the closure for its
stabilizer orbit itself.
[General rim placement](proofs/walls-pair-general-rim.md) ·
[General suborbits](proofs/walls-pair-general.md) ·
[Tenfold construction](proofs/walls-pair-infinite.md)

Use one register on $\ell^2(\mathbb C)$ with counting measure, no
erasure and error $U_g|x\rangle=|gx\rangle$ for every closed disk
permutation. In the exact pairwise Knill–Laflamme equations, all
relative errors run through the same group. With infinite off-site
stabilizer orbits, one net of permutations fixing $q$ converges in
matrix entries to projection onto $q$ on the allowed support. Scalar
compression then forces every logical amplitude at $q$ to vanish as
soon as the code has at least two orthonormal columns. This excludes
arbitrary square-summable codes on the closed union at the sufficient
radii above, including equality. For $0<r<T$, a common-syndrome ball
supports a code for every alphabet embedding into $\mathbb C$. At ten,
$T=2$, a qubit exists at radius one, and two distinct point kets already
fail at radius two. The arbitrary-superposition question remains open
for $2\le r<40$ at ten and near $T$ in the other admissible equal orders.
[Exact permutation equations](proofs/walls-permutation-kl.md) ·
[Tenfold review](proofs/referee-report-walls-pair-infinite.md) ·
[General review](proofs/referee-report-walls-pair-general.md)

## 35. Recognising a regular polygon from its distances

Take $N\ge3$ distinct sites in the plane. They form a regular $N$-gon
of circumradius one exactly when their squared distances lie in
$$
 \{2-2\cos(2\pi j/N):0\le j\le\lfloor N/2\rfloor\}
$$
and average to two over all $N^2$ ordered pairs, including the diagonal.
The second test fixes the root mean square distance to the centroid.
For a snapshot at unknown scale, divide lengths by that radius first.
The unordered distance histogram suffices. The test makes no assumption
on how often each allowed chord occurs or on how the sites were visited.

At odd orders, doubling the cyclotomic angle sends the mean condition
to a sum of two nonnegative defects, forcing a common unit circle.
At even orders a different power gives polynomial relations. Their
common curves and a dimension bound leave nine orders for an exact
finite search. The written proof uses an executable Lean computation
with an independent enumeration. The theorem has no kernel proof here.
[General argument](proofs/walls-chord-grid.md) ·
[Finite graphs and character weights](proofs/walls-chord-grid-finite.md) ·
[Replay](../scripts/critical-radius/ChordGrid.lean) ·
[Independent review](proofs/referee-report-chord-grid.md)

### Short tests at five and seven

For centred sites of root mean square radius one, let $D$ be the
squared distance on a uniform ordered pair and set
$f_j=\mathbb E T_j(1-D/2)$ with $T_j$ the Chebyshev polynomial.
At five, $f_2=0$ characterises regularity. At seven, use
$f_2=f_3=0$. These Lean tests allow repeated input sites.
The folded character weights also give sharp consecutive tests
starting at coefficient one. At five, agreement of the sum of the
first three coefficients suffices. At seven, the first two
complex coefficients suffice. Written counterexamples to shorter
prefixes use actual mixed clockwise paths in the closed interior
model at radii $3.77$ and $2.87$ respectively. At seven the example
has a squared chord above four, where the polynomial definition
matters. For one active exterior letter at five the two nonzero
chords instead give the two signs of the quadratic character.
[Finite tests and paths](proofs/walls-chord-observer.md) ·
[Independent review](proofs/referee-report-capacity-observer.md)

### A marked probability on a strict circle

In the interior model choose order $N\ge3$ and common radius $R>1$.
Calibrate a strict left orbit so that a right-disk flag accepts the
first $k$ clockwise sites, $1\le k\le N/2$. Above two, use the outside
of the right disk. On the same draw, read the flag before and after
$k-1$ left turns. Only site zero passes both tests. Away from two a
single test suffices. At two, $k=\lfloor N/2\rfloor$ always works,
and a singleton works at five.

For the [signed law](proofs/holonomy-spin-germ.md) at half time with
gain $1/(2N)$, placing label $j$ at clockwise coordinate $1-aj$
makes this probability distinguish all units $a$ modulo $N$ with
gap at least $N^{-3}$. This needs weighted preparation and a known
phase. For arbitrary laws, the full list of translated single-flag
probabilities recovers all masses exactly when $k$ and $N$ are
coprime. Six is the only order at radius two without a suitable
width. The sharp inverse error bound and a separate single-flag
experiment for the special law have written proofs.
[Placement, flags and inversion](proofs/walls-marked-mean.md) ·
[Independent review](proofs/referee-report-spin-blind-mark.md)

### How many ticks identify the order?

Read the right disk before each clockwise left turn. Suppose the orbit
avoids both rims, lies strictly inside the left disk and gives both
bits. Its period $n$ is unknown in $3\le n\le K$, with $K\ge6$.
Allow $t$ arbitrary wrong bits at consecutive, correctly timed ticks.
For any fixed common radius $R>1$ other than two, the least length
guaranteeing recovery of $n$ is
$$
  2K-2 \quad(t=0),\qquad
  (2t+1)\,2\lfloor K/2\rfloor \quad(t\ge1).
$$
Lean proves this for arbitrary cyclic intervals of ones. A single
marked site, or its complement above two, realizes the obstructions.

At two, the width ranges from $\lfloor n/3\rfloor$ to $\lceil n/2\rceil$.
For $K\ge8$ the sharp length is asymptotic to
$\max(2K\sqrt t,8t)$ as $t\to\infty$ and equals $8t+7$ for $t\ge K^2$.
These are written results building on the formal shift estimate.
The entire phased record still needs $(2t+1)K$ bits for $t\ge1$
at this radius. The period already determines the
[stride tables](holonomy.md#what-the-stride-spectrum-recovers).
Repeated hidden deletions can make adjacent orders agree forever.
[Duration and timing proofs](proofs/walls-pulse-duration.md) ·
[Lean theorem](../TDCSG/Walls/PulseDuration.lean) ·
[Independent review](proofs/referee-report-duration-stride.md)

### The finite crossover at radius two

For **every $K\ge8$ and every budget $t$**, the least identifying length is
$\max\{A_K(2t)+1,8t+7\}$. The [adjacent-order expression](proofs/walls-edge-crossover.md#exact-duration-near-the-crossover)
can lose a tick when the majority word has too few ones. Counting a tie
for the adjacent term, control changes three times at $K=26,30$ and
every even $K\ge34$, and once otherwise. At $K=26$ the three changes
come just after budgets 40, 41 and 42.

Lean proves the exact four/eight bound and reduces the upper bound
to adjacent orders and pairs whose larger order is below 96. The
remaining proof uses column counts and a finite computation. For
smooth replay count ticks with insufficient radial clearance together
with substitutions. Both candidates need the same tick labels.

[All cutoffs and switch counts](proofs/walls-pulse-cutoff.md) ·
[Lean reduction](../TDCSG/Walls/PulseCutoff.lean) ·
[Finite certificate](../TDCSG/Walls/EdgeCrossover.lean) ·
[Column argument](proofs/walls-edge-crossover.md) ·
[Column review](proofs/referee-report-jet-location-duration.md) ·
[Independent review](proofs/referee-report-pulse-hexagon.md)

### One missing observation

Suppose the disk turns on every tick and the observer misses exactly
one reading at an unknown position. Each candidate may choose a
different lost tick. At radius two, for orders three through $K\ge6$
and no substitutions, the exact number of scheduled readings is
$$
3K-\lfloor K/3\rfloor-1.
$$
To see why, track changes to a specified bit. Three such changes
on the larger clock span at least two periods minus one tick. On
the smaller clock three will fit in two of its periods, except
when the final deletion removes the last change. In that case two
complete runs give a second test. A single deletion can shorten only
one of the two matching runs on the larger clock.
[Three directed edges](proofs/walls-three-edges.md)

For orders three through eight, the sharp number is 21, 28, 35, 38 at substitution
budgets zero through three. It is $8t+13$ for $t\ge4$. One fewer bit
arrives. At the last ambiguous length for $t\ge4$, a strict order-four
orbit and a strict order-eight orbit disagree in exactly $2t$
surviving positions. The next bit breaks the tie.

At cutoffs nine and ten, the [exact threshold](proofs/walls-three-edges.md#positive-substitution-budgets-at-cutoffs-nine-and-ten)
also settles into $8t+13$. The two largest orders give the sharp
obstruction at small budgets. The order-four and order-eight pair
eventually costs more.

| Maximum order | Scheduled lengths from $t=0$ up to the linear regime | First $t$ for the persistent law |
| --- | --- | ---: |
| 8 | 21, 28, 35, 38 | 4 |
| 9 | 23, 32, 39, 42, 48 | 5 |
| 10 | 26, 35, 44, 47, 53, 56, 62 | 7 |

At the first crossover, the orders eight and nine require 51 ticks,
while the full cutoff requires 53. The corresponding comparison at
cutoff ten is 65 against 69.

[How the clocks align](proofs/walls-deleted-pulse.md) ·
[All substitution budgets](proofs/walls-deleted-threshold.md) ·
[Calibrated smooth orders three and six](proofs/smoothing-detuned-loss.md) ·
[Independent review of both clocks](proofs/referee-report-lost-ticks.md)

<a id="33-verification"></a>
<a id="28-verification"></a>
<a id="29-verification"></a>
<a id="30-verification"></a>
<a id="31-verification"></a>
<a id="32-verification"></a>
<a id="34-verification"></a>
<a id="35-verification"></a>

## 36. Verification

The theorem and proof notes link to the Lean files under [TDCSG.Walls](../TDCSG/Walls.lean), available through `import TDCSG`. The plate generator uses exact decisions for the enumerated labels. Its SVG coordinates are approximate. The reviews give the scope of the formal checks and independent plate reproduction. [Branch and record review](proofs/referee-report-walls-first.md) · [Orbit and regularity review](proofs/referee-report-walls-orbit.md) · [Decagon review](proofs/referee-report-walls-decagon.md) · [Plate review](proofs/referee-report-walls-plates.md) · [Four-phase review](proofs/referee-report-walls-cycle.md) · [Observer and Penrose review](proofs/referee-report-walls-penrose.md) · [Rhomb tiling review](proofs/referee-report-walls-tiling.md) · [Walk and radius review](proofs/referee-report-walls-radius.md) · [Folding and recovery review](proofs/referee-report-walls-fold.md) · [Joint and finite error review](proofs/referee-report-walls-uniform.md) · [Invariant measures and spectrum review](proofs/referee-report-walls-spectrum.md) · [Fivefold approximation cost review](proofs/referee-report-walls-golden-cost.md) · [Penrose orbit and edge-word review](proofs/referee-report-walls-star.md) · [Portal and finite obstruction review](proofs/referee-report-walls-portals.md) · [Plane encoding review](proofs/referee-report-walls-plane.md) · [Binary erasure review](proofs/referee-report-walls-erasure.md) · [Synchronized pairs review](proofs/referee-report-walls-paired.md) · [Moving alphabet review](proofs/referee-report-walls-block.md) · [Joint decoder review](proofs/referee-report-walls-hybrid.md) · [Synchronized triples and point codes review](proofs/referee-report-walls-triple.md) · [Prescribed rotations and radius plates review](proofs/referee-report-walls-phase.md) · [Infinite-dimensional erasure review](proofs/referee-report-walls-infinite-erasure.md) · [Disk excitation and syndrome balls review](proofs/referee-report-walls-disk-excitation.md) · [One-register spin and return phases review](proofs/referee-report-walls-spin-kl.md) · [Penrose defect and orbit area review](proofs/referee-report-walls-defect-area.md)
