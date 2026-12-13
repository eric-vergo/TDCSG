# Questions after recovering the Penrose windows

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Bob Hearn’s talk motivates the question of which geometric patterns a disk
experiment selects. The four-stage construction gives a specified observation
rule for the exterior model. Matching a photographed overlay would require
its scale, orientation, center and observation rule. [Motivation](../physics.md)

## 1. What is the least observer period?

For a field observer $c$, take $D$ and $b$ with $P(b)=D(c+1)/2$ as in
the [period proof](walls-observer-period.md). On labels projecting to
$Dz$, study the orbit under $T$ modulo $D$ of the unordered pair
$\{-b,(D/5)\Omega-b\}$. Look for periods that swap the two residues.
At the midpoint observer $c=0$, try $D=10$ and $b=\Omega$. The
candidate period is six, combining a sign change modulo five with a
return modulo two. Compare the window inequalities on each residue,
including all exact ties and both parities, before using the residue
orbit to predict a least period.

## 2. How many observer histories can be distinguished at finite resolution?

For observers $|c|,|d|\le1$, can a fixed $R,\varepsilon>0$ distinguish
every pair $c\ne d$ by some finite stage? Ask for a point inside the
radius-$R$ ball in one stage-$k$ pattern whose distance to every point
in the other stage-$k$ pattern is at least $\varepsilon$. For the
largest family distinguishable using stages $k\le N$, test the conjecture
of growth $\Theta(\varphi^{2N})$.

Use uniform bounded hits and seek uniform separation of the normalized
sets. Since changing the observer translates the whole pattern by
$(c-d)/(2\tau^k)$, try the first stage where this translation crosses a
small resolution threshold. For the lower bound restrict observers to a
small fixed subdisk so this first crossing occurs after bounded hits are
available. For the upper bound, use packing of observer
locations. This count would measure the resolution of observation
histories. Word complexity and arithmetic-clock return times would
require their own definitions and estimates.

## 3. What happens at singular shifts and with matching rules?

The generic construction identifies the four-window model with the
pentagrid and the one-sided observations select patches of its rhombs.
At zero shift the closed windows admit extra vertices.
Classify the choices at multiple grid crossings and determine which
tile patches occur in limits of nonsingular displacements. For each
selection that gives a rhomb tiling, ask which edge markings realize
the usual Penrose matching rules.
[Penrose observations](../walls.md#9-penrose-patches-from-four-observations)

## 4. Which jumps persist through other activation histories?

The universal all-active terminal-contact threshold for simple
middle-level walks is $2/\varphi$ with centers scaled by two.
One 17-switch word has discontinuity arcs on all 18 ring circles
below the threshold. At or above it the ordered ring tests block
the all-active terminal contact. Use the branch criterion to
classify which histories still give terminal-circle jumps, including
coincident circles and cancellations. For arbitrary walks, determine
when the initial block can be chosen to give a surviving jump.
[Sharp walk and scope](walls-deep-program.md) ·
[Persistence](walls-deep-persistent.md) · [Branch criterion](walls-branches.md)

## 5. What changes beyond the current switch model?

Find the exact observability cost at odd budgets, where the reference
center change in the upper bound no longer drops out by evenness.
For mixed orders and other fields, first compute the weight and residue data and
the dimensions of the internal projections, then seek the corresponding
length tests and observation windows.

## 6. How many tags does a bounded patch require?

Fix $r\ge2$ and restrict the input to the entire radius-$R$ disk, including
points between vertices. Minimize the alphabet size of a tag that, together
with the folded coordinate, identifies the input uniquely. Allow free
choice among valid charts. Compare this optimum with the cost for a
specified selector. In the latter case it is the largest fibre size,
since tags can be reused between fibres.

First seek bounds proportional to $R^2$ for fixed $r$. The doubled deep
vertices furnish many inputs but only a bounded number of possible
outputs by [finite displacement](walls-folding.md). Conversely, using
every relevant chart as a tag costs at most the number of centres in the
radius-$(R+r)$ disk. Sharpen both constants and test whether a limit exists.
For finite samples, allow each output a capacity equal to the number of
tags and look for a matching of inputs to their admissible outputs.
Determine when this finite criterion controls the full disk.

## 7. How much does a length bound change recovery?

At any positive radius and every fixed length budget $L$, there are
point codes in the disk union for all finite alphabet sizes. At fivefold
order and $r\ge S=2\sqrt{4-\sqrt5}$, the supremum of code diameters tends
to zero as $L$ increases, even for two sites. Below $S$ one two-site
code works at every budget. [Finite word balls](walls-finite-errors.md) ·
[Uniform diameter bound](walls-uniform-access.md)

Find upper and lower bounds on the largest code diameter as a function
of $L$ and $r$. Separately, fix an alphabet size and maximize the minimum
separation between error images of distinct logical sites. That measures
the tolerance of a coordinate readout. Which estimates are uniform in
$r$ near $S$? The off-diagonal equations concern collisions between
images of two sites. The diagonal equations concern $h^{-1}g$, whose
length is at most $2L$.

## 8. Can a stabilizer move every other point infinitely often?

For $r\ge S$ write $H_q=\{g\in G_r:gq=q\}$ and take distinct $p,q$
in the closed disk union. **Conjecture.** The orbit $H_q p$ is infinite.

A first goal is $|H_q p|\ge5$. In the
[stabilizer argument](walls-fold-stabilizer.md) try assuming only that
each conjugated disk turn fixing $q$ fixes $p$. Conjugation preserves
that hypothesis after every common step. If a turn genuinely moves $p$,
it must move $q$. In the exceptional case where $p$ is the centre, the
companion's distance to it stays fixed even if only the companion turns.
Thus the distance estimate and transfer of valid words should still
force $p=q$. Its contrapositive supplies a conjugated turn fixing $q$
and moving $p$ in a five-cycle. Next test whether finitely many points
can form an invariant set for all such conjugates.

## 9. Can superposed codewords evade the point obstruction?

For a code with finite support $F$ choose $q\in F$ with nonzero
projection onto the code. If the conjecture in Section 8 holds, each
condition $gp=t$ for $p\in F\setminus\{q\}$, $t\in F$ excludes at most
one coset of an infinite-index subgroup of $H_q$. Prove or apply the
finite coset covering lemma to obtain a single $g\in H_q$ avoiding all
these conditions. On $F$, the compressed permutation then equals the
rank-one projector onto $q$. Its compression to the code is nonzero
of rank one, contradicting the scalar Knill–Laflamme equation in
dimension at least two.

For arbitrary square-summable superpositions, approximate a finite
orthonormal family by finite supports containing $q$. Estimate the
compression error uniformly over all permutations using preservation
of norm. This would extend the obstruction beyond finite support.
Check each step for the point basis with counting measure before
considering a different Hilbert space.

## 10. Can one correct address erasure and an unknown word together?

For the three-register code, a placement correcting both errors exists
exactly at $0<r<S$. At $r\ge S$ a single nonzero conditional branch with
one site per logical basis vector forces the point-code obstruction.
[Joint correction](walls-joint.md)

Can a different code correct both errors at or above $S$ when logical
basis states remain superpositions after conditioning on a fixed
address? Test whether sums of amplitudes at coincident sites can satisfy
both the within-address and cross-address equations. A general
superposition obstruction in Section 9 would already apply to a
nonzero conditional branch as soon as its identity equation makes that
branch a scalar multiple of an isometry.

## 11. Can a lossless code preserve the vertex graph in one disk orbit?

For a middle-level vertex label $a$, put
$I(a)=\sum_j a_j\zeta^{2j}$ and
$\Phi(a)=2(\zeta-\zeta^2)\tau^k I(a)$. The internal coordinate $I(a)$
is bounded and $|\tau|<1$, so a sufficiently large fixed $k$ puts all
images near zero. Their differences belong to the unrestricted
translation module $2(\zeta-\zeta^2)\mathbb Z[\zeta]$. At $r\ge S$,
verify that all images lie in the orbit of zero and that the map is
injective on the two middle levels.

Each of the finitely many oriented edge steps gives a prescribed
translation in the image. Seek a uniform word-length bound per edge
by realizing these translations with strict tests in a compact
neighborhood of zero. For a lower bound between coded vertices,
delete the idle letters and use the congruence modulo two to force
the resulting global word to be translational. Apply the inverse
Galois map $\zeta\mapsto\zeta^3$ to compare the length with the
physical separation of the original vertices. Determine how this
estimate compares with shortest-path distance in the vertex graph.

For the whole plane, try a Borel choice of chart and retain its
local offset $u$ by encoding $\Phi(a)+\eta(u)$. Choose a line whose
direction is parallel to no nonzero displacement in the translation
module. Each copy with a nontrivial rotational part meets the line in
at most one point. Remove these countably many intersections from a
short segment and seek a Borel injection $\eta$ of the offset domain
into the remaining points. Check injectivity, orbit separation
between offsets and the edge bound for a fixed offset. This encoding
would allow a discontinuous coordinate change. The continuous
translated charts of Section 11 of [the article](../walls.md#11-folding-the-plane-into-the-two-disks)
can overlap and give a different geometric problem.

## 12. Does the ergodic action weakly mix?

For $r\ge S$, normalized area is the unique invariant probability on
the disk union, and the action has no spectral gap. To test weak mixing,
start with a finite-dimensional invariant space of square-integrable
functions. On each open patch, take the smallest linear subspace
containing almost all values of the vector of basis functions. Use a
strict word to transport the subspace from a patch of minimal dimension,
then use a countable cover to compare these subspaces almost everywhere.
Check the argument at $r=S$, where eight open seeds have finite strict
orbits. [Proposed argument](walls-measure-transport.md#next-question--weak-mixing)

Separately, bound the shortest word taking $0$ within $\varepsilon$ of
$1/4$ for $r\ge S$. The Fibonacci modes suggest a lower bound proportional
to $1/\varepsilon$ by telescoping the defect of a mode with an odd Fibonacci
number and a wavelength comparable to $\varepsilon$. Compare with
algebraic separation of unrestricted endpoints and seek a matching upper
bound using translations that can be executed locally.
[Wave estimate](walls-golden-modes.md#further-question-on-word-length)
