# Referee report on disk geometry and the physics plates

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** I found no blocking mathematical error in Sections 1–3 of
[the paper](../physics.md) or in the seven geometry notes reviewed below.
The finite orbit witnesses, the pentagrid extensions and the classification
of the infinite orbit answer different questions. In particular, the
extension argument places each fan separately in a plane tiling. It does
not place that tiling in the disk orbit.

## Checks against the library

I compared the statements and definitions exposed by the compiled Lean
modules with the hypotheses used in the text. Eleven fresh examples compiled
without warnings. These exercised the positive and negative fans at the
critical radius, escape at equality, a valid representative at the necklace
radius, failure of the classification below it, a local translation, the
strict improvement at order seven, an identity word at a critical seed,
failure of bounded signatures without isolation, the hidden contacts,
infinitely many exterior actions at radius zero and the two-wire obstruction
over the rationals. These are consumer tests of the built library. They
do not constitute a second kernel replay of its dependencies.

### Fans, arrows and extensions

I checked [the fan note](physics-rhombs.md) against
[de Bruijn, part I, Fig. 1 and pp. 45–47](https://new.math.uiuc.edu/oldnew/quasicrystals/papers/debruijnPenrose.pdf).
The green arrows point toward indices 1 and 4. A red arrow points from
the acute endpoint to the obtuse one on either prototile. Thus agreement
on a shared red edge is precisely agreement of the angle types at one
endpoint. There is also a direct check of X independent of assigning
indices. The acute thin corner has one red and one green edge. Its two
neighbours have obtuse thick corners, so whichever edge is red must
mismatch. The local Lean predicate and the geometric obstruction agree.

I recalculated the three pentagrid meshes by determinants. For successive
normals $i,j$ and an unused family $m$ I evaluated

$$
\frac{b_i s_{j-2m}+b_j s_{2m-i}}{s_{j-i}}-\lambda_m,
\qquad s_t=\cos((t-1)\pi/5)-\cos((t+1)\pi/5).
$$

The common sine factor cancels. Exact rational pairs in $1,\sqrt5$
gave the following extrema over all 30 values, with $d=\sqrt5$.

| Rays | Values | Minimum | Maximum |
|---|---:|---|---|
| 0 2 4 6 | 12 | $(-7-3d)/20$ | $(-13+3d)/40$ |
| 0 3 6 | 9 | $(-12-d)/20$ | $(-3-d)/20$ |
| 0 2 6 | 9 | $(-10-d)/20$ | $(-5+2d)/20$ |

All lie strictly within the stated bounds. The $\lambda_m$ sum to the required
indices $1,2,1$. Rotations by $0,8$ steps give A and B, by $0,6$ give
C and D, and by $2,3$ give E and F, up to cyclic order. For F the odd
rotation exchanges the signs and complements the indices. Strict slack
allows the fixed-sum perturbation avoiding triple intersections. The
application of de Bruijn's Theorem 5.1 is a written argument.

### Affine orbits, labels and records

In [the cloud proof](physics-cloud.md), the common test radius in
`cyclotomic_lens` precedes the choice of displacement. A word can be
reused when **both** endpoints lie in the smaller ball. The open local
ball requires $r>R$. The global equivalence assumes $r>0$ and a seed in
the closed union. The converse really works for one seed. Restricting
its dense necklace orbit to the smaller open union preserves density
there. Under the proposed equality each restricted endpoint would already
be reachable at the smaller radius, contradicting the density obstruction.

In [the lattice proof](physics-lattice.md), fixing weight removes the
constant-vector ambiguity. The physical bound and Parseval give finiteness
for each bounded internal window, also after a nonzero affine rescaling.
A zero multiplier gives at most one point. The escape equivalence includes
$R$ itself. The mode estimates for 7, 8 and 12 concern labels alone.

I checked the half-open Fibonacci return and finite deletion statements
against `return_length`, `fixed_point`, `record_recover` and `seam_erasure`.
The general two-sided closure claim follows on paper by taking one-sided
limits. Irrationality permits only one integral argument, hence changes
at most two adjacent differences. Different intercepts retain infinitely
many disagreements. The separate square-tiled construction selects words
from a common pool for fixed sheet count and order.

### Seven, contacts and the exterior

I independently unpacked the [order-seven certificate](physics-seven.md)
by reading each 256-bit limb in little-endian order, reversing the padded
octal digits of each block and iterating root minus point. The shifted
integer inequalities held from step zero through both endpoints. I got
the two peak coordinates in the note at 19,402 and 19,403. The shifted
endpoints have common ordinate 909884569401025583 and abscissae
3624989389951827356 and 3624989389951827355. The stated rational
containment inequality has slack greater than $1.68\cdot10^{-13}$.
The grid-to-exact error bounds rely on the formal certificate.
The upper bound leaves the critical value and its algebraicity open.

The [boundary argument](physics-boundary.md) uses at most three complete
paths. Retracing tests their conjunction, with no uniform length bound.
Exact isolation uses $n\ne0$, $r>0$ and finite contact data. Its field
conclusion concerns the point and the **squared** radius.
For the [strict exterior](physics-exterior.md), I checked the two-run
wall set, its next left test, and the record argument including intervening
right tests. For $n>1,r>0$ the arc concerns the prefix ending at the
exposed test. Further turns can remove its jump.
The [hidden example](physics-hidden.md) covers both final closed disks
strictly by the first 15 open disks at every $r\ge R$. The angular
estimates and rectangle corner bounds suffice. The resulting equality
concerns the all-active domain only.

### Cut data

The reduced matrix rank, square and Rényi-2 identities assume disjoint
finite sides. The singleton and pair formula counts directed edges in
both directions, excluding loops. For shared bits the threshold interval
is the projection width, giving half the convex hull perimeter after
integration. I checked `five_weights`, `five_exit_pair` and `lineFailure`
against Section 3. The strict and closed pair values use the same two
sites. The line obstruction follows from $(q+1)^2>4q$ for $q>1$.
This assessment excludes the external preprint's general theorems.

## Additional check of the Fibonacci error formula

I agree with the [written optimal error curve](physics-code.md) through
one period of the doubled code. A nonempty maximal matching run begins
and ends on block starts, since every zero has ones on both sides.
Removing its terminal one and parsing recovers a unique parent run,
possibly empty. The two flanking mismatches descend to mismatches.
I enumerated the starting pairs in the seed table. Self-matches after
inflation stop by length $2S-2$, so from $2S-1$ onward the histogram
overlap counts common windows without multiplicity. The four cross-runs
then contribute $(A-d)_++(B-d)_++2(S-d)_+$ windows. A full retained
period identifies the row. The orthogonal paired vectors give trace
norm $2F$ for the surviving plus-minus difference, forcing error at
least $1-F$ by contraction. The phase-flip decoder attains this in the
unhalved diamond norm. I also compared both cyclic histograms for every
length from zero through $N$ at each inflation level $k=0,\ldots,9$
(periods 6 through 432). All agreed with the formula. This review adds
no Lean proof or claim for losses longer than a period.

## Rendered experiments

I ran the [documented generator](../figures/physics/README.md) with the
pinned toolchain. All fourteen SVGs reproduced byte for byte. I rendered
each with `rsvg-convert` at 780 pixels wide and found no clipped labels or
unreadable panels. Plate 7 enlarges the center separation as indicated.
The generator verified the six centers, twenty radial and twenty outer
words, indices $1,1,2,2,1,4$, no index for X, cyclic tests through $m=12$,
and 46 exterior turns with 17 distinct centers. The subdivision check
accepted 36 and 33 cells for the two hidden disks.

A separate search using five integer coordinates of sum zero and cyclic
permutations for turns reproduced all twelve counts in plate 1. At depths
16, 32 and 48 the two middle rows both give 415, 1,561 and 3,181.
The same representation reproduced all six squared costs in plate 4 and
the endpoint $E$. The last two circles have distinct centers separated
by $2<2R$, so moving slightly toward their midpoint makes both tests
strict while preserving the first four. This verifies positive area.
The checks establish finite data and visual consistency. They do not
identify a photographed overlay or verify a spoken claim, and inspection
of the spin and memory plates does not independently prove the quantum
results in the later sections.
