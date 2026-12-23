# Independent review of Fourier orbits and the matching code

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The [two-harmonic classification](smoothing-fourier-orbit.md)
holds with the largest-hexagon argument at order seven. On its two
adjacent squares, [six ordered registers](walls-matching-code.md)
are necessary and sufficient for a qubit with one unknown independent
word, or with two flagged losses and common survivor motion. The
1,800 syndrome directions are optimal for isometric recovery of this
encoder on its unflagged error span.

The Lean orbit results cover the fixed locus and actual witnesses.
The density and exhaustion proofs are written. The Lean code results
cover the scalar overlap tests, normalization, and the five-slot
obstruction under the stated hypotheses. I checked the connection
to the square group, channel reductions, short capacities and
decoder on paper, and checked the finite calculations independently.

## Fourier proof checks

1. Distances scale by the center separation and the width by its
   square. The two signs can differ. With $x=2s-1$ the logarithm
   $b=\log((1+x)/(1-x))$ equals $(R^2-r^2)/h$. The odds used for
   the centroid calculation are its reciprocal exponential $e^{-b}$.
   The cubic gives levels one and zero at $v$ and $-v$ in the
   open interval, with $v=(\sqrt3-1)/2$. The physical center stays
   fixed whatever the turn there. Equating the two fixed squared
   distances recovers the perpendicular bisector condition, including
   the single intersection at $F=1/4$ and both extra centers at $F=1$.

2. In the real logarithm argument the nodes are distinct by irrationality.
   Repeated differentiation after division by one exponential preserves
   every other leading degree, which proves nonsingularity by Rolle's
   theorem. Clearing the denominator per entry costs $3n^3$ powers of
   the fixed integer. The norm estimate costs $O(n^7\log n)$ in
   the logarithm for the whole determinant. In the upper bound, with
   $D=n^4$, truncation has rank at most $\lfloor D/2\rfloor+n^3-1$.
   At least $D/4$ columns must use the Taylor remainder. Their negative
   logarithmic contribution has order $n^8\log n$ and survives both
   the row factors and the determinant expansion.

3. The difference recurrence requires four noncentral opposite
   readings and a nonzero middle difference. After a center hit, the
   second and third vertices away from it have different opposite
   distances unless the period divides one or five. For a hit at
   index four the reversed block works. At period seven, index
   seven already repeats the seed. In the octagon example the initial
   seven vertices have either a zero opposite turn or a center hit,
   while index four has odds $2^{\sqrt2}$. This verifies sharpness
   for the stated general polynomial class. One irrational noncentral
   turn yields a circle in the closed forward orbit. Polynomial
   inversion and countability allow propagation on every nonconcentric
   circle. A concentric rotation already preserves the circle.

4. For squared moving radius $A$ the sum of opposite squared distances
   is $m(A+1)$. Omitting a center hit removes a term $-A=-1$ from
   the log-ratio numerator, giving $m+e$. At separation $d$ a hit
   fixes $A=d^2$. For $h_L=h$, $h_R=\kappa h$ and common $R$ the
   unequal-width identity then gives
   $(m+e)d^2=h(\kappa\sum\log u_{R,j}-(m-e)\log u_L)$, also
   valid without a hit. Without a half-turn the two successive
   real projections determine the vertex. The pentagon with a hit
   has an extra irrational trace at the geometrically adjacent
   vertex, ruling it out for shared radius and width.

5. **The level $7/6$ has two interior preimages.** The cubic reaches
   $(1+\sqrt2)/2$ and falls to one. Uniqueness of its active radius
   cannot be used here. At order seven a hexagon is the only possible
   moving polygon in a finite orbit. Choose a largest one. At lower
   orders any hexagon has the largest active radius by monotonicity
   on the interior branch. In both cases three opposite fixed points
   on a single circle are impossible. This qualification is necessary
   for the exhaustion in the guide.

6. Triangles give active and fixed squared-radius pairs $(1,3)$,
   $(1,4)$ and $(1/4,7/4)$. For a square of half-side $u$ the nearer
   radius satisfies $b^2=2u^2-2u+1$. If $u>1/2$, a right triangle
   with a left fixed-circle vertex forces $u^2\le3/8$, making the
   real-part sum impossible. Without that vertex, $u\le1$ fails
   the centroid test, and $u>1$ forces $u=5/4$ and simultaneously
   $b^2=1/4,13/8$. Thus $u=1/2$. Connected polygon cycles give the
   whole finite orbit since the restrictions are permutations.

7. For fixed bandwidth the derivative and alternating-lobe comparison
   bound the first peak by $2\sqrt2/3$ from bandwidth two. With
   normalization at least $76/105$ from bandwidth three, the profile
   is bounded above by $1/2+35\sqrt2/76<7/6$. The odd symmetry of
   the sine sum bounds the other side too. Clipping would invalidate
   finite-level inversion. This argument makes no joint limit claim.

## From square moves to errors

The positive turns act by $(1\,2\,3\,4)$ and $(2\,1\,5\,6)$.
I used phase $e^{\pi i t}$ on the input ket for a turn of $t$
revolutions. A zero turn contributes one. A negative generator is the
inverse including its phase. This is one moving-frame spin line,
with no polarization or other auxiliary register accessible.

The labels $1,2,4,3,0,\infty$ give $2x$ and $2-2/x$. The indicated
order-five cycle and order-four normalizer in the point stabilizer
give twenty distinct elements there. The fractional linear upper
bound is 120. Hence all ordered distinct triples are available. For
products acting right to left the equal planar words $HT$ and $T^2H$
differ in input exponents by $(0,-2,0,-2,0,-4)$. Adding fours at
sites four and six gives the opposite quarter phases. This pair
of fours is available by subtracting conjugate fourth powers
whose supports differ at those two sites. Bipartiteness and total
exponent give the converse kernel inclusion.

A separate traversal starting from the two displayed cycles,
assigning exponent one exactly on moved inputs, gave 122,880 lifts
and 120 different images of the first ordered triple. I compared
the kernel as a set with every even vector of total zero modulo
eight. All 1,024 occur. For occupancy lengths at most three an
alias would require all differences congruent modulo four. A
common residue two costs at least twelve in absolute differences.
This verifies the separation and right multiplication required
by `Five.Rich` for the actual group. The Lean theorem
`Five.rich_monomial` itself concerns the larger family.

## Correction and the five-slot obstruction

For a single fixed flag, each pure corrected state is a sum of
positive branch outputs supported on the desired logical line.
After dilating the same recovery, linearity on each pair of basis
states forces an environment vector independent of the logical ket
within each branch. This gives the scalar Gram equations, including
cross terms between different words and erased symbols. Different
flags can use different decoders. Diagonalizing the Gram form on an
error basis gives the converse by orthogonal isometries.

* Occupancy filtering is performed in the group algebra before
  compression. A single-site projector followed by a transitive
  motion gives every matrix unit up to a phase. With faults at
  different slots the factors $X^*V,U^*Y$ vary independently for
  fixed $U,V$. Their products span all two-site operators while the
  other slots retain $U^*V$. A coincident pair of faults leaves
  one extra ordinary factor. This proves equivalence to the two-loss
  tests for lengths at least two. Padding in the unknown-fault
  model includes the case that an added register is corrupted.
* With no loss, occupied sectors and swap eigenprojections give
  bounds $1,1,3$ through length three. The outlier position attains
  three while preserving coherences. For one flagged loss fix one
  nonzero erased-symbol branch. Its normalized restriction obeys
  the collective test on one fewer slot. The same three bounds
  are attained through length four using the balanced pair code.
  Fully independent words have full matrix span at every length.
* In five slots the necessary tests need only equal erased strings.
  The two entries of `ScalarForm` suffice for the rank-one Gram
  argument. The symmetric and alternating sums force both cyclic
  equations on distinct survivors. I independently formed the
  rational cyclic systems on 30, 60 and 120 arrangements of types
  $(2,2,1),(2,1,1,1),(1,1,1,1,1)$, with respective ranks 25, 60
  and 120. The four-distinct double-swap equations and the chain
  moving the repeated symbol therefore agree with direct elimination.
* In the remaining type the antisymmetric differences have zero
  circulation and the symmetric half has zero row sums. Centering
  the potential gives $g_j=4u_j$. For fixed first doubled position
  the swap contrast on the three remaining indices equals
  $D_j=3S/4-g_j^*g_j$. Summing gives $2S$, so
  $g_j^*g_j=3\sum_rD_r/8-D_j$ is scalar and rank at most one.
  All $g_j$ vanish. Exchanging doubled labels makes the final
  three equal rows sum to zero. This extra step is essential
  because the cyclic system alone leaves five dimensions.

## Six slots and recovery

I generated the strings from the six matchings and six assignments
of the input colors. They are distinct, and there are eighteen
unit-modulus terms before normalization in either logical column.
A swap within one triple changes matching parity, and summing the
three intact offsets cancels its cross terms. With one erasure per
triple the surviving entries determine both rows, and reflection
about a lost position exchanges parity. A partial match between
output labels extends to a permutation of the three input colors.
Only a doubly erased color can be missing. Both visibility and
residual phase are thus determined by the erased labels. This
covers distinct embeddings as well as different local maps and
different faulty positions.

The independent integer calculation with $1+\omega+\omega^2=0$
passed all 7,290 matrix units with permutations, and gave Fourier
compression $\operatorname{diag}(-162,0)/486$. The analytic-path
consequence uses analyticity through the identity. It concerns
this encoder only.

The 20 image triples and the full local span produce precisely
2,160 generating maps on the code. Sorting the actual output
strings gives 230 mutually orthogonal count blocks. For each
block I checked both coherences and both diagonal entries. As a
check independent of rational rank elimination, let $G$ denote
the Gram matrix multiplied by 18. I verified
$G(G-aI)(G-bI)=0$ and computed the first two traces in every block.

| Counts | Blocks | $(a,b)$ | $\operatorname{tr}G$ | $\operatorname{tr}G^2$ | Rank per block |
| --- | ---: | ---: | ---: | ---: | ---: |
| $2,2,2$ | 20 | $(36,9)$ | 108 | 1944 | 9 |
| $3,2,1$ | 120 | $(6,0)$ | 36 | 216 | 6 |
| $2,2,1,1$ | 90 | $(12,6)$ | 72 | 576 | 10 |

These identities determine the eigenvalue multiplicities by
self-adjointness. The rank is 1,800. Dividing the positive modes
by their square roots gives mutually orthogonal copies of the
logical qubit. The partial trace of a cross-mode matrix unit is zero.
For the same mode it is the original logical matrix unit, including
off-diagonal entries. This proves exact recovery with an untouched
reference, extending by trace-norm approximation. The corrupted
first column alone needs 1,800 environment dimensions on this span.
The full physical space has dimension $6^6$, so an isometry on it
with logical output dimension two would require a larger environment.
For all monomials on $d\ge3$ symbols the same counts give
$(9+6\cdot6)\binom d3+6\cdot10\binom d4$.

The geometric input here is the exact signed orbit, including
the zeros. A useful next test for other smooth finite orbits is
whether the available diagonal characters separate all survivor
occupancies after two losses. Failure of that separation removes
a hypothesis of the obstruction and leaves the recovery question open.

## Build and public clients

Lean 4.36.0 built the two targets and both scripts passed. All twelve
source modules also passed individual `lake env lean` checks without
warnings. I found no proof placeholders, uses of `native_decide` or
added axioms. The aggregate and all 23 topic example modules built
in 10,644 jobs. The aggregate replayed eight unused-tactic warnings
in `CriticalRadius/Eight.lean` and twelve in `CriticalRadius/Twelve.lean`.
The repository test driver passed all 4,654 orbit-engine tests.
It checked 16 animations with no engine errors and no label gaps
below three pixels.

```sh
export GIT_ALLOW_PROTOCOL=file
caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Smoothing.FourierOrbit TDCSG.Walls.MatchingCode
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/smoothing/FourierOrbit.lean
caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/walls/MatchingCode.lean
caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG \
  $(printf '%s\n' TDCSG/*/*Examples.lean | sed -e 's/\.lean$//' -e 's|/|.|g')
caffeinate -i env LEAN_NUM_THREADS=2 lake test
```

Fresh clients exercised these claims via the topic imports and again
through `import TDCSG`.

* `TDCSG.Smoothing` gave the actual negative right twist from site
  one to site two at order four, the turn $-1/4$ there and zero
  on site four. It gave cardinality three for a triangle under
  opposite signs and a singleton at $z=1/2$ with $F=1/4$ at order
  seven.
* `TDCSG.Walls` compared common motions into $\{0,1,2\}$ and
  $\{1,2,5\}$ with nonconstant signs, different erased letters,
  distinct and coincident fault positions, and a complex two-site
  swap multiple. It gave vanishing for a $(2,2,1)$ row under
  the full monomial tests and excluded a false outlier collision.

## Kernel replay

The root inventories from the two direct imports and the aggregate
agree. All 223 public declarations passed `#check` and `#print axioms`.
Lean warns that the generated matcher `Chart.endpoints.match_1` can
change on refactoring. The printed and exported axiom sets were
exactly `propext`, `Classical.choice` and `Quot.sound`.

| Defining module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Smoothing.FourierOrbit | 31 | 25 | 1 | 1 | 1 |
| Smoothing.FourierOrbitProfile | 38 | 6 | 0 | 0 | 0 |
| Walls.MatchingCode | 2 | 1 | 0 | 0 | 0 |
| Walls.MatchingCodeBasic | 0 | 15 | 0 | 0 | 0 |
| Walls.MatchingCodeBridge | 7 | 6 | 1 | 1 | 1 |
| Walls.MatchingCodeFault | 11 | 22 | 2 | 2 | 2 |
| Walls.MatchingCodeFive | 9 | 10 | 1 | 1 | 1 |
| Walls.MatchingCodeMotion | 1 | 0 | 0 | 0 | 0 |
| Walls.MatchingCodeObstruction | 3 | 0 | 0 | 0 | 0 |
| Walls.MatchingCodeOrdinary | 15 | 0 | 0 | 0 | 0 |
| Walls.MatchingCodeSeparation | 4 | 1 | 0 | 0 | 0 |
| Walls.MatchingCodeVariance | 1 | 0 | 0 | 0 | 0 |
| Total | 122 | 86 | 5 | 5 | 5 |

The default kernel accepted the 93,654,678-byte export from an empty
environment. I verified every root by name and declaration kind in
the export containing 13,335 theorems, 5,037 definitions, 610 inductives,
686 constructors and 612 recursors. This checks the formal statements.
The independent counts and spectral checks above remain finite
calculations.

Use the [export recipe](referee-report-physics-kernel.md#reproducing-the-replay)
and [declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
with this selector and the counts above.

```lean
  let selected (m : Name) := [
    `TDCSG.Smoothing.FourierOrbit, `TDCSG.Smoothing.FourierOrbitProfile,
    `TDCSG.Walls.MatchingCodeBasic, `TDCSG.Walls.MatchingCodeBridge,
    `TDCSG.Walls.MatchingCodeFault, `TDCSG.Walls.MatchingCodeFive,
    `TDCSG.Walls.MatchingCodeMotion, `TDCSG.Walls.MatchingCodeObstruction,
    `TDCSG.Walls.MatchingCodeOrdinary, `TDCSG.Walls.MatchingCodeSeparation,
    `TDCSG.Walls.MatchingCodeVariance, `TDCSG.Walls.MatchingCode].contains m
```
