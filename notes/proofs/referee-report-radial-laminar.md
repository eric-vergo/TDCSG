# Independent review of marked radial scans and laminar tensor cuts

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The marked record scan and simultaneous tensor rank theorem passed review
through the public Lean imports. I found no gap in the written scan
inversion or the planar tree construction. The disk realization,
integral Smith form, real stability estimate and polygon criterion have
written proofs. The formal results use symbolic return records and
finite coefficient arrays.

## Marked radial returns

1. A fixed point of the $p$th power of the physical two-block word makes
   a cyclic record of length $2p$ under the auxiliary step. Reading the
   first two normalized sites means reading distances to zero and one
   at consecutive physical block starts. The odd block start has its
   side reversed by the auxiliary reflection. A saturation edge has
   one source-side choice, including when that edge closes the record.
   Selection from a larger census uses the bins, sides and transitions
   throughout the return. The contraction gives a unique start for each
   accepted record, including repeats of shorter records. Lean checks
   the cardinality recursion and equality with the weighted matrix
   reading. The physical correspondence uses the written tangent coding.
   [Tangent coding](physics-tangent-spectrum.md#an-exact-subsystem-at-finite-width) ·
   [Marked records](../../TDCSG/Physics/RadialScanRecords.lean)
2. The reversed minimum kernel has determinant $2^{2M-1}$ by triangular
   factorization. The first columns of $Q^k$ have pivot $(-1)^k$ in row
   $k+1$. Multiplying their rescaled basis by $C^{M-1}$, reversing its
   order and shifting by the identity gives the observation determinant
   of magnitude $2^{M(M-1)}$. In the Smith argument the adjugate gives
   column $j$ a factor $4^j$ before division by two. The row factors in
   $D$ restore it except in the last row. Clearing that row with the
   first column preserves divisibility since its other entries are four.
   After extracting the column factors, the determinant calculation
   gives an integer unimodular basis. This yields all invariant factors
   and the exact largest denominator of an inverse reading.
   [Inversion and Smith form](physics-radial-scan.md#determinant-and-smith-form)
3. After row reversal, the observation-column matrix is totally
   nonnegative. Each Krylov prefix inherits this from the preceding
   prefix by multiplication and expansion along the new first column.
   Thus cofactors give the alternating sign pattern needed for one
   common worst-case data vector. That input makes all binomial readings
   vanish except the last. The absolute tridiagonal walk from the last
   row has total mass $4^{M-1}$ and hits the first row with mass one at
   its first possible step. Pairing with $(1,2,\ldots,2)$ gives the
   exact sup-norm amplification $2\cdot4^{M-1}-1$, also valid for one
   bin. This is a real error bound for raw counts at fixed periods.
   [Stability calculation](physics-radial-scan.md#stability-for-raw-weighted-counts)
4. For the one-site obstruction the squared eigenmodes center to odd
   cosine modes. The finite Vandermonde argument separates the distinct
   eigenvalues, and the odd Chebyshev polynomials span the antisymmetric
   profiles on the positive half of the grid. For the continuum anchor,
   dominated convergence removes the two edges incident to the shrinking
   bin. The remaining even powers of $K$ give triangular probes in
   $1,t^2,t^4,\ldots$. Polynomial density after $u=t^2$ determines a
   bounded measurable profile almost everywhere. A finite scan only
   determines one weight per bin.
   [One-site and continuum arguments](physics-radial-scan.md#one-site-blindness-and-the-continuum)

Exact independent calculations checked the determinant, largest inverse
denominator and sharp norm for $M=1,\ldots,10$, all Smith determinantal
divisors for $M=1,\ldots,6$, and decorated path totals for the first $M$
physical periods for $M\le4$. A decimal replay for $M=4$, $N=6$ and
$h=1/(8192N^3)$ found 13 and 309 distinct anchored starts for physical
powers one and two. It verified the bins, sides and each physical block
equation, with maximum coordinate residual below $3\times10^{-45}$.
These are finite numerical checks of the written correspondence.

## Laminar tensor cuts and planar prices

1. The eliminated column space contributes at most its dimension times
   the original marginal bound by expansion in an orthonormal basis.
   Its complementary projection acts on one side of every remaining
   assigned cut because the eliminated cut is inclusion-minimal.
   The argument includes equal cuts and disjoint cuts and keeps the
   original target in the residual at every step. No commutation or
   individual summand norm bound enters. The assigned theorem implies
   the sum-of-minima inequality by choosing minimizing cuts. Lean's
   named `recovery` and `recovery_shared` give the same-summand corollary.
   Nonempty alphabets make both the target mass and the split rank
   positive. Price takes a logarithm only with positive retained
   fraction and nonnegative cut weights.
   [Assigned estimate](../../TDCSG/Tensor/LaminarEstimate.lean) ·
   [Shared marginal](../../TDCSG/Tensor/LaminarShared.lean) ·
   [Weighted price](../../TDCSG/Tensor/Laminar.lean)
2. The crossing control uses two distinct binary labels in the target.
   Both cut matrices have rank four, while the corresponding term has
   rank at most one on its own cut. This gives a failure of simultaneous
   rank recovery at zero error. For any incompatible pair of splits,
   padding outside four representative sites with singleton alphabets
   preserves the counterexample. Conversely, putting a fixed root on
   the complement side orients every compatible split family into
   nested or disjoint sets. The square example has two side-wire
   summands and two target diagonal wires. The direct expansion of its
   powers has exponentially many terms, and the example does not
   refute the weighted price bound with a logarithmic loss.
   [Crossing control](../../TDCSG/Tensor/LaminarCrossing.lean) ·
   [Written characterization](tensor-laminar.md#why-crossing-cuts-fail-in-lean)
3. The pair-distance objective strictly decreases when two incompatible
   positive splits are replaced at equal weight by two opposite cell
   splits. For one support a price-preserving choice always exists.
   For convex-position demands, two conflicting choices would give
   two edges between alternating cells, hence a proper crossing.
   The additional hull demand fixes the total length, and the metric
   ball intersection argument adds spare sites without increasing it.
   For necessity, equality of a support's subtree length with its
   half-perimeter saturates every edge in its cyclic tour. A crossing
   pair then gives a unique largest pairing sum, impossible in a tree.
   I checked the stated interior-point example by the same pairing test.
   Tree labels may coincide, and contracting unused edges preserves
   the claimed bounds. The proof also bounds the price of an arbitrary
   shared source on the dominated tree by its planar price via the
   same cyclic-tour comparison on each source support.
   [Written planar criterion](tensor-laminar.md#uncrossing-and-an-exact-polygon-criterion-written)
4. The preprint's Corollary 1.2 has the same planar cost for shared
   indices and a single expensive actual wire summand in the asymptotic
   conclusion. Its hypotheses allow a separate, potentially large
   divisible error. Orthogonal projections may destroy divisibility,
   so the laminar theorem gives an independent ordinary-norm argument
   for the geometries above. It uses neither a spectral functional nor
   a direct-sum law for the cut integral.
   [Arithmetic tensor geometry, Corollary 1.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L261-L282)

## Build, clients and kernel replay

`lake build TDCSG` passed with the existing 20 unused-tactic warnings
in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
`lake test` passed 4,654 checks and 16 animation replays. Each of the
11 module sources also passed standalone Lean elaboration. Fresh clients
of `TDCSG.Physics`, `TDCSG.Tensor` and `TDCSG` checked reconstruction
over $\mathbb Z/9\mathbb Z$, the one-bin case over $\mathbb Q$, the
integer tridiagonal identity and a literal weighted count. A tensor
client used two nonzero copies of one quarter of the 11-valued diagonal,
with relative norm error exactly one half, to obtain the three ranks
at least five. It also checked the rank-four crossing control and
calibrated a pair distance for the star on $0,1,i$.

| Modules selected by definition | Modules | Public theorems | Public definitions | Exported theorems |
| --- | ---: | ---: | ---: | ---: |
| `TDCSG.Physics.RadialScan*` | 3 | 15 | 9 | 5,591 |
| `TDCSG.Tensor.Laminar*` | 8 | 30 | 20 | 20,554 |

I audited all 74 roots using `#print axioms` and matched each root's
kind in the two `leanexport` 3.1.0 streams. The printed and exported
axioms in each batch were exactly `propext`, `Classical.choice` and
`Quot.sound` in aggregate. Lean 4.36.0 accepted each export separately
from an empty default kernel. The replay checks each selected public
declaration and its dependencies, while the geometric and numerical
claims above depend on their stated written arguments.

For reproduction use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and [declaration kinds](referee-report-walls-star.md#reproducing-the-replay).
Use these module selectors separately with `import TDCSG` and the
export module `TDCSG`.

```lean
let radial (m : Name) := m.toString.startsWith "TDCSG.Physics.RadialScan"
let laminar (m : Name) := m.toString.startsWith "TDCSG.Tensor.Laminar"
```

The two results give different tests for regional observables. A sequence
of moments from two marked sites can separate every radial weight even
with exponential sensitivity. Overlapping tensor cuts can lose a common
rank witness even with exact readings. For the scan, the next test is
whether adding a second anchor reduces the worst-case amplification on
the same bin family. For the tensor estimate, the binary square tests
whether a subexponential number of terms can exploit crossing cuts at
large tensor powers.
