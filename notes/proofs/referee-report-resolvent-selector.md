# Referee report on return resolvents and cyclic selectors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The return-resolvent and cyclic-selector results passed independent
review. The public imports expose the finite inverse, its counted
series, the shifted periodic readout and the Fourier selector
optimization. The geometric coding for marked disk returns and the
operator reduction to Fourier seeds have written proofs. The global
fold classification, full three-mode positivity comparison and local
stability estimates also have written proofs.
[Return resolvent](holonomy-return-resolvent.md) ·
[Cyclic selectors](physics-cyclic-selector.md)

## Marked even returns

1. The indices in the cleared Green identity are consistent with
   `RadialScan.edge`. At zero-based indices $i,j$, multiplicities are
   two for $i+j<n$, one for $i+j=n$, and zero otherwise. The
   $n+1$ bins are nonempty even at $n=0$. The Green recurrence uses
   an even left boundary and an odd right boundary, with both boundary
   corrections in size one. The source jump is
   $(1-w^2)(1+v^M)$. The factorization uses the existing exact
   inverse of $I+A^2$ and supplies a right inverse of $I-yA^2$.
   The diagonal centering and telescoping use the same cut weights
   as the count. [Green matrix](../../TDCSG/Continuation/ReturnResolventGreen.lean) ·
   [Finite reading](../../TDCSG/Continuation/ReturnResolvent.lean)

2. The inverse formula is checked for both endpoint cuts and handles
   $w=0,1$ by separate arguments. At $w=-1$ the Cayley parameter
   has a zero denominator. At a zero of $1+v^M$, with $w+1\ne0$,
   the first Green column is nonzero since its top entry is
   $(w+1)^2/w$. The factorization then makes $B$ times that
   column a nonzero kernel vector for the matrix being inverted.
   A cancelled scalar quotient can extend there even though the
   matrix is singular. An independent exact rational matrix
   calculation checked 455 cut evaluations through ten bins at seven
   values of $w$, including zero, one and negative values. Direct
   matrix powering returned the four-bin quarter moments $6,148$.

3. `hasSum_reading` uses the matrix geometric series under the
   operator norm bound. `recordMoment_eq_sum` identifies its
   diagonal coefficients with closed side-decorated records. This
   uses a marked start and two half-steps per physical period. The
   small-$z$ convergence follows near $w=1$, where the matrix
   ratio vanishes. The expansion in $v=w^2$ at $v=0$ comes from
   the rational identity. Its modulo-eight table is normalized,
   periodic and completely multiplicative. The mean-zero
   certificate uses the actual table, with zeros on the even
   residues. The written logistic coding is specific to the
   selected tangent subsystem, with $M=N-2$ bins and width
   $0<h\le 1/(4096N^3)$. The side test applies to every edge,
   including the closing edge.
   [Series and quarter cut](../../TDCSG/Continuation/ReturnResolventSeries.lean) ·
   [Geometric selection](physics-marked-returns.md#one-record-three-measurements)

4. A primitive root of order $2M$ gives $\zeta^M=-1$ and
   distinguishes the powers $2a$ and $2(M-a)$ modulo $2M$ at
   every interior noncentral cut. This checks both the common
   denominator and the nonzero two-by-two determinant. The midpoint
   uses one evaluation with the divisor $2\zeta^a$. The
   implementation reads the nearer cut and accepts a complex square
   root, whose choice is immaterial on the unit disk. Every
   contributing residue vanishes at index zero. The theorem therefore
   requires periodicity with the correct bin count and $c(0)=0$.
   The one-bin case only admits the zero table. The Dirichlet
   germ uses the same coefficients at positive indices. The Mellin
   interpretation, when used, is a separate written argument.
   [Two shifts](../../TDCSG/Continuation/ReturnResolventShifts.lean)

5. The exact criterion concerns the genuine starting germ with
   $\Re s>1$. A nonzero mean forbids every visit to one, including
   an interior visit. The proof uses membership in the existing
   path domain, which allows any target germ. On admissible paths
   the prescribed extension gives a lift. The same conclusion
   follows for the unshifted quarter cut from its zero mean.
   [Path domain](../../TDCSG/Continuation/PeriodicSeriesPath.lean)

## Cyclic selectors

1. Orthogonal right labels yield the maximum of the squared column
   residuals, including leakage. Taking the Hermitian part preserves
   the identity sum and the two-test bound. Rephasing the left
   labels fixes the three oriented overlaps to one cube root of
   their product. The Fourier eigenvalues are $3p_i$ and may vanish.
   Compress to the occupied subspace and extend by identity divided
   by three on its complement. The
   cyclic outcome average and the reflected complex conjugate
   average reduce to a real seed with diagonal one. The reverse
   construction gives a feasible resolution for every such seed.
   These operator steps have written proofs. Lean checks both
   wrong columns and the correct one on the actual complex
   characters and proves that their maximum is the scalar
   objective. [Fourier columns](../../TDCSG/Physics/CyclicSelectorPhase.lean)

2. The least-error predicate requires an attaining witness and a bound
   against every real seed. The positive determinant for
   $-1/2\le d<1$ uses $P>0$, guaranteed by at least two
   occupied modes. The direct normal equations and completion of
   the square justify the lower bound for every mixture. The sign
   of the half-mixture slope and the endpoint tests produce a
   witness on both branches. At $Q>0,d=1$ the determinant remains
   positive. At $Q=0,d=1$, use the separate two-mode proof,
   including $P=1/8$, or cancel the rational expression before
   evaluating. The rank-one formula handles coincident labels.
   The uniform triple gives zero for orthogonal labels, with no
   variable triangle phase. [Reduced optimization](../../TDCSG/Physics/CyclicSelector.lean)

3. For $0<u<1$ the feasible phases are exactly those with
   $Q\ge0$ and cosine in $[-1,1]$, by the principal minors of
   the Gram. The finite difference in $Q$ has the two stated
   switches. The maximizing $d$ crosses $1/2$ as $Q$
   crosses $Q_1=(1-2u^2)/27$ and crosses $d_0=3/(1+u)-1$
   in the opposite direction at $Q_2=(4u-3)(2u-1)(1+u)^2/81$.
   Comparing at the optimizer for the lower $Q$ on an increasing
   branch and at the optimizer for the higher $Q$ on a decreasing
   branch proves strict ordering. The two-mode bound supplies
   the endpoint value at $Q=0$. The two switch values enter the
   interior in disjoint ranges $1/2<u<1/\sqrt2$ and
   $3/4<u<2^{-1/3}$. The slope and second derivative formulas
   give a strictly positive curvature at either interior minimum.
   Independent exact checks gave $Q_1=7/675$ and minimum $3/25$
   at $u=3/5$, and $Q_2=1280/531441$ and minimum $5/24$
   at $u=7/9$. The neighboring errors therefore produce a
   two-to-one phase ambiguity near either minimum. Lean proves
   strict ordering through $u=1/2$ and the exact difference
   formula used in this written classification.
   [Ordering and stability](physics-cyclic-selector.md#two-distinct-losses-of-uniqueness)

4. For a positive seed the determinant identity and the principal
   minors of $R$ show $C\ge W$. Equality on a positive vector
   requires an edge of modulus one. A negative saturated edge gives no positive
   kernel vector, and a positive saturated edge forces the other
   two edges to coincide. The normal equation at an optimum then
   forces the uniform triple when every weight is positive.
   I checked the determinant identity, the minors and the saturated
   edge condition on 2,473 rational positive seeds. In rank two,
   compression leaves one edge in the unit interval, and clipping
   gives the Lean optimum. It agrees with the unconstrained result
   through $P=1/16$ and at $P=1/4$, with a strict penalty
   between these cases. Rank one always permits a positive optimum.
   [Positive comparison](physics-cyclic-selector.md#stability-and-positivity)

5. The disk construction uses a prepared Fourier superposition and
   a turn controlled by an orthogonal letter. Testing the orbit
   before erasure realizes the selector model. Erasure gives a
   decoder model whose optimum is the largest Fourier weight.
   At fixed $P$, the weight and the characteristic polynomial
   give $Q=g(P-g(1-g))$, which distinguishes both ambiguous
   branches. This comparison uses access to two different
   operations on the code. [Disk and decoder controls](physics-cyclic-selector.md#disk-and-decoder-controls)

## Builds, public clients and kernel replay

Lean 4.36.0 built the aggregate and the anonymous resolvent examples
in 10,296 jobs, with 20 existing unused-tactic warnings in the eightfold
and twelvefold critical-radius modules. All seven assigned Lean files
also passed individually through `lake env lean` with no warnings.
The source scan found no proof placeholders, uses of `native_decide` or
new axioms. The repository test driver passed 4,654 engine checks and
checked 16 animations without errors or gaps below three pixels.

A fresh client of `TDCSG.Continuation` checked a noncentral reflected
residue, a negative rational Cayley input, and the midpoint power
series. An odd-indicator table of mean $1/2$ lifts along the
constant path at two. It fails on the loop from two to one and back,
where the midpoint is the obstructed visit. The same loop lifts
for the quarter-cut coefficient table. A fresh client of
`TDCSG.Physics` checked the errors $1/9$ and $1/12$ at
$z=-1/2$ and $1/2$, an upper-branch instance with strictly
positive half-mixture slope, and the clipped positive two-mode formula.

The 91 public roots include generated equations, projections and
recursors. All their axiom checks reported only subsets of
`propext`, `Classical.choice` and `Quot.sound`. The default Lean
kernel accepted their 322,607,993-byte export from an empty
environment. The export contains 36,918 theorems, 9,672 definitions,
946 inductive types, 1,034 constructors and 948 recursors. I verified
that every selected root was present with its expected declaration
kind and that the stream used exactly the three standard axioms.

| Module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Continuation.ReturnResolvent` | 4 | 3 | 0 | 0 | 0 |
| `Continuation.ReturnResolventGreen` | 5 | 3 | 0 | 0 | 0 |
| `Continuation.ReturnResolventSeries` | 12 | 1 | 0 | 0 | 0 |
| `Continuation.ReturnResolventShifts` | 7 | 3 | 0 | 0 | 0 |
| `Physics.CyclicSelector` | 24 | 13 | 1 | 1 | 1 |
| `Physics.CyclicSelectorPhase` | 10 | 3 | 0 | 0 | 0 |

Use the [export procedure](referee-report-physics-kernel.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and this module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.ReturnResolvent, `TDCSG.Continuation.ReturnResolventGreen,
    `TDCSG.Continuation.ReturnResolventSeries, `TDCSG.Continuation.ReturnResolventShifts,
    `TDCSG.Physics.CyclicSelector, `TDCSG.Physics.CyclicSelectorPhase].contains m
```

The exact cut inversion and phase ordering each describe noiseless
measurements. A next test for boundary reconstruction is the worst
absolute error of the two-shift readout when the rational function
itself must first be reconstructed from finitely many perturbed
moments. For cyclic selectors, compare the repeated-letter readout
with the decoder weight as a second measurement on either side of
each minimum.
