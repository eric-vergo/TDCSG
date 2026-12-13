# Referee report on records, spin and spectra

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** I found no blocking mathematical error in the record,
information, spin or spectral arguments of [the paper](../physics.md),
§1.3 and §§3–7, with the qualifications below. The closed Fibonacci
error curve is a written contribution of this review. Its finite checks
are separate from the Lean development.

## What the compiled library establishes

A fresh Lean file importing `TDCSG` passed 17 examples without warnings.
These included the wraparound seven-site arc for $m=3$, loss $2/9$ one
site later, the leaking outcome with probabilities $1/18$ and zero,
agreement at seam index $-2$, a positive lattice sign, recovery with
a constant lost bit and failure with a copied bit, the opposite-disk
two-cycle, the different spectral membership tests at zero, reading
counts at $2,5,11$ and the four [spectral controls](physics-spectral.md).
Axiom queries on 34 distinct declarations across these topics returned
only `propext`, `Classical.choice` and `Quot.sound`. These tests exercised
the compiled declarations. See the [kernel report](referee-report-physics-kernel.md)
for the separate checks of proofs.

* [Fibonacci](physics-fibonacci.md) proves recovery of the intercept
  from surviving half-open data and the seam at zero. In the written
  closure argument, integer changes of lift cancel in the differences.
  Every limit has a subsequence from one side. Irrationality permits
  just one integral floor argument per intercept, so the two choices
  can differ only on the adjacent pair there. Distinct intercepts
  disagree arbitrarily far forward even after both seam corrections.
* [Exact](physics-code.md) and [approximate](physics-approx.md) recovery
  use the same physical encoder at different cuts. The formal decoder
  identities apply on reached inputs. They cover all matrix units,
  and the approximate identity allows a reference. Permutation
  optimality is formal. Optimality over arbitrary channels is written.
  For general histograms, the normalized retained sums occupy mutually
  orthogonal subspaces by row injectivity. The surviving difference
  of the two phase inputs has trace norm $2F$ even for unequal fiber
  sizes, since the two eigenvalues per shared outcome are
  $\pm\sqrt{P_0(e)P_1(e)}$. Contraction gives the lower bound $1-F$,
  attained by a phase flip of probability $(1-F)/2$.
* [Detector recovery](physics-holography.md) requires a constant lost
  label as well as an injective retained one. Copying an injective
  label destroys recovery when there are at least two inputs. For a
  singleton the copy is constant. Neither the rank with a reference
  nor the integrated rank of placed records detects this criterion.
* [Wire entropy](physics-entropy.md) counts crossing directed edges
  for disjoint sides. Reconstruction uses only distinct pairs. The
  orbit threshold is existential in the seed and assumes an order
  admitting an infinite group at some radius. In the written fermion
  construction, commuting an occupied internal pair past any occupied
  mode costs two exchanges. The residual signs depend only on the
  crossing occupations and preserve the Schmidt weights. The commuting
  penalties have one common vacuum of the paired and unused factors.
  The full gap requires a nonempty window. The stated even excitation
  uses a pair. This is a family of finite Hamiltonians.
* [Spin](physics-spin.md) uses the prescribed lift and a varying metric.
  The cover retains the fivefold sign by parity. For the [return
  spectrum](physics-spectral.md), `gauge_pull` is pointwise on the
  half-open section. The bounded linear operator `spin` acts directly
  on the circle in periodic coordinates. Its Fourier basis and adjoint
  identities establish genuine operator spectra. A formal unitary
  identification with a separate interval Hilbert space is unnecessary
  for these statements. The finite trace estimate concerns each fixed
  positive power. The unbounded clock test counts proposed levels only.
* [Prime modes](physics-primes.md) classify normalized scalar readings.
  The small physical representatives require a reading, and the common
  strict ball requires positive slack above criticality. The Frobenius
  theorem concerns a primitive root in a field containing it. The Euler
  factors use external splitting theory. Their unramified logarithmic
  derivatives carry coefficient $(4/d)d\log p$. The Bell entropy uses
  an extra state choice. Nothing in these calculations establishes a
  trace formula for rational primes or a conclusion about zeta zeros.

## Independent finite calculations

1. For both seeds I counted actual cyclic substrings by slicing two
   periods at all starting residues. Equal blocks with $1\le m\le50$
   gave $6m-4a$ common patterns, each unique per seed, for every
   $0\le a\le m$ at length $2m+1+a$.
2. For Fibonacci inflations $k=0,\ldots,12$, binary search for the
   first unequal histogram gave lengths
   $4,6,10,16,26,42,68,110,178,288,466,754,1220$.
   Marginalization makes equality monotone toward shorter lengths.
   The written weighted minimum argument is valid because dropping
   an endpoint reduces interior cost for every nonempty interior,
   and the two-letter counts agree. A minimizing difference matrix
   has zero margins and therefore all four entries nonzero.
3. For $k=0,\ldots,11$ I also checked all 1,008 lengths counted across
   levels from $2S-1$ through $3S$, $S=A+B$. The direct counts gave
   $3S$ distinct patterns per seed and exactly
   $2\min(d,S)+\min(d,A)+\min(d,B)$ missing partners at excess $d$.
   This check used no maximal-run recurrence.
4. For every permutation on one through five points and every point
   cut, I enumerated the occupied pairs, signed each term by the
   inversion parity of its occupied modes in side order and formed
   the unnormalized Gram matrix $G$. All 4,282 cases satisfied
   $\operatorname{tr}G=2^n$ and $G^2=2^{n-c}G$, where $n$ counts points
   and $c$ counts crossings. This test includes loops and reverse wires.
5. Direct evaluation of the fifth cyclotomic polynomial modulo every
   prime below 1,000 agreed with the reading counts. For each prime
   other than five I also checked the first positive exponent giving
   residue one modulo five.

These finite enumerations are checks of formulas. They do not certify
general theorems, physical implementations or the external literature.
