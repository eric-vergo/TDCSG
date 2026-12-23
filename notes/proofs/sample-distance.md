# Individual sample distance at base 512

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Take the four initial readings on each stride-nine row starting at
$1,2,4,5,7,8$. These are the 24 mode indices $t$ with $0\le t<36$ and
$3\nmid t$. The inputs have zero constant term and degree at most eight
over $E=\mathbb Q(\omega)$, where $z=\exp(-2\pi i/9)$ and $\omega=z^3$.
At this cap each positive chain total is its input coefficient, since
the next index on the chain is already at least 512. The distance
counts disagreeing complex readings in the resulting 24-coordinate
record. [Sample and chain-total theorems](../../TDCSG/Continuation/SampleDistance.lean)

**The minimum distance is twelve.** Any thirteen readings determine
the totals. Twelve can fail if all are taken in one phase class.
Five suffice when they contain a whole row and a sample from the
other class. These are exact comparisons of complex values.
[Unconditional distance and recovery](../../TDCSG/Continuation/SampleNodes.lean) ·
[Analytic enclosures](sample-nodes.md)

## When one row agrees

On a whole stride-nine row the four geometric sequences from odd heads
$1,3,5,7$ have distinct bases. The ordinary Vandermonde test kills the
value of each head polynomial at the row's phase $z^s$. Over $E$ the
minimal polynomial of that phase is $Y^3-\omega^s$. The head at one has
degree at most three and the other heads have degree at most one.
Divisibility therefore gives the difference polynomial
$c(X^8-\omega^s X)$. A nonzero member vanishes at a mode $t$ exactly
when $t\equiv s\pmod 3$. Thus inputs that agree on a whole row either
coincide or differ on precisely twelve samples. One complete row plus
any single sample from the opposite stride-three class suffices for
exact recovery. Keeping all twelve samples in one stride-three class
gives an ambiguity. [Whole-row dichotomy](../../TDCSG/Continuation/SampleDistance.lean) ·
[Five-survivor theorem](../../TDCSG/Continuation/SampleDistanceCertified.lean) ·
[Cap-eight examples](../../scripts/continuation/SampleDistance.lean)

## Seven agreements in one stride-three class

Thirteen agreements force seven in at least one block $t=u+3k$ with
$u\in\{1,2\}$ and $0\le k<12$. When every complete row contains a
disagreement, each residue of $k$ modulo three contains at most three
selected positions. Seven positions occupy all three residues with
counts a permutation of $(3,3,1)$ or $(3,2,2)$. This leaves
$3\cdot4^3 + 3\cdot 4\cdot6^2=624$ possible sets. Choose the least
position $a$ in each residue class. Subtract its reading from every
other reading of that class. The terms from indices $1,2,4,8$ cancel
because their stride-three frequency raised to the third power is one.
The four remaining columns are indexed by $n=3,5,6,7$. The entry for
a pair $(a,k)$ is $b_n^k-b_n^a$, where
$b_n=\exp(-2\pi i\log n/(3\log 2))$. The factor
$\mathrm{node}(512,n)^u$ is nonzero and can be incorporated into the
coefficient of its column. If this four-by-four matrix is invertible,
the four coefficients vanish. The remaining terms are constant within
each stride-nine row, so any of the selected agreements then forces a
whole agreeing row and hence distance twelve or zero. Independently of
these determinants, the whole-row dichotomy gives a lower bound of six
samples for distinct inputs. [Reduction and six-sample bound](../../TDCSG/Continuation/SampleDistanceReduction.lean)

## Exact integer check and its required enclosure

Use the rational nodes with Gaussian integer numerators
$(-984209,177007)$, $(150077,988674)$, $(645397,763847)$ and
$(919702,392617)$ and common denominator $D=10^6$. Their complex norms
are at most one. Multiplying each matrix entry by $D^{11}$ makes
every entry a Gaussian integer, since $0\le a,k\le 11$. The integer
determinant equals $D^{44}$ times the rounded complex determinant.
For each of the 624 patterns, the Lean kernel checks that at least
one determinant coordinate has absolute value exceeding $2D^{44}$.
The enumeration chooses seven indices from a sorted list of twelve,
uses the three-residue count as its guard and replays the checks in
chunks. [Exact determinant certificate](../../TDCSG/Continuation/SampleDistanceCertificate.lean)

The transfer needs the complex norm error between each exact node and its
rounded node to be at most $10^{-4}$. Both sets of nodes have norm at most
one, so telescoping bounds each entry error by $22\cdot10^{-4}$.
The determinant expansion has 24 terms with four factors of norm at
most two. Telescoping again bounds the determinant error by
$24\cdot4\cdot 2^3\cdot22\cdot10^{-4}=1.6896$. The rounded
determinant bound of two then implies invertibility.
The [four analytic enclosures](sample-nodes.md) complete the proof.
The determinant error bound compares exact and rounded model nodes.
Recovery from noisy
sample amplitudes would require bounds for the reconstruction maps.
[Perturbation theorem](../../TDCSG/Continuation/SampleDistancePerturbation.lean) ·
[Transfer of the node bounds to distance and recovery](../../TDCSG/Continuation/SampleDistanceCertified.lean)

The public import and named downstream checks build with implicit
arguments disabled for the downstream file. The checked declarations
use only `propext`, `Classical.choice` and `Quot.sound`.
[Downstream tests and axiom replay](../../scripts/continuation/SampleDistance.lean)
