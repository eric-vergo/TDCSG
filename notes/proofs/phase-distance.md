# Equality at the base-512 sample distance

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For zero-constant polynomials of degree at most eight over
$E=\mathbb Q(\zeta_3)$, the only unrecoverable twelve-survivor sets
are the two complete classes modulo three in the 24 indexed samples.
A nonzero difference attains distance twelve exactly when it is a
scalar multiple of $X^8-\omega^s X$ for $s=1$ or $2$, where
$\omega=\exp(-2\pi i/3)$. Any ten survivors that meet both classes
already recover the polynomial and hence its chain totals.
[Classification and mixed recovery](../../TDCSG/Continuation/PhaseDistance.lean) ·
[Sample model](sample-distance.md)

## Reduction to four differences

With a whole agreeing row and a survivor of the other phase, the
existing degree-three minimal-polynomial test forces equality. Otherwise
choose the earliest survivor in each occupied stride-nine row as its
anchor. At most six anchors are needed, leaving at least four differences
from ten survivors. Each selected difference has endpoints in one row.
Each row supplies at most two selected differences, which share its anchor.

The columns at indices $1,2,4,8$ are constant along each row and cancel
under subtraction. For the other four columns, the entry from endpoints
$a<b$ is $z_j^b-z_j^a$, with
$z_j=\exp(-2\pi i\log n_j/\log 512)$ and $n_j\in\{3,5,6,7\}$.
The determinant certificate forces the four nonperiodic coefficients
to vanish. Agreement at any one retained mode then extends to its complete
row. [Pair selection](../../TDCSG/Continuation/PhaseDistancePairs.lean) ·
[Within-row reduction](../../TDCSG/Continuation/PhaseDistance.lean)

## Exact certificate and precision

There are 28,320 admissible sorted patterns of four edges on the six rows. Four
distinct rows give 19,440 patterns. One repeated row gives 8,640, and
two repeated rows give 240. The check uses Gaussian integers at scale
$10^9$ for the rounded powers and verifies a determinant coordinate
larger than $10^{-3}$ in absolute value after rescaling. The kernel checks
the edge table against the underlying powers and groups the determinant
checks by the first two edges. [Integer certificate](../../TDCSG/Continuation/PhaseDistanceCertificate.lean)

The power enclosures have error at most $3t/10^9$ at mode $t\le35$.
Both exact and rounded difference entries have norm at most two. The
determinant perturbation is at most $768\cdot210/10^9$, so the exact
determinants have norm greater than $1/2000$. Cramer's rule bounds each
nonperiodic coefficient by $768000\log(512)\,\delta$ if all endpoint
sample magnitudes are at most $\delta$ on four certified pairs.
[Frequency enclosures](../../TDCSG/Continuation/PhaseDistanceNodes.lean) ·
[Power enclosures](../../TDCSG/Continuation/PhaseDistancePowers.lean) ·
[Determinant and Cramer bounds](../../TDCSG/Continuation/PhaseDistanceTransfer.lean)

Over complex coefficients, the ten positions
$\{1,2,4,10,11,13,19,20,28,29\}$ admit a nonzero null polynomial.
Its four power-of-two columns evaluate a cubic in the row phase, with
roots at the three retained row starts. The same mask admits exact
recovery over $E$ and arbitrarily small sample magnitudes with one
coefficient fixed at one. The formal argument approximates the complex
null polynomial over $E$. The rational span of $1,\omega$ is dense in
$\mathbb C$ because $\omega$ has nonzero imaginary part, and the finite
sample sums control the effect of coefficient approximation.
Translating the approximating sequence by any admissible input gives
discontinuity at every point of the inverse on that mask.
[Complex-coefficient witness](../../TDCSG/Continuation/PhaseDistance.lean) ·
[Density and instability](../../TDCSG/Continuation/PhaseDistanceInstability.lean)

For any mask with at least ten survivors, the following written
argument gives a sharper criterion. A Lipschitz coefficient inverse exists
over $E$ exactly when at least four rows are occupied. This is also the
criterion for injectivity over $\mathbb C$. With fewer rows, use a cubic
vanishing at their phases and the same density argument. With four or more
rows and every row incomplete, the four-difference certificate kills the
nonperiodic coefficients. A complete row instead gives an ordinary
four-node Vandermonde matrix at the ninth powers of the frequencies for
$1,3,5,7$. The coefficient equations include $p_5=p_7=0$ and
$p_3+z^s p_6=0$ at the complete row $s$. Some other row $t$ contains a
pair because a complete row and five isolated samples have size nine.
Subtracting this pair gives $p_3+z^t p_6=0$. The factor of the difference
at index three is nonzero because $3^\ell$ is never a power of two for
the positive separation $\ell$ in the row. The distinct phases then kill
$p_3,p_6$. In either case four distinct phases kill the remaining cubic.
A complex matrix that is injective has a bounded inverse on its image,
and there are finitely many masks.

For nine survivors meeting both phase classes over $E$, one whole
row already suffices together with a sample from the other class.
If every row is incomplete, the four-difference argument works
with at most five occupied rows. With six occupied rows and every
row incomplete, there are exactly three independent within-row
differences before applying the sampling matrix. The universal
recovery question for that split remains open here.

The finite minor check is related to full-spark frame criteria. Prime-order
Fourier minor results depend on root-of-unity frequencies. The four
logarithmic frequencies here use direct enclosures and integer checks.
The finite jet obstruction uses a degree cap and spanning displacement
blocks for specified analytic lifts. Its input certificate concerns the
existence and action of those lifts, while the present input certificate
concerns four explicit frequencies. [Alexeev, Cahill and Mixon](https://arxiv.org/abs/1110.3548) ·
[Tao](https://arxiv.org/abs/math/0308286) · [Finite jet obstruction](holonomy-jet-obstruction.md)

## Checked declarations

`recover_of_ten_mixed`, `twelve_survivors_ambiguous_iff`,
`sample_distance_eq_twelve_iff`, `nonperiodic_coeff_bound` and
`ten_mixed_complex_collision` are in `Base512.PhaseDistance`, along with
`denseRange_coefficient_field` and `exact_recovery_without_stability`.
The public-import tests include five-plus-five and six-plus-six masks
with all rows incomplete, and an ambiguity on the second complete
phase class. The instability check produces a normalized input with
arbitrarily small readings and at least one nonzero reading. The focused
and umbrella builds passed. The four linked scripts passed with warnings treated as errors and the axiom checks
reported `propext`, `Classical.choice` and `Quot.sound`.
[PhaseDistance](../../scripts/continuation/PhaseDistance.lean) ·
[PhaseDistanceInstability](../../scripts/continuation/PhaseDistanceInstability.lean) ·
[SampleDistance](../../scripts/continuation/SampleDistance.lean) ·
[SampleNodes](../../scripts/continuation/SampleNodes.lean)
