# Inverse estimates for translation masks and exponential sums

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Two focused transfers were committed after the cycle 22 record at `84064b4`
and before the pause. The progression result gives the least possible
natural exponent $m$ for a uniform inverse estimate on $m$ equally spaced
taps. The distribution result proves the bound asked for in Lawton’s
Conjecture 1.1 with explicit constant $3e$ and proves the requisite density
exists. The existence of a universal constant also follows from Nazarov’s
1993 inequality. The strongest remaining comparisons are the optimal
constant with an exponent determined by the number of terms, and the
inverse exponent for arbitrarily placed taps.
[Progression theorem](../../TDCSG/Walls/MaskProgression.lean#L203) ·
[Distribution theorem](../../TDCSG/Continuation/TrigDistribution.lean#L91) ·
[Lawton, p. 572](https://www.mathnet.ru/eng/jsfu793) ·
[Nazarov, Theorem I](https://www.mathnet.ru/eng/aa397)

## A sharp power for equally spaced taps

A translation mask takes weighted sums of shifted values of a summable
input $c\colon\mathbb C\to\mathbb C$. Here summability is counting measure,
so $M$ bounds $\sum_x|c(x)|$. For $m\ge1$, take positions $a+jd$ with
$d\ne0$ and $0\le j<m$, complex weights $w_j$ and a uniform residual bound
$\left|\sum_jw_jc(z-a-jd)\right|\le\varepsilon$ for every $z$. For every
tap index $b$ and input point $x$, Lean proves
$$
|w_b|\,|c(x)|^m
\le
m\binom{m-1}{b}\,\varepsilon\,M^{m-1}.
$$
The weights may vanish. When $w_b\ne0$ this controls the point value
with power $1/m$ of the residual. The integer-line theorem is applied
to the coset $x+d\mathbb Z$ and samples the residual on its translate by
$a$. Thus the plane result uses a full progression of allowed positions,
even when some slots have weight zero.
[Integer-line estimate](../../TDCSG/Walls/MaskProgression.lean#L169) ·
[Plane estimate](../../TDCSG/Walls/MaskProgression.lean#L179) ·
[Mask notation](../../TDCSG/Walls/MaskProgression.lean#L203)

The proof replaces inversion by a polynomial telescope. For each integer
tuple, one kernel omits each coordinate. Summing the kernels isolates
the all-zero tuple when the coordinate sum is $b-j$ for a tap index $j$.
With the other coordinates fixed, summing in the omitted coordinate
reconstructs one residual sample. The other $m-1$ factors are bounded
by the summable mass, and the binomial comes from the coefficient
bound for each kernel. This argument works by absolute summability and
uses no division by a Fourier symbol. Finite-support controls from the
fixed binomial difference mask rule out every natural exponent below $m$
already on the integer taps $0,\ldots,m-1$, at each choice of distinguished
tap. That is the sharpness assertion in Lean. The factor
$m\binom{m-1}{b}$ is an explicit sufficient constant. Its optimality is
a separate question. For arbitrary placements the existing public upper
exponent is $2^{m-1}$, and the progression examples give a uniform lower
bound of $m$ over that wider class. The gap for $m\ge3$ is outside this
progression proof.
[Kernel identity](../../TDCSG/Walls/MaskProgressionKernel.lean#L172) ·
[Lower example](../../TDCSG/Walls/MaskPowerLower.lean#L157) ·
[Least exponent](../../TDCSG/Walls/MaskProgression.lean#L216) ·
[General mask bound](../../TDCSG/Walls/MaskPowerBound.lean#L81) ·
[Earlier mask audit](../proofs/referee-report-mask-poles.md#weighted-masks)

## Lawton’s finite-frequency question

For a sum $f(t)=\sum_{j=0}^{n}a_j e^{i\omega_jt}$ with $n\ge1$, distinct
real frequencies and nonzero complex coefficients, let $H=\max_j|a_j|$.
At each $u>0$, the symmetric proportions of $[-L,L]$ on which $|f|<u$
converge to a number $J_f(u)\in[0,1]$. Conjecture 1.1 on p. 572 asks
for an absolute bound on the constants $C_n$ in equation (3),
$J_f(u)\le C_n(u/H)^{1/n}$. The Lean statement gives
$J_f(u)^n|a_j|\le(3e)^n u$ at every coefficient, equivalently the bound
with $C_n=3e$. This is the finite trigonometric-polynomial part of the
paper. Lawton’s general bounded-spectrum result treats nonzero Bohr
almost periodic functions with function-dependent data.
[Published Lawton, pp. 571–572, equation (3) and Conjecture 1.1](https://www.mathnet.ru/eng/jsfu793) ·
[Exact Lean statement](../../TDCSG/Continuation/TrigDistributionBasic.lean#L41) ·
[Unconditional bound](../../TDCSG/Continuation/TrigDistribution.lean#L91)

The displayed base-case choice $C_1=1/2$ fails in the published
proof as well as the preprint. For $f(t)=\tfrac14+e^{it}$ and
$u=\tfrac32$, the modulus is everywhere at most $5/4$ so the density
is one. The proposed bound with that constant gives $3/4$. Lean
checks the strict sublevel on every positive window. This rejects
the numerical choice $1/2$ and leaves the bounded-sequence assertion
as proved above.
[Published base case, p. 572](https://www.mathnet.ru/eng/jsfu793) ·
[Preprint, p. 2](https://arxiv.org/pdf/1904.09373#page=2) ·
[Lean counterexample](../../TDCSG/Continuation/TrigDistributionBasic.lean#L86)

### Why the proof gives $3e$

On the unit circle write $\delta$ for the relative length of the
positive-measure sublevel of a polynomial $P$ of degree $D$. The
logarithmic derivative splits over roots inside and outside the unit
circle. Reflection makes the root sums rational functions with
nonnegative real part. Clearing their denominators and using the
logarithmic Mahler formula gives a nonnegative integrable function
$g$ of circle mean at most $\delta$, with
$$
\delta\max\{|zP'|,\ |DP-zP'|\}
\le \tfrac32 D\,|P|e^{g}.
$$
The root decomposition and estimate are valid almost everywhere,
including when the polynomial has roots on the circle. After removing
a monomial factor, one chooses $zP'/D$ or $P-zP'/D$ according to which
retains at least half the target coefficient. Each choice removes
one term. The accumulated multiplier is $3^n$, where $n$ is the
number of terms removed, and the sum of the logarithmic majorants
has average at most $n$ on the sublevel. Choosing a point there
where this sum is at most $n$ gives $(3e)^n$ in the power form.
Akhtari and Vaaler’s differentiation of a polynomial and its
reflection gives a precedent for coefficient control by deleting
terms using both ends of the support.
[Derivative estimate](../../TDCSG/Continuation/CircleMajorant.lean#L284) ·
[Coefficient induction](../../TDCSG/Continuation/TrigDistributionPrune.lean#L121) ·
[Circle estimate](../../TDCSG/Continuation/TrigDistribution.lean#L51) ·
[Akhtari and Vaaler, §2](https://arxiv.org/pdf/1810.12413#page=4)

For the passage to real frequencies, simultaneous near-returns give
$q\to\infty$ with each $q\omega_j$ approaching an integer. The
rounded frequencies are eventually distinct. Rescaling $[-\pi q,\pi q]$
to one circle gives uniform approximation and keeps all coefficient
moduli. The independent density argument handles the discontinuity
of the indicator at $|f|=u$. In $|f|^2-u^2$ the extreme frequency
difference has a nonzero coefficient occurring only once. Packing
translates and cancelling other frequencies makes the upper density
of the boundary strip tend to zero with its width. Polynomial
approximation gives convergent means for the continuous cutoffs.
These steps justify passage along the near-return windows to the
actual limiting density.
[Near-returns](../../TDCSG/Continuation/TrigDistributionCircle.lean#L40) ·
[Circle-to-line transfer](../../TDCSG/Continuation/TrigDistributionCircle.lean#L200) ·
[Boundary strip](../../TDCSG/Continuation/TrigDistributionThin.lean#L193) ·
[Existence of density](../../TDCSG/Continuation/TrigDistributionMean.lean#L166)

### What the earlier inequality already gives

Apply Nazarov’s measurable-set inequality to $I=[-L,L]$ and
$E=I\cap\{|f|<u\}$. Since the complex exponents are purely
imaginary, its exponential prefactor is one. It bounds
$|E|/|I|$ by $A(u/\sup_I|f|)^{1/n}$ for absolute $A$.
Averaging $f(t)e^{-i\omega_jt}$ recovers $a_j$ as $L$ grows,
so the limiting supremum dominates $H$. This already bounds the
upper density, and the separate existence argument supplies the
density in Lawton’s formulation. The Lean implication from a
finite-interval estimate is conditional on that estimate. The
unconditional Lean result with $3e$ uses the whole-circle proof.
Friedland’s 2026 Corollary 1.3 gives the measurable inequality
and §5 uses a related term-elimination induction that retains the
original measurable set through geometric means. Its scope includes
finite intervals and complex exponents. These sources establish
precedence for the existence conclusion and give useful comparisons
for the formal proof.
[Nazarov, Theorem I](https://www.mathnet.ru/eng/aa397) ·
[Bownik and Speegle, Theorem 2.1](https://arxiv.org/pdf/1206.1657#page=3) ·
[Friedland, Corollary 1.3](https://arxiv.org/pdf/2606.24823#page=3) ·
[Friedland, §5](https://arxiv.org/pdf/2606.24823#page=10) ·
[Written corollary](../proofs/referee-report-mask-poles.md#small-values-of-exponential-sums) ·
[Conditional Lean transfer](../../TDCSG/Continuation/TrigDistributionMean.lean#L192)

## Two written comparisons

**How small can the circle constant be?** With degree $D$ used as
the exponent in the power inequality, the written reduction from
sharp Remez gives best universal constant $4/\pi$. For a set of
circle fraction $\delta$ the Remez multiplier is
$T_D(\csc(\pi\delta/2))$, bounded above by
$\cot(\pi\delta/4)^D$. The Chebyshev extremals give the matching
limit by first letting $D$ grow and then $\delta$ shrink. Passing
from the supremum to the largest coefficient loses at most
$D+1$, which disappears upon taking $D$-th roots. Since there are
at most $D+1$ nonzero terms, any absolute term-count bound also
implies the degree bound with its constant, which must be at least
one. Thus $4/\pi$ is a lower bound for the term-count constant, and the formal upper
bound is $3e$. The written sharpness comparison leaves the optimal
term-count constant undetermined, particularly for spectra with
large gaps.
[Tikhonov and Yuditskii, Theorem 1.2](https://arxiv.org/pdf/1809.09726#page=3)

**How stable is convolution with two finite supports?** Walk, Jung
and Pfander bound $\|p*q\|_2/(\|p\|_2\|q\|_1)$ uniformly from below
by a positive function of the support sizes on a torsion-free
discrete abelian group. The written comparison uses at most $k$
nonzero coefficients in $p$ and at most $m$ in $q$. For these
finite supports a homomorphism to $\mathbb Z$ can separate the
input and sumset labels, preserving all three coefficient norms.
Applying Akhtari and Vaaler’s coefficient bound in terms of Mahler
measure, then exploiting its multiplicativity and the $\ell^2$
upper bound on it, gives the reciprocal of
$2^{m-1}\sqrt{\binom{2k-2}{k-1}}$. This bound works in particular
when both supports are comparable. For fixed $m\ge2$ and growing
$k$, the written sublevel argument gives the stronger order
$k^{-(m-1)}$. Indeed $|p|^2\le k\|p\|_2^2$ on the circle, so at
least half its integrated energy lies outside the exceptional
set where $|q|<\|q\|_1/[m(2Ak)^{m-1}]$, with $A=3e$.
The written example $q=(1-z)^{m-1}$ and
$p=(1+\cdots+z^{N-1})^m$ matches the power of $k$ for fixed $m$.
For $m=1$ the ratio is one. These are reductions in the
mixed-norm, finite-support problem. The progression theorem
controls a point of a summable input using a uniform residual.
The latter problem for unrestricted tap placements still has
a gap between the public upper and lower exponents.
[Walk, Jung and Pfander, Theorem 2](https://arxiv.org/pdf/1409.6874#page=9) ·
[Akhtari and Vaaler, Theorem 1.1](https://arxiv.org/pdf/1810.12413#page=2)

## Verification

The progression modules are from `59eb573`. The distribution
modules are from `0024b62`. All 37 public declarations in the
[library index](library-roots.txt), 30 for distribution and seven
for progression, passed fresh `#check` and `#print axioms` from
`import TDCSG` against the existing build of the continuation
worktree. Their axiom lists contain only `propext`,
`Classical.choice` and `Quot.sound`. The
[downstream script index](script-roots.txt) records controls
outside the public Lean library. The pre-pause independent
check by `wide_ref_analysis` tested the conclusions and has
no completed approval report in the record. The mixed-norm
and sharp degree comparisons above are written arguments and
are outside the 37 checked library declarations.
