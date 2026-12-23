# What can a restricted set of readings recover?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The twelve recoverable two-site losses of a six-qubit code include every
adjacent pair. The other three pairs defeat any decoder even though the
lost density matrices of the two basis inputs agree. To see the failure
one must check a cross term. A different kind of incomplete observation
arises in arithmetic sampling. There the missing data can sometimes be
recovered from rationality. In disk geometry, even complete knowledge
of the ranks on two cuts can hide which summand carries each rank.

The three results below have separate hypotheses. The code uses supplied
marks. The crossing example uses actual disk orbits. The arithmetic
theorem applies independently of either construction.

## How many patterns does a quantum memory require?

Let $V$ have orthonormal columns, indexed by at least two logical
letters. Its physical basis consists of words on a finite set $S$ with
a finite alphabet $A$. Let $F$ include every word with nonzero amplitude
in any column. Take no other physical registers. The distance $d$ is
the smallest size of a set $U$ for which some operator supported on
$U$ has nonscalar compression by $V$.
[Definition and local matrix units](../../TDCSG/Tiling/Distance.lean)

**Theorem.** There is a set of at least $d$ sites on which the projection
of $F$ contains a *pseudocube*. This is a nonempty finite family in which
every word can be changed at any one specified site while keeping all
other sites fixed. The new symbol may depend on the word. Consequently
$$
d\leq \operatorname{DSdim}(F),\qquad
d\leq\operatorname{VCdim}(F)\quad\text{when }A=\{0,1\}.
$$
The first dimension is the maximum size of a set admitting such a
pseudocube. In the binary case one can set the bits successively to
obtain every pattern. See [the definition in multiclass learning](https://arxiv.org/pdf/2203.01550#page=5)
and the related [support and polynomial degree inequality](https://arxiv.org/abs/2510.13705).

*Proof.* A specified pattern on $U$ defines a diagonal projector.
Some complete word gives a nonzero compressed projector of rank one.
It cannot be scalar. Choose a smallest $U$ with a nonscalar compressed
pattern projector. Its size is at least $d$. Sum the projectors over
all choices of the symbol at any one site in $U$. The result specifies
one fewer site, so its compression is scalar. If one term is nonscalar
there must be a second nonscalar term in the sum. Every such term meets
the support. The nonscalar patterns therefore form the required
pseudocube. This argument also explains why minimizing over diagonal
tests alone can overestimate $d$.
[Lean proof](../../TDCSG/Tiling/Shatter.lean) · `IsCode.exists_pseudocube`,
`IsCode.distance_le_dsDim` and `IsCode.distance_le_vcDim`

**Operational meaning.** Assume finitely many logical letters and give
the receiver the set of lost sites. A decoding
isometry acts on the full surviving space with a possible failure output
and a logical output tensored with a finite environment. On encoded
states require zero failure and exact recovery of every logical matrix
unit after discarding the environment. The loss is correctable precisely
when all local operators compress to scalars. Indeed, for each erased
pattern, take the branch of each logical column on the survivors.
Scalar compression says their Gram matrix has identical diagonal blocks
and zero off-diagonal blocks in the logical indices. The same Gram
matrix results from attaching each logical basis vector to the branches
of one reference column. The [Gram isometry theorem](../../TDCSG/Physics/SiteDecoderGram.lean)
gives a decoder. Conversely, exact matrix units force a common
environment state for all logical inputs. Taking inner products gives
the scalar test. [`IsCode.recoverable_iff`](../../TDCSG/Tiling/DistanceRecovery.lean)
proves both directions. Compare [Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13).

## Six sites, one encoder

On a six-cycle label each singleton tile with a bit. For logical bit $i$
use the state
$$
\frac12 \sum_{a,b\in\{0,1\}} |u,a,b,u,a,b\rangle ,
\qquad u=i\oplus a\oplus b .
$$
The eight rows have the same six geometric supports. Only the labels
change. [`Parity.isCode` and `Parity.vcDim`](../../TDCSG/Tiling/Parity.lean)
give orthonormality and VC dimension three. The three independent
positions realize all patterns, and every four positions contain a
repetition.

| Lost addresses | Number | Exact recovery |
|---|---:|---|
| None or one | 7 | Yes |
| Adjacent pair | 6 | Yes |
| Pair at graph distance two | 6 | Yes |
| Opposite pair | 3 | No |
| At least three | 42 | No |

A pair of nonopposite losses leaves a copy of all three bits.
The lost pair is uniform for either basis input, so the
[patch decoder](tiling-foundation.md) applies. For opposite sites the
two erased basis states still agree, but the local matrix unit between
the lost patterns $00$ and $11$ has logical cross entry $1/2$.
The exact distance is two. The smallest failing connected loss has
three sites. The [full classification](../../scripts/tiling/TilingDistance.lean)
covers all 64 subsets. If a loss contains a copy of each of the three
bits, the all-zero observation has probabilities $1/4$ and $0$.
If it contains both copies of some bit, a logical cross term persists.
[`lost_equal`, `lost_cross` and `distance_eq`](../../TDCSG/Tiling/ParityDistance.lean)

**Preparation, written construction.** Start the first site in the input
qubit and the other five in zero. Apply Hadamard gates on the second
and third sites, then two controlled bit flips from them to the first.
Three controlled bit flips from the first triple to the second produce
the displayed state. This counts gates with arbitrary connectivity.
The six-cycle, the allowed marks and their amplitudes are supplied.
The example tests the shape of a loss at fixed resources. It gives
no separation between crystallographic and non-crystallographic orders.

## Two crossing cuts on actual orbits

Let $n\ge2$, $r>0$, and use equal orders and the common radius. Put
$\theta=\pi\lfloor n/2\rfloor/n-\pi/4$. About the left centre, place
one pair at radial distance $a\in(0,r)$ and angles
$\theta,-(\theta+\pi/2)$. Place another at distance $b\in(0,r)$ and
angles $-\theta,\theta+\pi/2$. Each pair is related by powers of the
left generator. One can choose $b$ in any open subinterval of $(0,r)$
so that the two rows lie in distinct orbits, for both strict and closed
dynamics. The forbidden radii form a countable set. When
$r+\max(a,b)<2$, distinct positive radii below $r$ suffice.
[`exists_realization` and `realization_of_clearance`](../../TDCSG/Tensor/OrbitCrossing.lean)

Assign a shared binary index to each orbit class. The vertical and
horizontal lines through the left centre give the two cuts of the
[four-site identity](tensor-laminar.md#why-crossing-cuts-fail-in-lean).
The target has rank four on both. In its exact two-term decomposition,
each term has rank one on its own cut. The best single term therefore
retains a minimum fraction $1/4$ of the target ranks on these two cuts.
The library scales that fraction by the number of summands, giving
the sharp parameter $1/2$ in `Realization.recovery_iff`.

At the fivefold necklace radius the two distinct closed-disk orbits
are both dense in the disk union. They still supply separate indices.
Collinear sites cannot realize the crossing pattern. For parallel
cuts, fix the angle and allow arbitrary offsets. With
relative Frobenius error at most $\varepsilon$, one summand works for
all offsets with the scaled factor $1-\varepsilon^2$. [All three controls](../../TDCSG/Tensor/OrbitCrossingControl.lean)
concern specified cuts on one copy. The asymptotic problem with a
subexponential number of terms remains separate.

## When two incomplete progressions suffice

Let $p(X)=\sum_{n>0}p_n X^n$ have rational coefficients and degree
at most $D$. In base $b\ge2$ the relevant readings are the residues of
$$
\frac{\sum_n p_n n^{-s}}{1-b^{-s}}
\quad\text{at}\quad s_k=2\pi i k/\log b.
$$
Multiplication by $\log b$ gives the numerator evaluated at the
specified mode, including zero at a removable singularity. The head
total is $c_n=\sum_{j\ge0}p_{nb^j}$ for $b\nmid n$, $n>0$.
This is the information accessible even with all modes.
[Single-progression comparison](correlation-synthesis.md)

Write $b=a^h$, $a\ge2$, $h\ge1$, with $a$ no perfect power.
The [general theorem](../../TDCSG/Continuation/MahlerUnion.lean) also
allows any such decomposition for which every reduced stride
$t=d/\gcd(h,d)$ satisfies `Good a t`. For each prime divisor $q$ of $t$,
there must be no natural number $c$ with $a=c^q$.
Choose a finite set of rows $(k,d)$ with nonnegative offset $k$ and
positive stride $d$. Form the set of **distinct** orders
$$
\mathcal O=\bigcup_{(k,d)}
\left\{\frac{h}{\gcd(h,k+di)}:0\le i<W_d\right\},
\quad W_d=\frac{h}{\gcd(h,d)},\qquad
C=\sum_{q\in\mathcal O}\varphi(q).
$$

**Theorem.** For every polynomial in the stated class the samples
determine all head totals precisely in the following regime
$$
 C\ge h\quad\text{or}\quad D<a^C .
$$
Use the first $W_d(D-\lfloor D/a\rfloor)$ samples of each row.
If $C<h$, a rational polynomial of degree exactly $a^C$ has a
nonzero head total and vanishes in the readings along all the rows,
even when each row extends in both directions. The degree cutoff is
sharp. Minimal sampling budgets and stability under noise remain open.

*Proof.* For $a\nmid m$ group the head totals into
$P_m(X)=\sum_{i<h}c_{ma^i}X^i$. The $W_d$ subprogressions with fixed
phase separate the groups by interpolation. Their number of candidate
groups is $D-\lfloor D/a\rfloor$. Each phase of order $q$ forces its
entire rational cyclotomic factor $\Phi_q$. Thus all readings vanish
exactly when every $P_m$ is divisible by
$Q=\prod_{q\in\mathcal O}\Phi_q$. Its degree is $C$. If $C\ge h$ or
$D<a^C$, every such $P_m$ must be zero. Apply this to differences to
obtain recovery. Otherwise, when $Q=\sum_j Q_jX^j$, the polynomial
$\sum_j Q_jX^{a^j}$ supplies the obstruction.
[Interpolation](../../TDCSG/Continuation/MahlerUnionClass.lean) ·
[`menuTests_iff_dvd`](../../TDCSG/Continuation/MahlerUnionOrders.lean) ·
[`coverage_iff`, `chainCoeff_eq_of_menu` and `blind_menu`](../../TDCSG/Continuation/MahlerUnion.lean)

At base 16 take the even indices and those congruent to one modulo
four. The orders are $1,2,4$, so $C=4$. At degree 16 the test uses
16 even modes and eight of the other kind. Either row alone first fails
at degree four. Over complex coefficients, the phases sampled omit a
fourth root. With $\zeta=2^{-s_1}$, the polynomial
$(X^2-1)(X-\zeta)$ in the phase variable vanishes on all sampled phases.
Its coefficients give a nonzero complex relation on the readings of
$X,X^2,X^4,X^8$. [Rational and complex controls](../../scripts/continuation/MahlerUnion.lean)

For algebraic $0<x<1$, `isAlgebraic_sum_iff_menu` detects rational
relations modulo the algebraic numbers among
$\sum_{j\ge0}p(x^{b^j})$ using the same finite samples.
Compare the [collision analysis in VEXPA](https://arxiv.org/pdf/1709.04281#page=14)
and the [rational decomposition of cyclic data](https://arxiv.org/pdf/1301.1248#page=5).
The coefficient field matters even for exact, noiseless readings.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/tiling/TilingDistance.lean
lake env lean --run scripts/tensor/OrbitCrossing.lean
lake env lean scripts/continuation/MahlerUnion.lean
lake env lean scripts/reviews/SupportMenuReview.lean
```

The two finite orbits in the executable illustrate signed projection
margins. The all-radius proof uses exact angles and a countability
argument. The [independent checks](referee-report-support-menu.md)
test the hypotheses through the public library.
