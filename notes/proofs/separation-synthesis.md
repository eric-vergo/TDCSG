# Which disk records separate two explanations?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A principal character reading at a rational weight tells us which primes
can divide the number of signed turn residues at one affine map. It leaves
that count unbounded. At exceptional weights, even two experiments with
**the same degree and residue count** can agree repeatedly while giving opposite
answers about the need for rim contacts.

A geometric test has a different ambiguity. From one fivefold seed, a
forty-site barrier certifies the exact first price of every corner of two
prescribed Penrose patches after sufficient deflation. The same certificate
works for competing patterns. To see why, keep track of which words, scales
and starting points may vary.

## The level, the field and the residue count

Choose orders $m,n>1$ and set the reading level $N=\operatorname{lcm}(m,n)$.
This is a choice of calibration. For $0<x<1$ measure
$$
P_N(x)=\sum_{\substack{j\ge1\\ \gcd(j,N)=1}}x^j.
$$
Multiplication by $1-x^N$ gives the principal character polynomial studied by
[Chidambaram, Mináč, Nguyen and Tân](https://arxiv.org/abs/2307.14896).
At a rational $x$, equality of readings is equivalent to equality of the
sets of prime divisors, by [`principal_iff`](../../TDCSG/Continuation/SeparationSynthesisArithmetic.lean).

Use a signed word of unrestricted rotations about $-1,1$. Fix its
affine map on the whole plane. Among all words giving that map, count
the possible left turn totals modulo $m$. Each determines the right total
modulo $n$. [`ncard_residues`](../../TDCSG/CriticalRadius/SpellingReductionKernel.lean)
gives the exact count
$$
D(m,n)=\frac{\gcd(m,n)}{\Phi_N(1)}.
$$
Here $\Phi_N$ is the cyclotomic polynomial. For $N>1$ its value at one is
$p$ when $N$ is a power of a prime $p$ and one otherwise
([Bell, Theorem 9](https://jordanbell.info/LaTeX/mathematics/cyclotomic/)).
The count imposes no common radius of activity.

| Data held fixed | Exactly which counts $d$ occur? | Lean theorem |
|---|---|---|
| Level $N>1$ | All divisors of $N/\Phi_N(1)$ | `multiplicity_level_iff` |
| One principal reading $P_N(x)$ at a rational $x$ | All positive $d$ with every prime divisor dividing $N$ | `multiplicity_reading_iff` |
| That reading and the field degree $[\mathbb Q(\zeta_N):\mathbb Q]$ | The first row applies, since the level is recovered | `degree_eq_iff` |

For $N=p^j$ use orders $N,pd$. At other levels use $N,d$ for $d>1$.
For $d=1$ split off the entire power of one prime, leaving a coprime
second order above one. To keep only the reading, use level $N^{b+1}d$
for any $b\ge0$. A prime $p\mid N$ already gives a lower bound
$p^b(p-1)$ on the degree. Thus even at **fixed reading and count**, the
degree is unbounded (`exists_high_degree`). Conversely the ratio of degree
to level is $\prod_{p\mid N}(1-1/p)$, determined by the reading.
Knowing the level still leaves the order pair ambiguous. Orders $(25,5)$
and $(25,25)$ have the same degree 20 and counts one and five.

This multiplier has a [word cost interpretation](critical-spelling-reduction.md).
If a spelling of a nonzero translation visits $F$ affine frames, it reduces
to fewer than $FD$ signed blocks preserving both literal totals and every
originally active input. For an irrational mechanical slope and a feasible
family closed under reduction, a uniform frame bound on arbitrarily close
competitors yields an attained algebraic minimum. The count alone supplies
no such frame bound. At seven the count is already one for orders $(7,7)$.
The remaining test is to control the other embeddings of the intermediate
offsets along near-minimizers.

## Matching readings with opposite contact tests

The [golden test](../../TDCSG/Continuation/OpeningSynthesis.lean) asks for
two signed words with zero turn totals whose golden itinerary has an
attained minimum above a given bound, independent of phase. At the marked
phase exactly its first two steps need the rim. For every bound this
is possible exactly when $5\mid N$. The words may change with the bound.

[`conflict`](../../TDCSG/Continuation/SeparationSynthesis.lean) compares
$(5,5)$ with $(7,11)$. Their readings tie somewhere in $(0.90,0.95)$.
For $(15,7)$ and $(2,11)$ both counts are one. Their levels 105 and 22
give **exactly two** interior ties, one in $(0.88,0.89)$ and one in
$(0.97,0.98)$. See [`two_weight_orders`](../../scripts/continuation/SeparationSynthesis.lean)
and the [independent polynomial proof](referee-report-prime-readings.md).
In each comparison only the first experiment passes the golden test.

For any $k$ and $0\le a<1$, `golden_contrast` gives two equal-order
experiments with opposite tests and $k$ distinct common readings at
weights in $(a,1)$. More precisely, the two levels give equal values
at each of $k$ distinct algebraic irrational weights. Allowing unequal
orders, `contrast_iff` specifies **both counts**. The passing pair can
have count $d$, the failing pair count $e$, precisely when
$$
d>0,\qquad e>0,\qquad 5\nmid e.
$$
Necessity follows because the count divides the level. For sufficiency,
start from $35d$ and $77e$ and preserve divisibility tests through five
while [forcing successive sign changes](holonomy-exceptional-reading.md).
Both enlarged levels have multiple prime factors, so the fixed-level
theorem realizes the counts. The construction chooses the levels and
weights jointly. For any fixed inequivalent pair of levels $N,M$ the
number of ties is less than $N+M$.

There is a useful conditional extension. Suppose any two positive levels
can be multiplied by factors coprime to every positive index through
an arbitrary cutoff, so that the resulting levels satisfy a joint
condition $P$. Then `alternating_with`, `unbounded_with` and
`contrast_with` impose $P$ as well. The original strict comparisons at
finitely many samples persist because the change at weight $x$ after
cutoff $R$ is at most $x^{R+1}/(1-x)$ per row. The new roots stay in
the intervening intervals. They may move within those intervals.

**Matching field degrees.** The condition holds for every positive
rational ratio of cyclotomic degrees. Given $X,Y>0$ one can ensure
$X\varphi(N)=Y\varphi(M)$, with $\varphi$ Euler's totient. In particular
choose $X=Y$ and $d=e=1$. No finite bound on the number of exceptional
agreements follows from equality of these two invariants.
[Degree construction](holonomy-degree-balance.md) ·
[Lean theorem](../../TDCSG/Continuation/DegreeBalance.lean)

| Orders | Level | Degree | Residue count | Golden two contacts |
|---|---:|---:|---:|---|
| $(15,7)$ | 105 | 48 | 1 | Yes |
| $(8,13)$ | 104 | 48 | 1 | No |

For this pair $P_{105}-P_{104}$ is positive at $4/5$ and negative at
$17/20$. [Lean](../../TDCSG/Continuation/DegreeBalanceExample.lean)
gives an algebraic irrational tie inside that interval. This is a
different pair from the two-crossing example with levels 105 and 22.
The [coefficient test](referee-report-degree-balance.md) for 105
and 104 gives exactly one simple tie by a written application of
Descartes' rule of signs. Lean verifies the coefficient signs.
The equal degrees in the unbounded construction are free to grow.
If both degrees are at most $D$, the [numerical bound](../../scripts/reviews/DegreeBoundReview.lean)
is **fewer than $4D^2$ ties**, even for inequivalent nonprincipal
rows. Indeed $N\le 2\varphi(N)^2$ by Euler's product formula, so
$N+M\le 4D^2$. Each allowed level also divides $(2D)!$.

## One barrier for a whole crop

Both generators now turn their closed disks clockwise through $2\pi/5$
and paths allow inverses. Write $T(p)$ for the first radius with an
infinite closed orbit from $p$. The endpoint price is the infimum over
words of the largest distance to the turning centre just before a letter.
An unrelated endpoint has price $+\infty$.

Use [the fivefold pin and displacement](../../TDCSG/Walls/PinGermBasic.lean)
$y,v$, put $\zeta=\exp(2\pi i/5)$, and let
$$
|h|\le 1/1000,\quad p=y+h,\quad a=\zeta^4h,\quad t=T(p)=|v+h|.
$$
The fixed 103-letter [entrance](../../TDCSG/Walls/PinGermBarrier.lean)
takes $p$ to $a$ at $t$, with the seventh letter using the left rim.
Both endpoints move. At $h=0$ the anchor is zero.

Consider **every** target $|z|\le1/16$. A [barrier](walls-finite-cut.md)
is a finite set containing the source, missing the target and closed
under all turns strictly cheaper than its bound. The
[local theorems](../../TDCSG/Continuation/SeparationSynthesisPin.lean)
give three separate conclusions.

1. `pin_barrier` gives the same least barrier for all these targets at
   $t$. The strict orbit from $p$ has forty sites, all of norm at least
   $99/1000$. Every barrier contains it. None exists in reverse at $t$.
2. `pin_suprema` gives forward supremum $t$ and reverse supremum
   $T(z)<t$. Even the better of the two bounds remains $t$ for a target
   of infinite price.
3. `pin_access` gives a finite price exactly when $z$ is the image of
   $a$ by some unrestricted disk word. In that case the price is $t$
   and the closed orbit at $t$ attains it. The key input is
   [strict realization from the anchor](walls-golden-descent.md#exact-access-to-a-penrose-crop)
   for every such affine map.

For a fixed crop radius $L$ take either prescribed
[Penrose tiling](https://www.math.brown.edu/reschwar/M272/pentagrid.pdf)
in the [project's pentagrid coordinates](../../TDCSG/Walls/PentagridTiling.lean).
At every sufficiently late $k$, put each corner $q$ at
$$
a+c_kq,\qquad c_k=2(\zeta-\zeta^2)(\varphi-1)^k,\qquad
\varphi=(1+\sqrt5)/2.
$$
`uniform_penrose` covers all four corners even for tiles crossing the
crop boundary. Choose the cutoff **before** the perturbation. At each
scale choose one translation word per corner following the common
entrance, and one per directed side vector on the whole crop. All these
translations work at $12/5<t$ for every allowed $h$. The entrance uses
the respective threshold $t\ge2.489$.

`uniform_cyclotomic` gives the competing explanation. The same conclusions
hold for every bounded selection from $\mathbb Z[\zeta]$. In particular
the translation for a directed difference $d$ works at every starting
coordinate $q$ with $|q|,|q+d|\le L+4$, irrespective of adjacency.
The tile selection was supplied in advance. A sharper test would compare
the minimum internal costs and spin transports for genuine edges and
unused pairs with the same difference. Global exactness of finite
barriers also remains open. It is [equivalent](../../TDCSG/Walls/FiniteCutZero.lean)
to every infinite fivefold orbit approaching zero under arbitrarily
small radius increases.

## What else can a receiver recover?

The following comparisons use different records and different costs.
Each makes explicit what information is available to the receiver.

**Weights from shared indices.** On the two calibrated order-49
[group tables](physics-mixture-recovery.md), subtract the cyclic
reading from the product reading with common nonzero rational weights
and a common positive replica count. Write $s,E,p$ for the sum, sum of
squares and product of the three weights. Graphs with 16, 17 and 18
factors give $84p^5s$, $4116p^5E$ and $605052p^6$.
`MixtureRecovery.readings_iff` recovers the unordered weights.
The last two determine $|p|$ and its sign. At zero total the first
two alone leave only $p^5E$. Whether that scalar suffices over the
rationals remains open. Without the zero-total constraint, $(1,6,6)$
and $(2,2,9)$ already tie on the first and last gaps.

**Lost ticks.** For the [logistic clocks](smoothing-drift-two.md) of
orders three and six, compare both labelled sets of possible survivor
words at forty scheduled ticks. Phases and deleted positions vary
independently. With $|\delta|\le1/10$ all thirteen intact classes survive
through nineteen deletions. At twenty, $-1/10$ and $-88/975$ merge
(`DriftBands.merger_forty_iff`). The short clock admits $(0110)^{10}$
at both drifts. Its twenty mixed pairs supply every twenty-bit word.
The long-clock languages already agree. A single received pair can
be ambiguous [even after two losses](referee-report-barriers-clocks.md#which-deletion-experiments-agree).
A useful next test is to require a shared phase.

**Spin over a permutation.** On a [strict hinge](physics-hinge-frames.md)
with $s$ sites and one joint, each attainable permutation has $2^s$
full spin restrictions if either order is odd and $2^{s-1}$ otherwise
(`Register.card_registeredLifts`). At two joints, orders $(4,4)$
at radius two admit a ten-turn return fixing six sites with squared
phase $-1$ everywhere. A sign mask cannot account for it.

The [shared square](physics-lift-cost.md) uses orders $(4,2)$ at radius
two. Its 120 permutations each carry 32 lifts. For 24 permutations
the shortest positional length suffices for every lift via full-turn
edits of a single word (`LiftCost.single_word_iff` and `census`).
A sign change on just the two extra sites over the identity costs
twelve signed blocks or fourteen individual turns. At positive radius
the arithmetic reduction preserves endpoint and spin for every input
where all turns were active. It can remove intermediate tests and
thereby admit new inputs. This register experiment also tracks sites
that can sit out a turn. Test the single-word
criterion on larger registers with several inactive sites.

**Exact recovery and approximation.** Take an [aligned reflected
packing](physics-orbit-attainment.md) with an injective receiver map
on the first route and two nonzero normalized route amplitudes.
With $m$ off-diagonal pairs of erased bits and $s_0,s_1$ diagonal
orbit counts, the maximum exact dimension is
$\max\{s_0,s_1,m+\min(s_0,s_1)\}$. Pure route flags with nonzero overlap
preserve it (`PairedLoss.flagAttainable_iff_le_orbitBound`).
On 27 rows, $(8,5,1)$ gives nine and fixing one diagonal pair gives
ten. On the original reflected table, giving the receiver the two
[basis markers](../../scripts/reviews/OrbitFlagsReview.lean) also gives ten.
The decoder undoes the swap only when it sees the second marker.
Extending this result to any orthonormal pair uses a written change
of coordinates.

For a [qutrit in three qubits](physics-qutrit-perfect.md) use one
isometry and two known erasure cuts. Making either cut perfectly
decoupled forces the other error to be at least $(1+\sqrt5)/3$,
attained by columns $001,100,000$ with zero-bit targets
(`JointTail.qutrit_perfect_isLeast`). This is the unhalved trace norm
for the maximally entangled reference input with arbitrary density
targets. The route calculation requires exact recovery on every
logical matrix unit. The optimal qutrit sum with two positive errors
remains open.

For the reflected 27 rows, let $h$ be the absolute overlap and
$p_*$ the smaller route probability. At dimension ten with an
isometric encoder, the [written estimate](referee-report-cost-flags.md#error-at-dimension-ten)
for the best entanglement infidelity on the maximally mixed input is
$$
p_*h^2/64000 \le \inf\delta \le p_*h^2.
$$
The upper bound guesses the route before decoding. The lower bound
uses the two signed rank obstructions and allows joint decoding.
It remains to find the optimal coefficient.

## Independent checks

The [integrated review](referee-report-separation-synthesis.md) gives
replay instructions for the [library declarations](separation-synthesis-roots.txt)
and [script theorems](separation-synthesis-scripts.txt). The
[illustrated comparisons](separation-plates.md) separate the fivefold
orbit exit from the two exceptional crossings.

| Question | Independent checks |
| --- | --- |
| Which motions survive reduction? | [Totals, spin and descent](referee-report-compression-descent.md) |
| Which finite records suffice? | [Barriers and deletion clocks](referee-report-barriers-clocks.md) |
| Can spin transport be inferred from positions? | [Hinges, squares and word lengths](referee-report-frames-cost.md) |
| Which gaps and flags recover information? | [Order-49 weights and the reflected channel](referee-report-cost-flags.md) |
| How expensive is one perfect cut? | [Qutrit optimum and split family](referee-report-perfect.md) |
| How many readings can tie? | [Two crossings](referee-report-prime-readings.md) and [degree restrictions](referee-report-degree-balance.md) |

## Replay

The [public checks](../../scripts/continuation/SeparationSynthesis.lean) include
level 25 with both counts, a forbidden prime at the level-five reading,
three simultaneous ties at count seven, the forty-site budget and
both 3,840-action totals. The audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Continuation TDCSG.Physics.HingeFrames TDCSG.Physics.LiftCost \
  TDCSG.Physics.MixtureRecovery TDCSG.Physics.OrbitAttainment TDCSG.Physics.QutritPerfect \
  TDCSG.Physics.SingleSwapExamples TDCSG.Smoothing.DriftTwoSharp
lake env lean scripts/continuation/SeparationSynthesis.lean
lake env lean scripts/reviews/PrimeReadingsReview.lean
lake env lean scripts/continuation/DegreeBalance.lean
lake env lean scripts/reviews/DegreeBoundReview.lean
lake env lean scripts/reviews/OrbitFlagsReview.lean
~~~
