# Fivefold recovery with a hidden loss disk

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

In both finite fivefold crops the ordered survivors identify the loss disk
and source row jointly. A reversible lookup recovers the classical flag
without a separate address register. The largest exact logical dimension is
three for either hidden or flagged loss. A coherent location control has
dimension three with lexicographically ordered erased ports and dimension
six when the erased ports are aligned by reflection. Announcing the
registered phase string as a classical measurement reduces all four
dimensions to one.

![Fivefold crop and comparison of the recovery channels](../figures/physics/19-hidden-location.svg)

## Two deletions in the same port order

Use the radius-three crop and radius-five hardware of the
[fivefold memory experiment](physics-collective-memory.md#a-fivefold-photograph-and-known-spatial-loss).
In the chart $q=x/(1-\zeta)$ the erased disks have centres
$\pm (1+\varphi)\zeta^2$ and radius $\tau=\varphi-1$, with
$\zeta=e^{2\pi i/5}$ and $\varphi=(1+\sqrt5)/2$. A source row $x$
has a bit on offset $v$ when $x+v$ is occupied. The hardware alphabet
is the union of occupied offsets over the crop. Sort it once by the
coefficients in $1,\zeta,\zeta^2,\zeta^3$. Route $s$ deletes the
bits in its disk and packs the survivors in order, giving $R_s(x)$.
It writes the deleted bits to erased ports in the same order, giving
$E_s(x)$. Each disk contains 17 offsets.

For equiprobable routes the controlled router acts by
$$
  |x\rangle\longmapsto
  \frac{1}{\sqrt2}\sum_{s\in\{+,-\}}
    |s\rangle |R_s(x)\rangle |E_s(x)\rangle .
$$
Discard the erased ports in all cases. A coherent receiver keeps the
first register, a flagged receiver receives it after dephasing,
and a hidden receiver has only the packed survivors. Aligning the
erased ports by reflection reverses the negative route's lost word.
The two lost offset lists are negatives of each other in reverse order.
The choice of erased port order can affect interference only when the
route remains coherent.

For each fixed route $R_s$ is injective. The coherent output entry at
$(s,R_s(x)),(t,R_t(y))$ is $\rho_{xy}/2$ when $E_s(x)=E_t(y)$
and zero otherwise. In this experiment $(s,x)\mapsto R_s(x)$ is
also jointly injective. The hidden entry at $R_s(x),R_t(y)$ is
$\rho_{xy}/2$ when $s=t$ and $E_s(x)=E_t(y)$, and zero otherwise.
The isometric relabelling $|R_s(x)\rangle\mapsto |s,x\rangle$ gives
the flagged output and can be inverted on its support. The packed and
flagged channels consequently have the same decoder optima for every
code in these crops. Lean proves the controlled matrix entries and
partial trace. [Channel identities](../../TDCSG/Physics/HiddenLocation.lean)

## Optimal exact dimensions

For each route the three rows
$$
 T=\{(1,0,-2,0),\ (1,2,0,0),\ (1,2,2,2)\}
$$
have identical erased words. The decoder relabels to the row basis
and traces out the route. This recovers every matrix entry and
attains dimension three, also with a classical flag or a coherent
route. With reflection alignment, the six rows in $T\cup(-T)$
each have the same unordered pair of two distinct erased words.
Keeping the route and grouping by erased word gives equal pooled
histograms for all six rows. This preserves every matrix entry.
[Grouped decoder](physics-zoom-decoder.md#grouped-decoding)

For the converse, let $w_e(x)$ be the mass of the erased effect on
row $x$. The flagged effects are indexed by $(s,e)$ and have weights
$[E_s(x)=e]/2$. The coherent effects have weights
$\sum_s[E_s(x)=e]/2$ because $(s,R_s(x))$ are orthogonal. Thus for
both models $K_e^*K_e$ is diagonal in the source basis. Exact
recovery of a $K$-dimensional code with encoder matrix $A$ requires
scalar compressions $A^*\operatorname{diag}(w_e)A=c_e I$ by the
Knill–Laflamme criterion. For a mixed encoder take any nonzero
encoder branch $A_a$ and the corresponding diagonal products in the
Kraus family of the composed channel. The same condition holds for
that branch. [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034)

If an effect has fewer than $K$ supported rows, rank forces $c_e=0$.
Every row with positive weight then vanishes in $A$ because the
diagonal compression is a sum of nonnegative squares. If small
effects cover the source this forces $A=0$. Lean proves the rank
and support claims. A row producing the same erased word twice still
consumes one rank. The script bounds support size by the number of
occurrences. It checks a covering effect of size at most three for
each row with flagged or lexicographic pooled outcomes, and at most
six with reflection alignment. The converse applies to arbitrary
encoders and gives the listed exact dimensions.
[Rank and support proof](../../TDCSG/Physics/HiddenLocationBounds.lean)

## Optimality over erased-port alignments

Allow an arbitrary relative unitary $U$ on the erased ports of the
negative route, with the positive route's ports held fixed. On the
logical input let $D_s(e)$ be the traceless part of the compressed
diagonal effect for route $s$ and lost word $e$, including the
route probability. Set $D_s=\operatorname{diag}_e D_s(e)$ as a
block matrix with logical entries. Orthogonality of the retained
route–row labels makes the erased output a mixture of the two
route contributions on each input matrix unit. Exact
Knill–Laflamme for its whole matrix is the block identity
$$
 D_+ + (U\otimes I)D_-(U^*\otimes I)=0 .
$$
Multiplying on the right by $U\otimes I$ shows that
$D_+(e)+D_-(f)=0$ whenever the entry $U_{ef}$ is nonzero. A
nonzero determinant gives a perfect matching of nonzero entries
by the determinant expansion. The associated permutation then
satisfies the same zero-deviation equations on this code. The
argument also applies to the compressed effects between each pair
of encoder Kraus branches, using the same matching. A dense
alignment forces all deviations on either route to be constant
in the erased label, hence zero since their sum on each route has
scalar compression in the exact code. For an isometric encoder
that last fact follows from $A^*A=I$.

The two-step support test rules out dimension seven for every
permutation of the erased ports' computational basis. Before any
matching, every marginal erased-word fiber on either route has
size at most four. A row in a fiber of size at most two must
therefore vanish in a code of dimension at least seven, because
a matched fiber can contribute at most four more rows. Exactly
12 rows survive this first test in either crop, and their fibers
on both routes now have size at most three. Each combined support
thus has at most six remaining rows and forces these rows to
vanish as well. The matching reduction proves dimension at most
six for every relative erased-port unitary. Reflection attains
six with a simple reversal of the negative route's bits.

## A strict coherent advantage at fixed encoding

For a prescribed preparation with disjoint row supports for its logical
letters, write $P_{i,s}(e)$ for the normalized histogram of erased words
for letter $i$ on route $s$. Hidden and flagged recovery attain the
logical Schur multiplier with entries
$$
 H_{ij}^{\mathrm{flag}}
 =\tfrac12\sum_{s,e}\sqrt{P_{i,s}(e)P_{j,s}(e)}.
$$
With the route coherent, the same theorem uses
$P_i(e)=\tfrac12\sum_s P_{i,s}(e)$ and gives
$H_{ij}^{\mathrm{coh}}=\sum_e\sqrt{P_i(e)P_j(e)}$.
In each case the decoder attains half diamond error
$1-\min_p p^tHp$ over probability vectors $p$. This is the optimum
over decoders for the prescribed preparation. The support cover above
addresses the different optimization over exact encoders.

For the two basis rows $(2,2,2,2)$ and $(2,0,0,0)$, both same-route
comparisons differ while precisely one cross-route comparison agrees
with the lexicographic lost ports. The optimal flagged multiplier
between the letters is zero. The optimal coherent multiplier is
$1/2$, the overlap of the two square-root histograms. The half
diamond optima are $1/2$ and $1/4$ in both crops by the reference
fidelity bound and the attained qubit Schur multiplier. After
reflection alignment this pair has no matches. The six-row code
uses different erased words.
[Optimal half diamond error](physics-zoom-decoder.md#half-diamond-error)

## Registered phase and measured leakage

At each occupied surviving port append the phase-one marker of the
[registered observer](walls-golden-registration.md#the-fixed-observer)
in the class $q=-1+2y$, with fixed registration at $-1$ and negative
real tie convention. An unoccupied port has marker zero. The test
uses marker residues $0,4$ in this class and the exact golden-integer
cuts of the [registration experiment](../../scripts/walls/GoldenRegistration.lean).
A physical realization through coherent control on these crops would
require a separate construction.

With a coherent copy held only by the receiver, the records
$(R_s(x),M_s(x))$ are a reversible relabelling of the occupied port
states. All optimum errors and exact dimensions agree with the
unmarked channels. If the phase string is announced classically,
the environment has a copy of $M_s(x)$ and its outcome becomes
$(E_s(x),M_s(x))$. In both crops the replay checks that all 90 or 94
such pairs are distinct for both erased-port orders. In fact the
phase string alone identifies the input row across routes. Its four
cross-route coincidences are all same-row coincidences. Consequently
every announced Kraus branch has rank at most one for any relative
unitary on the erased ports. The channel is entanglement breaking
even with coherent location access.

Let an independent switch announce the phase string with probability
$p$ and otherwise keep it unmeasured. The optimal half diamond error
is $p(1-1/K)$ for $K\le3$. The Bell input gives the lower bound
because the separable marked branch has overlap at most $1/K$
with the ideal Bell state. On a $K$-row subset of $T$, apply the
same row decoder to both branches. The unmeasured branch gives the
identity and the announced branch gives complete dephasing.
Complete dephasing is the average of the $K$ powers of a diagonal
unitary with $K$ distinct roots of unity, with the identity among
those powers. This gives half diamond distance at most $1-1/K$
from the identity, with equality on the Bell input. The
reflection-aligned coherent channel attains the same formula for
$K\le6$ using $T\cup(-T)$ when the decoder can condition on
whether the phase string was announced.
[Environment recovery formulation](https://arxiv.org/abs/0907.5391)

## Held-out closure and the weighted cut

| Source crop | Hardware offsets | Erased per route | Distinct packed outputs | Distinct common addressed words |
| --- | ---: | ---: | ---: | ---: |
| Two vertices deleted | 873 | 17 | 90 | 45 |
| Closed | 887 | 17 | 94 | 47 |

The literal 45-row table has zero matches on the closed crop, even
when the old hardware alphabet is fixed. For a transfer test, freeze
those 873 offsets and the old table. Predict the closed observation
for each training row by adding only the known contacts
$\pm2\zeta^2$ at their translated offsets before repacking.
The resulting dictionary has 180 distinct words across routes and
window versions. On the held-out crop it gives 90 correct results
and four unknowns, namely the two restored centres at each route.
There are zero wrong matches. The same counts hold with coherent
markers. In both window versions the common triple has a constant
erased word on each route. A single isometry taking a dictionary
entry to its row with a route and window tag therefore recovers the
qutrit without measuring the row. The forecast uses the known
contact positions. Decoding uses only the packed word on the old
hardware, which gives no entry for the two unseen centre labels.

The disjoint site lists for loss $+$, loss $-$ and the common
remainder give the two factorizations in the
[weighted two-cut bound](physics-weighted-orbit.md). For the
normalized Bell code state, exact correction at each cut gives a
marginal of its lost register and the logical reference of the form
$\operatorname{diag}(s)\otimes I/K$. Reweighting by the inverse
square root on the positive support gives the required squared
flattening norm at most $1/K$, with the analogous weights $t$ at
the second cut. With a unit preimage count $h=1$ and $p=1$, the
bound gives $K\le45$ or $K\le47$, the dimension of the common
occupied register. The occupied words provide one basis preimage
for each pair of a lost pattern and a common word. Pooling reflected
outcomes across two routes gives no common-image preimage family
for one flattening. On $T$ the unit-preimage bound is attained
with a three-dimensional common register. The support cover
makes the global converse sharp. A variable-orbit improvement on
this source would require a new action or an independently proved
common-image family.

## Replay and scope

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.HiddenLocation TDCSG.Physics.HiddenLocationBounds TDCSG.Physics.HiddenLocationCrop
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/HiddenLocation.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/HiddenLocationPlate.lean --check
```

Omitting `--check` regenerates the SVG. The geometric tables and
held-out comparisons are executable exact arithmetic experiments.
The approach uses the existing crop enumerator, including the
candidate parity classes and golden-integer decagon and disk tests.
An independent implementation in integer coordinates reproduced
the route comparisons, support covers and held-out totals. The
plate renders the positions approximately. Lean proves the finite
channel entries and the diagonal support bound. The isometric
extension, optimal diamond error and intermittent leakage statements
use the written proofs.

The results concern the specified ordering, two locations and
limiting crop convention. They preserve the logical row code while
the route is supplied independently. A route used as an input to be
recovered would impose additional coherence conditions. The next
test is to freeze the port convention and dictionary on an actual
finite-depth photograph, then distinguish missing hardware sites
from new wrong matches at held-out depths. Whole-tiling codes use
superpositions over tiling orbits, while quantum deletion codes
cover channels whose surviving positions are unknown.
[Li and Boyle](https://arxiv.org/abs/2311.13040) ·
[Hagiwara](https://globals.ieice.org/en_transactions/fundamentals/10.1587/transfun.E108.A.2024TAI0001/_f)
