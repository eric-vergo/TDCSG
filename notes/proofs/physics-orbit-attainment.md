# Which route flags increase the exact dimension?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

On the [27-row reflected table](physics-single-swap.md), a receiver who
gets a pure state identifying the route imperfectly can transmit nine
logical dimensions exactly. This holds at every nonzero overlap of the
two states, however small. Orthogonal route states permit ten. The
nonorthogonal result, the hidden-route formula and the 27-row endpoint
for two basis states are Lean theorems. The general orthogonal endpoint
has a written proof below.

## Hidden route

Take a finite nonempty input set. On route $r$ the environment receives
a bit $L_r(x)$ and the receiver gets $K_r(x)$. The route is sampled
independently with normalized complex amplitudes, both nonzero. Assume
$K_0$ is injective and an involution $R$ satisfies
$L_1(Rx)=L_0(x)$ and $K_1(Rx)=K_0(x)$.

Count the rows with $(L_0,L_1)=(0,1)$ as $m$. Reflection pairs them
with the $10$ rows. Let $s_b$ count the orbits in cell $bb$, each fixed
point or exchanged pair counting once. The largest exactly transmitted
dimension in one use is

$$
B=\max\{s_0,s_1,m+\min(s_0,s_1)\}.
$$

[PairedLoss.isGreatest_orbitBound](../../TDCSG/Physics/OrbitAttainment.lean)
gives the maximum. `attainable_iff_le_orbitBound` covers every positive
dimension. The encoder is an isometry. The decoder is complete on the
whole receiver space. `CrossCell.Exact` tests every logical matrix unit.

* [One diagonal](../../TDCSG/Physics/OrbitAttainmentDiagonal.lean).
  Use the normalized positive sum on each selected orbit. Both routes
  have the same image there. Only the chosen cell needs injective packing.
* [Both labels](../../TDCSG/Physics/OrbitAttainmentMixed.lean).
  Use one column per off-diagonal pair and match diagonal orbits between
  the two cells. Each label gets half the column mass, divided uniformly
  among its rows. A matched singleton and pair thus use masses
  $1/2,1/4,1/4$. `exact_of_rational_mass_rows` supplies the decoder.
* [Converse](../../TDCSG/Physics/OrbitAttainmentBasic.lean).
  Choosing a representative from each orbit gives both signed rank
  bounds of [the single-swap theorem](../../TDCSG/Physics/SingleSwap.lean).
  For either $b$, dimension above $m+s_b$ forces all encoder branches
  onto the opposite diagonal, where the bound is $s_{1-b}$.
  `card_le_orbitBound` only needs injectivity of $(L_0,K_0)$ and
  allows arbitrary finite families of encoder and decoder branches.

The [replay](../../scripts/physics/OrbitAttainment.lean) recovers all three maxima.

| Packing on 27 rows | $m$ | $s_0$ | $s_1$ | $B$ |
|---|---:|---:|---:|---:|
| Both diagonals reflected | 8 | 5 | 1 | 9 |
| Only the last pair fixed | 8 | 5 | 2 | 10 |
| All diagonal rows fixed | 8 | 9 | 2 | 10 |

The tests include two empty diagonals, both orientations of an asymmetric
table where the larger diagonal wins, and a missing route. With only the
identity route present, two rows can transmit two dimensions even if an
unused swap gives orbit count one. `orbitBound_eq_zero_iff` characterizes
empty input. `attainable_zero_iff` says that a complete decoder into
dimension zero exists exactly when the receiver alphabet is empty.

### Why joint injectivity is insufficient for attainment

[Split.sharp](../../TDCSG/Physics/OrbitAttainmentSplit.lean) uses two bits.
Each route loses one and keeps the other. Reflection interchanges the
bits. Both joint records are injective. All three counts are one, giving
$B=2$, yet the maximum is one. In dimension two a nonzero scalar
composite makes its decoder branch invertible. Multiplying every encoder
slice by that decoder on the right then gives scalar identities. The
entry shared between the two slicings forces each diagonal scalar to
equal an off-diagonal zero. `Split.impossible` rules out dimension two
even without decoder completeness.

## Pure route flags

Attach a normalized vector $v_r$ to the receiver output on route $r$.
Allow arbitrary joint decoding of the vector and packed word.
[FlagExact.scalar](../../TDCSG/Physics/OrbitAttainmentFlags.lean) gives
the scalar compression test for the unflagged branches whenever
$\langle v_r,v_s\rangle\ne0$. Completeness makes the flagged cross Gram
scalar, and attaching the vectors multiplies the unflagged cross Gram
by precisely that inner product. For each erased label separately, the
[four resulting Grams](../../TDCSG/Physics/OrbitAttainmentGram.lean)
suffice for the signed rank argument. Discarding the flag retains every
hidden-route code. Together these give
`flagAttainable_iff_le_orbitBound`. The replay tests a complex overlap
$3i/5$ and a two-row example with maximum one that transmits both
dimensions using orthogonal basis flags.

### Orthogonal endpoint, written proof

For orthogonal flags replace $s_b$ by the number $d_b$ of **rows** in
cell $bb$. Indeed, choose $b$ with smaller $d_b$. Above $m+d_b$, each
erased branch for label $b$ has insufficient rank, so every surviving
encoder row lies on the opposite diagonal. Its $d_{1-b}$ rows bound the
dimension. For attainment, identify the route using the orthogonal flag.
On route one permute the receiver words $K_0(x)$ to $K_0(R'Rx)$,
where $R'$ fixes all diagonal rows and agrees with $R$ off the diagonal.
Leave unused receiver words unchanged. This changes the packing to
$K_0(R'x)$ without changing the lost bit. The hidden-route construction
for $R'$ attains the bound. On the 27 rows $d_0=9$ and $d_1=2$.
For two basis states, [`OrbitFlagsReview.orthogonal`](../../scripts/reviews/OrbitFlagsReview.lean)
proves the 27-row maximum ten. The receiver undoes the transposition
conditional on the route. The upper bound `basis_bound` even allows
several encoder branches. Passing between an arbitrary orthonormal
pair and the basis uses an isometry on their span, extended to a
channel on unused inputs. That change of coordinates and the controlled
permutation for arbitrary reflected tables remain to formalize.

The scalar test is related to [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034)
and [higher-rank compressions](https://arxiv.org/abs/quant-ph/0511101).
For asymptotic capacities with flags see
[Fanizza, Kianvash and Giovannetti](https://arxiv.org/abs/1911.01977)
and [Kianvash, Fanizza and Giovannetti](https://arxiv.org/abs/2008.02461).
The present one-use proof derives the required identities directly.
For the reflected table at dimension ten a [written bound](referee-report-cost-flags.md#error-at-dimension-ten)
gives the quadratic rate. With isometric encoding, let $h$ be the
absolute inner product of the two flags and $p_*$ the smaller route
probability. The infimum of entanglement infidelity on the maximally
mixed input lies between $p_*h^2/64000$ and $p_*h^2$. The sharp
coefficient remains open. Extending the rate to the full crop uses
[pruning](physics-single-swap.md#stability-through-pruning) and
executable data. The proof gives no explicit lower constant there.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Physics.OrbitAttainment TDCSG.Physics.SingleSwapExamples \
  TDCSG.Physics.CrossCellRecovery
lake env lean scripts/physics/OrbitAttainment.lean
lake env lean scripts/reviews/OrbitFlagsReview.lean
```
