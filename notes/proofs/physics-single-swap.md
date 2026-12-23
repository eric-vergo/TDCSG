# One survivor swap changes the exact logical dimension

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

A single transposition of packed survivor labels on the hidden minus
route lowers the exact logical dimension from ten to nine. The 27-row
model uses the same erased table in both cases. The $00$ cell has four
reflected pairs and one fixed row. The two channels exchange the eight
off-diagonal pairs in both cases and differ only on the two $11$ rows.
The result holds for every normalized pair of nonzero route amplitudes.
[Checked comparison](../../TDCSG/Physics/SingleSwapExamples.lean)

## The two exact codes

Both codes use eight columns with one off-diagonal pair per column.
Each row in such a column has amplitude $1/\sqrt{2}$. With the last
pair exchanged, the ninth column uses one reflected $00$ pair and
the reflected $11$ pair, with amplitude $1/2$ on all four rows.
With both $11$ rows fixed, there are two additional columns. Each
uses its own reflected $00$ pair with amplitudes $1/2$, and one
fixed $11$ row with amplitude $1/\sqrt{2}$.

Reflection preserves each column and its amplitudes. Each column
puts half its squared norm on each erased label. The packed plus
rows are distinct, so the columns for the two labels give orthogonal
isometries after normalization. Their adjoints decode the two
images, and the decoder covers the orthogonal complement. This is
the row-dependent version `exact_of_weighted_rows` of the
[balanced-row certificate](physics-paired-loss.md). The variant
`exact_of_rational_mass_rows` takes squared amplitudes as
nonnegative rationals and uses their square roots for the encoder.
[Decoder construction](../../TDCSG/Physics/SingleSwapRecovery.lean)

For the reflected last pair, both the sum and the difference of the
two unweighted $11$ loss branches have rank at most nine. Exact
recovery above nine forces both branches to vanish on every encoder
branch. The only remaining rows are the nine in $00$. With the last
pair fixed, peeling at bound ten empties the model in two rounds.
`SingleSwap.sharp_dimensions` combines the two attaining codes
and the two upper bounds. The upper bounds also permit arbitrary
finite encoder and decoder branch families with a trace-preserving
decoder.
[Reflected model](../../TDCSG/Physics/PairedLossExamples.lean) ·
[Single-swap model](../../TDCSG/Physics/SingleSwapExamples.lean)

## Orbit counts for other involutions

Suppose the loss alphabet is binary, the receiver labels alone are
injective on one route, and an involution transposes the lost labels
and aligns the two receiver images. Then both receiver maps are
injective. Use normalized nonzero route amplitudes, a nonempty input
and a complete decoder. Write $m$ for the number of $01$ rows, also the number
of $10$ rows. Let $s_0,s_1$ count the involution orbits in the diagonal
cells. The capacity is

$$
\max\{s_0,s_1,m+\min(s_0,s_1)\}.
$$

For each erased label $e$, `rank_add_smul_le_of_orbit_cover` gives
the bound $m+s_e$ on each signed combination. Above this rank the
two branches for $e$ vanish on all encoder branches. On the opposite
diagonal, both signed ranks are bounded by $s_{1-e}$. Applying the
same argument there gives an upper bound of
$\max(m+s_e,s_{1-e})$. Taking the smaller of these two bounds gives
the displayed formula. `card_le_of_binary_orbit_covers` checks the
two bounds for any supplied finite covers of the diagonal orbits.
[Rank and converse](../../TDCSG/Physics/SingleSwap.lean)

[PairedLoss.isGreatest_orbitBound](../../TDCSG/Physics/OrbitAttainment.lean)
proves the maximum, and `attainable_iff_le_orbitBound` gives every
positive dimension up to it. Either diagonal alone
supports one normalized positive sum per orbit. The two routes
write the same receiver vectors on those columns. To achieve the
third term, use the $m$ off-diagonal pairs and match
$\min(s_0,s_1)$ orbits between the diagonal cells. Each matched
column puts equal weight on the rows within each orbit and half
its mass on each of its two orbits. This gives exactly the
hypotheses of the row-weighted decoder.
[Diagonal construction](../../TDCSG/Physics/OrbitAttainmentDiagonal.lean) ·
[Matched construction](../../TDCSG/Physics/OrbitAttainmentMixed.lean)

The upper bound requires only that the erased label and receiver
label together identify a row on one route. This weaker hypothesis
can fail to give attainment. Take the four inputs $(i,j)$ with $i,j$
bits. Erase $i$ on the first route and $j$ on the second, keeping
the other bit each time. The reflection interchanges the two bits.
The displayed count gives two, yet [Split.impossible](../../TDCSG/Physics/OrbitAttainmentSplit.lean)
rules out exact transmission of a qubit, even with multiple encoder
branches.

For $s_0\ge2$, fixing the $11$ pair gives $\max(s_0,m+2)$.
Exchanging it gives $\max(s_0,m+1)$. The loss is one precisely
when $s_0\le m+1$. If the $00$ cell has $2t+f$ rows, with $t$
transpositions and $f$ fixed rows, then $s_0=t+f$. Thus every
involution on the nine $00$ rows gives the same ten-to-nine
comparison at $m=8$. The actual model has $s_0=5$.

## Full crop replay

The replay regenerates the 1,069 rows from the depth-67 training
register and depth-93 test snapshot. It swaps the two packed minus
words globally and checks that exactly two rows change in the full
crop. Both routes have injective split records in each channel.
The bound-nine support sizes are $1069\to223\to47\to27\to27$,
with cells of sizes $9,8,8,2$. The bound-ten history is
$1069\to187\to9\to0$ for both channels. The replay also checks the
actual four pairs and fixed row of $00$, both receiver alignments and
the rational mass certificates for both codes. The orbit generation
and byte comparisons are executable checks.
[Finite replay](../../scripts/physics/SingleSwap.lean) ·
[Original crop and upper certificate](physics-paired-loss.md)

## A stability bound on the 27-row model

For logical dimension $K>9$, an isometric encoder $A$ and a
trace-preserving decoder on the swapped model, write
$p_* = \min_r |a(r)|^2$. The entanglement infidelity of the decoded
channel on the maximally mixed logical input is at least
$p_*(K-9)^2/K^2$. At $K=10$ and a fair route this is $1/200$.
The statement was typechecked on the existing loss branches. The
following proof is written, and the bound concerns encoders on the
27-row model.

For the decoded channel Kraus matrices $T_j$, let
$T_j^0=T_j-\operatorname{tr}(T_j)I/K$. Its entanglement infidelity
$\delta$ satisfies $\sum_j\|T_j^0\|_F^2=K\delta$ by trace
preservation. If $B$ has rank at most nine, trace Cauchy–Schwarz
on its image gives $|\operatorname{tr}B|^2\le9\|B\|_F^2$,
and hence $\|B\|_F^2\le K\|B^0\|_F^2/(K-9)$.
Apply this to $D_d(F+G)A$ and $D_d(F-G)A$ for every decoder branch
$D_d$, with $F,G$ the two unweighted $11$ loss branches.
The parallelogram identity for the matrices and for their traceless
parts, followed by decoder completeness, gives
$\|FA\|_F^2+\|GA\|_F^2\le K^2\delta/((K-9)p_*)$.
The two branches count every row outside $00$ at least once, since
each branch preserves distinct packed coordinates within its fibre.
The isometry puts at most nine units of squared mass on the nine
$00$ rows, so the left side is at least $K-9$.

The scalar composite test is related to the
[Knill–Laflamme criterion](https://arxiv.org/abs/quant-ph/9604034)
and [higher-rank scalar compression](https://arxiv.org/abs/quant-ph/0511101).

## Stability through pruning

There is also a written bound on the full swapped crop. Set
$c=K/((K-9)p_*)$ and suppose $n$ bound-nine peeling rounds leave
a core where the sum and difference of the **unweighted** branches
for the indicated label both have rank at most nine. Suppose at most
nine of the core rows avoid that label on
both routes. For the same encoder and decoder assumptions,

$$
\delta \ge \frac{K-9}{K((1+2c)^{n+1}-1)}.
$$

For the full crop, $n=3$. At $K=10$ with a fair route the bound
is $1/28{,}257{,}600$. The general statement with split injectivity,
the core rank certificate and the remaining row count was typechecked.

Let $P_j$ project onto the rows surviving round $j$ and let
$M_j=\|(I-P_j)A\|_F^2$. Replacing $A$ by $P_jA$ changes the
decoded Kraus family by total squared Frobenius norm $M_j$.
This uses trace preservation of the loss channel and decoder.
Projecting each Kraus matrix onto its traceless part is a
contraction. Thus the norm of the truncated traceless family is
at most $\sqrt{K\delta}+\sqrt{M_j}$.

In a peeling round each selected truncated erased branch has
rank at most nine. Applying the rank estimate to its composites
with all decoder branches bounds their total squared norm by
$K(\sqrt{K\delta}+\sqrt{M_j})^2/(K-9)$. Each newly removed row is
counted by at least one of these branches with probability at
least $p_*$, using split injectivity within each route. In the
final step, apply the same estimate to the two signs on the
surviving core and use the parallelogram identity as above.
This counts all remaining rows touching the indicated label.
Each step therefore satisfies
$M_{j+1}\le M_j+c(\sqrt{K\delta}+\sqrt{M_j})^2
\le (1+2c)M_j+2cK\delta$.
Starting at $M_0=0$ gives the stated bound since $M_{n+1}\ge K-9$.

Translating reference-state estimates to worst-case channel error
is a further question.
[Information–disturbance bounds](https://arxiv.org/abs/quant-ph/0605009)

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Physics.SingleSwap TDCSG.Physics.SingleSwapExamples \
  TDCSG.Walls.MarkerAnnuli TDCSG.Physics.LossCirculationData
lake env lean --run scripts/physics/SingleSwap.lean
```
