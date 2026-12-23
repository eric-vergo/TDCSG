# Triangle wires with two errors at modulus two

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Three sites carry the pairs $(i,j),(j,k),(k,i)$, with $n$ symbols per
wire. Let $Y$ have entry one at each of these $n^3$ consistent addresses
and zero elsewhere. Each singleton flattening has rank $n^2$ because its
$n^2$ rows have disjoint nonempty supports. A site cut always leaves at
least one wire unsplit. This is the triangle of the
[large-modulus example](../../TDCSG/Tensor/LaminarPowerTriangle.lean)
with two ports grouped into one local index per site. The finite theorem
below treats arbitrary even residuals.

## Finite bound in Lean

Suppose
$$
 Y=\sum_{j=1}^m T_j+G+E,\qquad
 G\in 2\mathbb Z,\qquad E\in 2^{-b}\mathbb Z
$$
entrywise, for arbitrary complex summands and a nonnegative integer
$b$. The mesh condition on $E$ is equivalent to the same condition on
the sum. In particular $G$ may be divisible by any $2^q$ with $q\ge1$.
Use symbol and pair retention probabilities $s,p\in[0,1]$ satisfying
$6nsp^2\le1$. Set $u=\max(1/2,s4^b)$. With $r_i(T)$ the singleton
rank at site $i$, **every assignment** of sites $c(j)$ satisfies
$$
 \sum_j r_{c(j)}(T_j)\ \ge\ (sp)^3\left(\frac{n^3}{2}-u\|E\|_F^2\right).
 \tag{1}
$$
For $m\ge1$ **one term** has all three singleton ranks at least
the right side divided by $m$. Otherwise assign to each term a
violating site. See [assigned and simultaneous](../../TDCSG/Tensor/LaminarSparse.lean)
in `TDCSG.Tensor.Laminar.Sparse`.
The [referee report](referee-report-sparse-readout.md) records the
checks through `TDCSG.Tensor` and `TDCSG` and the empty-kernel replay.

Assume $\|E\|_F\le\epsilon\|Y\|_F$, $0\le\epsilon<1$.
Taking $s=1/(2\cdot4^b)$ and $p=\min(1,1/\sqrt{6ns})$ for $n\ge1$
gives $(nsp)^3(1-\epsilon^2)/(2m)$ simultaneously. For
$3n\ge4^b$, [sqrt_bound](../../TDCSG/Tensor/LaminarSparse.lean)
therefore gives
$$
 \min_i r_i(T_j)\ \ge\
 \frac{1-\epsilon^2}{2m}\left(\frac{n}{12\cdot4^b}\right)^{3/2}.
 \tag{2}
$$
If $4^b\epsilon^2$ is small, (1) can be stronger with $s=1$.

For $n=2^{28}$ and two terms the [downstream checks](../../scripts/tensor/LaminarSparse.lean)
give these simultaneous guarantees, both at modulus two.

| $b$ | $\epsilon$ | $s$ | $p$ | Minimum rank on the same term |
| ---: | ---: | ---: | ---: | ---: |
| 6 | $1/4$ | $1/8192$ | $1/512$ | 61,440 |
| 4 | $1/256$ | 1 | $1/65536$ | 17,045,651,456 |

The checks also instantiate a nonzero half-unit error on every
consistent entry with an arbitrary even residual. Run
`lake build TDCSG.Tensor.LaminarSparse` and
`lake env lean scripts/tensor/LaminarSparse.lean`.

## Proof in Lean

**Sampling.** Keep each wire symbol with probability $s$, sharing that
decision between the two ends of the wire. Independently keep each
local pair at each site with probability $p$. Every decision across
these two families is independent. An address survives if all its
symbols and all its pairs survive. The [finite averaging lemma](../../TDCSG/Tensor/LaminarSparseSampling.lean)
sums over Boolean choices with product weights. It applies to arbitrary
lists of events, with no independence required between events.

Call a triangle healthy if $|E|<1$ there. Let $H$ count these triangles
before sampling and $O$ count nonzero entries of $E$ off the support.
The [event counts](../../TDCSG/Tensor/LaminarSparseEvents.lean) give
the following probabilities.

| Event | Required wire symbols | Required local pairs | Probability at most |
| --- | ---: | ---: | ---: |
| One healthy triangle survives | 3 | 3 | $s^3p^3$ (exact) |
| It survives with a distinct triangle sharing a site pair | 4 | 5 | $s^4p^5$ per competitor |
| A specified off-support address survives | at least 4 | 3 | $s^4p^3$ |

The middle row follows because fixing a pair leaves one free symbol.
A distinct choice changes both remaining pairs. The last row uses a
mismatch between the two occurrences of some wire.

**Pruning.** Start with all surviving healthy triangles. Delete each
sharing a site pair with any other surviving consistent address, even
an unhealthy one. Each centre has at most $3n$ potential competitors.
Among isolated centres delete the one using the site-zero pair of each
surviving off-support error, if such a centre exists. At most one
deletion per such error is needed.

Restrict each site to the pairs of the remaining centres. Every mixed
choice among these pairs survives sampling. A consistent mixed choice
would share a pair with each contributing centre, so isolation forces
the very same centre at all three sites. An inconsistent choice has
zero error by the site-zero deletions. This proves the
[deterministic pruning claim](../../TDCSG/Tensor/LaminarSparsePrune.lean).

**Different orders of two.** On the surviving diagonal
$2^b(1-E)$ is an integer strictly between zero and $2^{b+1}$. Divide
out its largest power $2^v$ of two. Thus $0\le v\le b$, and the
integer multiplier $2^{b-v}$ turns $1-E$ into an odd integer. Use
this multiplier separately on each retained site-zero pair. Each
appears in exactly one diagonal entry, so no pigeonhole loss over
the $b+1$ possible orders is necessary. All entries of $G$ remain
even. At each cut the restriction takes a submatrix and the scaling
multiplies rows or columns. Neither increases rank.
[Clean diagonal bound](../../TDCSG/Tensor/LaminarSparseBasic.lean)
now applies the [exact modular theorem](tensor-laminar-field.md)
to that diagonal.

**Budget.** Write $R$ for the left side of (1). Averaging the preceding
count gives
$$
 Hs^3p^3\le R+3nHs^4p^5+Os^4p^3.
$$
The competitor term is at most half the left side. Also,
$$
 (n^3-H)/2+sO\le u\|E\|_F^2.
$$
Indeed the unhealthy consistent addresses each cost at least one
in squared norm and the outside errors each cost at least $4^{-b}$.
The two sets are disjoint. Substitution proves (1).

## Ceiling for clean diagonal pruning (written)

For fixed $0<\epsilon\le1$, some integral errors with squared norm at
most $\epsilon^2 n^3$ defeat **every** clean induced diagonal of size
$$
 R=\left\lceil 8 n^{3/2}\sqrt{\log n}/\epsilon\right\rceil
$$
for sufficiently large $n$. Here a clean induced diagonal consists of
consistent triples with distinct pairs at each site, no other consistent
triples on the selected coordinates, and zero error on all off-support
addresses there.

Fix such a choice of $R$ triples before testing its errors. Regard
the middle pairs $(j,k)$ as a bipartite graph with degrees $d_j,e_k$.
For each edge the selected first and third coordinates allow
$d_j e_k$ combinations $((i,j),(j,k),(k,i'))$. By the arithmetic and
geometric mean inequality over edges, using convexity of $x\log x$
with value zero at zero,
$$
 \frac1R\sum_{(j,k)} d_j e_k
 \ge \exp\left(\frac{\sum_j d_j\log d_j+\sum_k e_k\log e_k}{R}\right)
 \ge (R/n)^2 .
$$
Exactly $R$ combinations have $i=i'$ by the induced condition.
There are therefore at least $R^3/n^2-R$ distinct mismatches.

Put an independent unit error at every address of the displayed form
with $i\ne i'$ with probability $\epsilon^2/(4n)$. There are fewer
than $n^4$ candidate addresses in the full array. Markov's inequality
gives probability at most $1/4$ of breaking the norm budget.
The probability that any induced choice of size $R$ is clean is at most
$$
 n^{3R}\exp\left(-\frac{\epsilon^2}{4n}(R^3/n^2-R)\right)
 \le \exp\left(-13 R\log n+\epsilon^2 R/(4n)\right)<1/4
$$
for large $n$, by counting ordered choices of triples. Any larger
clean induced choice contains one of size $R$. Positive probability
remains for the claimed error.

This obstruction concerns coordinate deletion followed by a clean
diagonal test. It places no upper bound on the ranks of the summands.
Even a clean diagonal after reduction modulo two faces this example
when only odd rescalings are used, since every error placed is one.

## One mismatched wire admits a stronger test (written)

The errors in the ceiling example obey two of the three wire
equations. Write $W$ for the set of all
$((i,j),(j,k),(k,i'))$, allowing both $i=i'$ and $i\ne i'$.
Suppose $E$ vanishes outside $W$.

**Integral case, arbitrary even $G$.** If $b=0$, then every assignment
of singleton cuts satisfies
$$
 \sum_l r_{c(l)}(T_l)\ge n^2-\|E\|_F^2/n .
 \tag{3}
$$
Thus the errors witnessing the ceiling still admit the full leading
coefficient for log rank. The following proof uses the
[field elimination argument](tensor-laminar-field.md) with a
different quantity measuring progress.

Take a valuation of $\mathbb C$ killing two on reduction, as in
`Arithmetic.exists_place`. Write $X=\sum_l T_l$. Initially $X$ is
integral at this valuation and reduces to zero outside $W$. Assign the
address $((i,j),(j',k),(k',i'))$ the lexicographic weight
$(j-j',k-k')$ after numbering symbols by integers. Zero weight is
exactly $W$. Maintain integrality and vanishing of positive weights
after reduction. At weight zero measure
$$
 F(X)=\sum_{j,k}\operatorname{rank}_{\kappa}
 \left(\overline{X((i,j),(j,k),(k,i'))}\right)_{i,i'},
$$
where $\kappa$ is the residue field.

Choose any nonzero term and a nonzero column at its assigned site.
Take a pivot of largest valuation size, breaking ties by the largest
site contribution to the weight. Subtract its row from every row
with multiplier the corresponding column ratio, on every term.
This clears the chosen column and strictly decreases the chosen
rank. Other singleton ranks cannot increase under the local map.
The ratios are integral. A ratio surviving reduction reads from a
row of at least as large a weight. If the destination has positive
total weight, the source has positive total weight as well. If the
destination has zero weight, a source with positive weight vanishes
on reduction, so only tied rows can contribute.

* At the first site the contribution is $(j,0)$. Only matrices
  with the pivot's $j$ can change. For each $k$, every changed
  row subtracts a multiple of one fixed row, so the update has
  rank at most one. The total loss is at most $n$.
* At the third site the contribution is $(0,-k')$. The same
  calculation uses columns at the pivot's $k$.
* At the middle site the contribution is $(-j',k)$. At most one
  matrix changes, costing at most $n$.

Elimination ends at zero, giving $F(X)\le n\sum_l r_{c(l)}(T_l)$.
Initially the matrices are identities minus the reduced errors since
$G$ vanishes on reduction. Each nonzero integral error costs at least
one in squared norm and changes rank by at most one. This proves (3).

**Dyadic case with restricted $G$.** Suppose in addition that $G$
vanishes outside $W$. Then, without reducing anything, $X$ is supported
on $W$. Use the same proof with the trivial valuation. Each pivot
maximizes weight among the nonzero rows of the chosen column. The
argument bounds the sum of the *complex* matrix ranks by $n$ times
the assigned rank sum. In each matrix sample the $i$ symbols at rate
$s=4^{-b}$, taking identical row and column sets. Retain only healthy
diagonal indices and remove a row index and its matching column for
each surviving off-diagonal error, if still present. If that matrix
has $H'$ healthy indices and $O'$ off-diagonal errors, the expected
remaining size is at least $sH'-s^2O'$. The principal submatrix
has at least this rank for some outcome. Indeed row scaling as in
the diagonal proof makes its reduction an identity. Since
$n-H'+sO'$ is bounded by its original squared error mass, summing
gives
$$
 \sum_l r_{c(l)}(T_l)\ge 4^{-b}(n^2-\|E\|_F^2/n).
$$
Here the row scalings are used **after** the complex rank comparison,
independently for each matrix. They need not act on the original
tensor. With unrestricted $G$ the complex tensor need no longer be
supported on $W$, and the dyadic entries need not be integral at the
chosen valuation. These arguments do not combine in that case.

## Implication and next test

For $n=2^k$, $b=o(k)$, $\epsilon\to0$ and $\log_2 m=o(k)$, (2)
certifies $3k/2-o(k)$ bits of log rank on each of the three cuts of
one term. The target gives $2k$. Thus a nonnegative weighted sum of
these three log ranks retains at least three quarters of its leading
coefficient. This is a constraint on regional dimensions. It does
not certify coherent recovery of quantum information.

The [large-modulus projector](tensor-laminar-power.md) reaches the
full leading coefficient under its modulus hypothesis. At small
moduli the one-wire calculation points to two discriminating tests.
Try half-integral $E$ on $W$ with unrestricted even $G$, then
integral $E$ with mismatches on any one wire chosen independently
at each address. In the latter test there is no longer a fixed pair
of surviving wire equations for the common order.
